#!/usr/bin/env python3
"""Erdos problem #1209, always-squarefree shifts of 2^(2^k): fast deterministic verifier.

    U_k(n) = n + 2^(2^k),  k >= 1.
A shift n is ruled out when some prime p satisfies p^2 | U_k(n) for some k >= 1.

Python standard library only.  Default run (a few seconds):
  1. independent recomputation for |n| <= 1000 with every prime <= 400 by plain orbit
     enumeration with a set-based cycle detector (a third algorithm, the one used by the
     erdosproblemaday.com working report); its first witnesses must agree with the
     certificate record for record;
  2. every witness of the compact certificate (|n| <= 10^6) is re-checked: for each prime
     the orbit x_{k+1} = x_k^2 (mod p^2) is simulated once and each recorded (n, p, k) must
     satisfy n + x_k == 0 (mod p^2);
  3. the survivor list is exactly the published one, and the elementary criterion for the
     survivors +-1 (hit by p iff the odd part of ord_{p^2}(2) is 1) is re-derived for every
     prime <= 10^5;
  4. the published run logs of methods A and B are mutually consistent, and the SHA-256 of
     the certificate files matches results.json.

Options:
  --baseline        also reproduce the working-report baseline exactly (|n| <= 10^4,
                    primes <= 1423: 4,112,370 orbit states, largest orbit 433,622,
                    survivors [-1, 1], ten published witnesses)
  --survivor-primes B   re-derive the survivor criterion for all primes <= B (default 10^5)
  --self-test       plant violations in the real verification functions (child processes);
                    each must exit 10 and print VIOLATION:, the restored control must exit 0
                    and print CONTROL_OK
  --emit-constants FILE   write constants.json (used to bind numbers into the README)
"""
import argparse
import hashlib
import json
import lzma
import os
import re
import struct
import subprocess
import sys

EXIT_VIOLATION = 10
EXIT_FAIL = 1
HERE = os.path.dirname(os.path.abspath(__file__))
MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)   # deterministic for n < 3.3e24
PMAX = 100000000        # primes searched in the production runs
CERT_N = 1000000        # range of the compact certificate
SENTINEL = (0xFFFF, 0xFFFFFFFF)

# Values printed in the erdosproblemaday.com working report for #1209 (2026-07-28).
EPAD_BASELINE = {
    "N": 10000, "pmax": 1423, "primes": 224, "orbit_states": 4112370,
    "largest_orbit": 433622, "survivors": [-1, 1], "distinct_witness_primes": 108,
    "witnesses": {-10000: (2, 1), -9717: (107, 2732), -27: (23, 41), -2: (7, 6), 0: (2, 1),
                  2: (3, 2), 27: (1423, 4350), 1587: (1291, 5284), 3675: (1117, 4809),
                  9717: (1019, 250270)},
}


class CheckError(Exception):
    """A verification failure with a human-readable reason."""


def fail(msg):
    raise CheckError(msg)


def is_prime(n):
    if n < 2:
        return False
    for b in MR_BASES:
        if n % b == 0:
            return n == b
    d, r = n - 1, 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for b in MR_BASES:
        x = pow(b, d, n)
        if x == 1 or x == n - 1:
            continue
        ok = False
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                ok = True
                break
        if not ok:
            return False
    return True


def primes_upto(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(limit ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i:: i] = bytearray(len(sieve[i * i:: i]))
    return [i for i in range(limit + 1) if sieve[i]]


def odd_part_of_order(p):
    """T' = odd part of ord_{p^2}(2) for an odd prime p."""
    q = p * p
    t = p * (p - 1)
    m = p - 1
    factors = []
    d = 2
    while d * d <= m:
        if m % d == 0:
            factors.append(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        factors.append(m)
    factors.append(p)
    for f in factors:
        while t % f == 0 and pow(2, t // f, q) == 1:
            t //= f
    while t % 2 == 0:
        t //= 2
    return t


def two_pow_two_k(p, k):
    """2^(2^k) (mod p^2) for prime p and k >= 1 (Euler exponent reduction for odd p)."""
    if p == 2:
        return 0
    return pow(2, pow(2, k, p * (p - 1)), p * p)


def first_witness_orbit(n_abs, pmax):
    """Working-report algorithm: orbit enumeration with a set-based cycle detector.

    Returns (witness list indexed by n + n_abs, stats).  witness[m] is (p, k) with the
    smallest hitting prime p and, for that prime, the unique index k; None if no prime
    <= pmax hits n.
    """
    size = 2 * n_abs + 1
    wit = [None] * size
    plist = primes_upto(pmax)
    states_total = 0
    largest = 0
    for p in plist:
        q = p * p
        if p == 2:
            start = n_abs % 4
            for m in range(start, size, 4):
                if wit[m] is None:
                    wit[m] = (2, 1)
            states_total += 1
            continue
        x, k, seen = 4 % q, 1, set()
        while x not in seen:
            seen.add(x)
            residue = (-x) % q
            first = (residue + n_abs) % q
            for m in range(first, size, q):
                if wit[m] is None:
                    wit[m] = (p, k)
            x = x * x % q
            k += 1
        states_total += len(seen)
        largest = max(largest, len(seen))
    return wit, {"primes": len(plist), "orbit_states": states_total, "largest_orbit": largest}


# ---------------------------------------------------------------- certificate

def read_bytes(path):
    opener = lzma.open if path.endswith(".xz") else open
    with opener(path, "rb") as fh:
        return fh.read()


def record(data, m):
    return struct.unpack_from("<HI", data, 6 * m)


def load_sidecar(path, n_abs):
    large, survivors = {}, []
    with open(path) as fh:
        for line in fh:
            parts = line.split()
            if not parts:
                continue
            if parts[0] == "S" and len(parts) == 2:
                survivors.append(int(parts[1]))
            elif parts[0] == "W" and len(parts) == 4:
                large[int(parts[1])] = (int(parts[2]), int(parts[3]))
            else:
                fail("malformed sidecar line: %r" % line)
    for n in survivors:
        if not -n_abs <= n <= n_abs:
            fail("sidecar survivor out of range: %d" % n)
    for n in large:
        if not -n_abs <= n <= n_abs:
            fail("sidecar witness out of range: %d" % n)
    return large, survivors


def check_structure(data, side, n_abs, expected_survivors):
    """Record count, survivor bookkeeping and the implicit p = 2 witnesses."""
    size = 2 * n_abs + 1
    if len(data) != 6 * size:
        fail("certificate has %d bytes, expected %d" % (len(data), 6 * size))
    large, survivors = side
    if sorted(survivors) != sorted(expected_survivors):
        fail("survivor list %s differs from the published list %s" % (sorted(survivors), sorted(expected_survivors)))
    zero_records = data.count(b"\x00" * 6)
    if zero_records != len(survivors):
        fail("certificate contains %d unwitnessed records but %d survivors are listed" % (zero_records, len(survivors)))
    for n in survivors:
        if record(data, n + n_abs) != (0, 0):
            fail("listed survivor n=%d carries a witness record" % n)
    for n, (p, k) in large.items():
        if record(data, n + n_abs) != SENTINEL:
            fail("sidecar witness n=%d has no sentinel record" % n)
        if not (p <= 65535 and k < 0xFFFFFFFF):
            fail("sidecar witness n=%d should have been stored in the main record" % n)
    start = n_abs % 4                       # records of the multiples of 4
    lo, hi = data[6 * start:: 24], data[6 * start + 1:: 24]
    if lo.count(2) != len(lo) or hi.count(0) != len(hi):
        fail("a multiple of 4 does not carry the p = 2 witness")
    for off, want in ((2, 1), (3, 0), (4, 0), (5, 0)):
        col = data[6 * start + off:: 24]
        if col.count(want) != len(col):
            fail("a multiple of 4 does not carry the index k = 1")
    if data.count(struct.pack("<HI", 2, 1)) != len(lo):
        fail("p = 2 witness used for a number that is not a multiple of 4")
    return len(lo)


SIM_LIMIT = 2000000       # simulate orbits up to this index; beyond it use Euler exponent reduction


def check_witnesses(data, side, n_abs, stride=1, offset=0):
    """Every (sampled) witness must satisfy p^2 | n + 2^(2^k) with k >= 1 and p prime.

    For each odd prime the orbit x_{k+1} = x_k^2 (mod p^2) is simulated once and every
    recorded index is checked against the simulated state.  Records with p = 2 are covered
    by check_structure (they are exactly the multiples of 4 with k = 1).
    """
    size = 2 * n_abs + 1
    large = side[0]
    groups = {}                              # (p, k) -> [n]
    for m, (p, k) in enumerate(struct.iter_unpack("<HI", data)):
        if m % stride != offset or p == 2:
            continue
        if (p, k) == (0, 0):
            continue
        if (p, k) == SENTINEL:
            if m - n_abs not in large:
                fail("sentinel record at n=%d without sidecar entry" % (m - n_abs))
            p, k = large[m - n_abs]
        groups.setdefault((p, k), []).append(m - n_abs)
    by_prime = {}
    for (p, k), ns in groups.items():
        if k < 1:
            fail("witness index k=%d < 1 for n=%d" % (k, ns[0]))
        if p > PMAX:
            fail("witness prime %d exceeds the searched bound" % p)
        by_prime.setdefault(p, []).append((k, ns))
    checked = 0
    for p, items in sorted(by_prime.items()):
        if not is_prime(p):
            fail("witness prime %d is not prime (n=%d)" % (p, items[0][1][0]))
        q = p * p
        kmax = max(k for k, _ in items)
        simulate = p <= 65535 and kmax <= SIM_LIMIT
        by_k = dict(items)
        if simulate:
            x, j = 4 % q, 1
            while j <= kmax:
                if j in by_k:
                    for n in by_k[j]:
                        if (n + x) % q != 0:                        # witness: n == -x_j (mod p^2)
                            fail("witness (n=%d, p=%d, k=%d) fails: p^2 does not divide n + 2^(2^k)" % (n, p, j))
                        checked += 1
                x = x * x % q
                j += 1
        else:
            for k, ns in items:
                x = two_pow_two_k(p, k)
                for n in ns:
                    if (n + x) % q != 0:
                        fail("witness (n=%d, p=%d, k=%d) fails Euler-reduced re-check" % (n, p, k))
                    checked += 1
    return checked


def check_independent(n_small, p_small, data, side, n_abs):
    """Third algorithm on a small range; exact agreement with the certificate."""
    wit, stats = first_witness_orbit(n_small, p_small)
    agree = 0
    for m, w in enumerate(wit):
        n = m - n_small
        if n in side[0]:
            p_cert, k_cert = side[0][n]
        else:
            p_cert, k_cert = record(data, n + n_abs)
        if (p_cert, k_cert) == (0, 0):                 # listed survivor
            if w is not None:
                fail("independent recomputation finds witness %s for the listed survivor n=%d" % (w, n))
        elif p_cert <= p_small:
            if w != (p_cert, k_cert):
                fail("independent recomputation disagrees at n=%d: %s vs certificate %s" % (n, w, (p_cert, k_cert)))
            agree += 1
        else:
            if w is not None:
                fail("independent recomputation finds witness %s for n=%d whose certificate prime exceeds %d" % (w, n, p_small))
    return stats, agree


def check_survivor_primes(bound):
    """No prime p <= bound has odd part of ord_{p^2}(2) equal to 1, so neither -1 nor 1 is hit.

    Lemma (elementary): x_k = 2^(2^k) is 1 iff ord(2) is a power of two and k >= a; it is -1
    iff ord(2) is a power of two and k = a - 1.  Both require T' = 1.
    """
    plist = primes_upto(bound)
    for p in plist[1:]:
        if odd_part_of_order(p) == 1:
            fail("prime %d has power-of-two order of 2 modulo p^2, so a survivor is hit" % p)
    return len(plist)


# ------------------------------------------------------------------- results

def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def canonical_hash(data, side, n_abs):
    """SHA-256 over (p as u32 LE, k as u32 LE) for n = -N..N: the hash printed by method A."""
    size = 2 * n_abs + 1
    vals = list(struct.unpack("<" + "HI" * size, data))
    for n, (p, k) in side[0].items():
        vals[2 * (n + n_abs)], vals[2 * (n + n_abs) + 1] = p, k & 0xFFFFFFFF
    return hashlib.sha256(struct.pack("<" + "II" * size, *vals)).hexdigest()


def parse_run_logs(results):
    """Methods A and B must have printed identical smallest-prime hashes and B must AGREE."""
    for tag in ("1e6", "1e7", "1e8"):
        a = open(os.path.join(HERE, "logs", "run_a_%s.out" % tag)).read()
        b = open(os.path.join(HERE, "logs", "run_b_%s.out" % tag)).read()
        ha = re.findall(r"^sha256_wp=([0-9a-f]{64})$", a, flags=re.M)
        hb = re.findall(r"sha256_pmin=([0-9a-f]{64})", b)
        if len(ha) != 1 or len(hb) != 1 or ha[0] != hb[0]:
            fail("run logs for %s: method A and method B smallest-prime hashes differ or are missing" % tag)
        if "B: VERDICT AGREE" not in b:
            fail("run log for %s: method B did not agree" % tag)
        if [int(x.split()[1]) for x in a.splitlines() if x.startswith("SURVIVOR ")] != results[tag]["survivors"]:
            fail("run log for %s: survivor list differs from results.json" % tag)
        if results[tag]["sha256_wp"] != ha[0]:
            fail("results.json hash for %s differs from the run log" % tag)
        fa = re.findall(r"final_survivors=(\d+)", a)
        fb = re.findall(r"survivors=(\d+) sha256_pmin=", b)
        if len(fa) != 1 or len(fb) != 1 or fa[0] != fb[0] or int(fa[0]) != len([x for x in a.splitlines() if x.startswith("SURVIVOR ")]):
            fail("run logs for %s: survivor counts differ between methods or from the listed survivors" % tag)


def load_results():
    with open(os.path.join(HERE, "results.json")) as fh:
        return json.load(fh)


def main_check(opts):
    """The real verification, used by the default entry point and by the self-test children."""
    results = load_results()
    surv = results["1e6"]["survivors"]
    raw = read_bytes(os.path.join(HERE, "certificate", "cert_1e6.bin.xz"))
    if hashlib.sha256(raw).hexdigest() != results["1e6"]["certificate_file_sha256"]:
        fail("certificate file SHA-256 differs from results.json")
    side = load_sidecar(os.path.join(HERE, "certificate", "cert_1e6.bin.side.txt"), CERT_N)
    out = {}
    out["multiples_of_4"] = check_structure(raw, side, CERT_N, surv)
    out["witnesses_checked"] = check_witnesses(raw, side, CERT_N, stride=opts.stride, offset=opts.offset)
    if opts.stride == 1:
        if len(raw) != 6 * (2 * CERT_N + 1):
            fail("certificate size mismatch")
        ch = canonical_hash(raw, side, CERT_N)
        if ch != results["1e6"]["certificate_sha256"]:
            fail("canonical (p, k) hash of the certificate differs from results.json")
        out["certificate_sha256"] = ch
    stats, agree = check_independent(opts.small_n, opts.small_p, raw, side, CERT_N)
    out["independent_small_range"] = {"N": opts.small_n, "pmax": opts.small_p, "agreeing_witnesses": agree, **stats}
    out["survivor_criterion_primes"] = check_survivor_primes(opts.survivor_primes)
    if opts.baseline:
        wit, bstats = first_witness_orbit(EPAD_BASELINE["N"], EPAD_BASELINE["pmax"])
        bsurv = [m - EPAD_BASELINE["N"] for m, w in enumerate(wit) if w is None]
        if bstats["orbit_states"] != EPAD_BASELINE["orbit_states"] or bstats["largest_orbit"] != EPAD_BASELINE["largest_orbit"]:
            fail("working-report baseline orbit statistics not reproduced: %s" % bstats)
        if bstats["primes"] != EPAD_BASELINE["primes"] or bsurv != EPAD_BASELINE["survivors"]:
            fail("working-report baseline primes/survivors not reproduced")
        if len({w[0] for w in wit if w}) != EPAD_BASELINE["distinct_witness_primes"]:
            fail("working-report baseline distinct witness primes not reproduced")
        for n, pk in EPAD_BASELINE["witnesses"].items():
            if wit[n + EPAD_BASELINE["N"]] != pk:
                fail("working-report baseline witness for n=%d is %s, published %s" % (n, wit[n + EPAD_BASELINE["N"]], pk))
            if two_pow_two_k(pk[0], pk[1]) != (-n) % (pk[0] * pk[0]):
                fail("published witness for n=%d fails Euler-reduced re-check" % n)
        out["working_report_baseline"] = {**bstats, "survivors": bsurv, "published_witnesses_reproduced": len(EPAD_BASELINE["witnesses"])}
    parse_run_logs(results)
    out["run_logs_consistent"] = True
    return out


def print_report(out):
    print("Erdos #1209 always-squarefree shifts: verification report")
    print("certificate range |n| <= %d: multiples of 4 with the implicit witness (2,1): %d" % (CERT_N, out["multiples_of_4"]))
    print("witness congruences re-checked: %d" % out["witnesses_checked"])
    if "certificate_sha256_wp" in out:
        print("canonical (p,k) hash: %s" % out["certificate_sha256"])
    s = out["independent_small_range"]
    print("independent orbit recomputation |n| <= %d, primes <= %d: %d orbit states, largest orbit %d, %d witnesses agree with the certificate" % (s["N"], s["pmax"], s["orbit_states"], s["largest_orbit"], s["agreeing_witnesses"]))
    print("survivor criterion (odd part of ord_{p^2}(2) != 1) verified for all %d primes <= %d" % (out["survivor_criterion_primes"], 10 ** 5))
    if "working_report_baseline" in out:
        b = out["working_report_baseline"]
        print("working-report baseline reproduced: %d orbit states, largest orbit %d, survivors %s, %d published witnesses" % (b["orbit_states"], b["largest_orbit"], b["survivors"], b["published_witnesses_reproduced"]))
    print("run logs of methods A and B consistent for N = 1e6, 1e7, 1e8")
    print("PASS")


def self_test():
    """Plant faults in the real functions (child processes); they must be rejected."""
    cases = {
        "shifted_index": "--case shifted_index",
        "fake_survivor": "--case fake_survivor",
        "fake_witness_for_survivor": "--case fake_witness_for_survivor",
        "wrong_survivor_list": "--case wrong_survivor_list",
        "tampered_file_hash": "--case tampered_file_hash",
    }
    ok = True
    for name, arg in cases.items():
        proc = subprocess.run([sys.executable, os.path.abspath(__file__), "--child", arg.split()[1]],
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        text = proc.stdout.decode()
        detected = proc.returncode == EXIT_VIOLATION and "VIOLATION:" in text
        print("%s: %s -> %s" % (name, "detected" if detected else "NOT DETECTED", text.strip().splitlines()[-1] if text.strip() else ""))
        if not detected:
            ok = False
    proc = subprocess.run([sys.executable, os.path.abspath(__file__), "--child", "control"],
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    text = proc.stdout.decode()
    control = proc.returncode == 0 and "CONTROL_OK" in text
    print("positive control (untampered data): %s" % ("CONTROL_OK" if control else "FAILED"))
    if not control:
        print(text)
        ok = False
    if not ok:
        print("SELF-TEST FAILED")
        return EXIT_FAIL
    print("SELF-TEST PASSED: %d planted violations rejected, control accepted" % len(cases))
    return 0


def child(case):
    """One planted fault, run against the real verification functions (main_check)."""
    data = bytearray(read_bytes(os.path.join(HERE, "certificate", "cert_1e6.bin.xz")))
    results = load_results()
    m2 = CERT_N + 2                                   # record of n = 2, witness (3, 2)
    if case == "shifted_index":
        struct.pack_into("<HI", data, 6 * m2, 3, 3)   # wrong index for a true witness
    elif case == "fake_survivor":
        struct.pack_into("<HI", data, 6 * m2, 0, 0)   # a ruled-out shift left without witness
    elif case == "fake_witness_for_survivor":
        struct.pack_into("<HI", data, 6 * (CERT_N + 1), 3, 1)   # n = 1 is a listed survivor
    elif case == "wrong_survivor_list":
        results["1e6"]["survivors"] = [-1, 1, 7]
    elif case == "tampered_file_hash":
        data[-1] ^= 1                                 # bytes no longer match the published digest
    elif case != "control":
        fail("unknown self-test case %r" % case)
    data = bytes(data)
    if case != "tampered_file_hash":
        # keep the file digest consistent, so the fault must be caught by the
        # witness and structure checks rather than by the digest comparison
        results["1e6"]["certificate_file_sha256"] = hashlib.sha256(data).hexdigest()
    globals()["read_bytes"] = lambda path: data
    globals()["load_results"] = lambda: results
    opts = argparse.Namespace(stride=64, offset=2, small_n=200, small_p=100, survivor_primes=1000, baseline=False)
    try:
        main_check(opts)
    except CheckError as exc:
        print("VIOLATION: %s" % exc)
        return EXIT_VIOLATION
    if case == "control":
        print("CONTROL_OK")
        return 0
    print("planted fault %s was NOT rejected" % case)
    return EXIT_FAIL


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--baseline", action="store_true")
    ap.add_argument("--survivor-primes", type=int, default=100000)
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--child", default=None, help=argparse.SUPPRESS)
    ap.add_argument("--stride", type=int, default=1, help=argparse.SUPPRESS)
    ap.add_argument("--offset", type=int, default=0, help=argparse.SUPPRESS)
    ap.add_argument("--small-n", type=int, default=1000, help=argparse.SUPPRESS)
    ap.add_argument("--small-p", type=int, default=400, help=argparse.SUPPRESS)
    ap.add_argument("--emit-constants", default=None)
    ap.add_argument("--doc", default=None, help="with --emit-constants: keep only constants bound in this document")
    opts = ap.parse_args(argv)
    if opts.child:
        return child(opts.child)
    if opts.self_test:
        return self_test()
    try:
        out = main_check(opts)
    except CheckError as exc:
        print("FAIL: %s" % exc)
        return EXIT_FAIL
    print_report(out)
    if opts.emit_constants:
        res = load_results()
        consts = {"CERT_N": CERT_N, "PMAX": PMAX, "SURVIVORS_1E6": " ".join(str(x) for x in res["1e6"]["survivors"])}
        for tag in ("1e6", "1e7", "1e8"):
            for key, val in res[tag].items():
                if isinstance(val, list):
                    consts["%s_%s" % (tag.upper(), key.upper())] = " ".join(str(x) for x in val)
                else:
                    consts["%s_%s" % (tag.upper(), key.upper())] = val
        consts["INDEPENDENT_ORBIT_STATES"] = out["independent_small_range"]["orbit_states"]
        consts["INDEPENDENT_AGREEING_WITNESSES"] = out["independent_small_range"]["agreeing_witnesses"]
        consts["WITNESSES_CHECKED"] = out["witnesses_checked"]
        consts["SURVIVOR_CRITERION_PRIMES"] = out["survivor_criterion_primes"]
        if opts.doc:
            with open(opts.doc) as fh:
                used = set(re.findall(r"const:([A-Z0-9_]+)", fh.read()))
            consts = {k: v for k, v in consts.items() if k in used}
        consts["script"] = "verify.py"
        consts["script_sha256"] = hashlib.sha256(open(os.path.abspath(__file__), "rb").read()).hexdigest()
        with open(opts.emit_constants, "w") as fh:
            json.dump(consts, fh, indent=1, sort_keys=True)
            fh.write("\n")
        print("constants written to %s" % opts.emit_constants)
    return 0


if __name__ == "__main__":
    sys.exit(main())

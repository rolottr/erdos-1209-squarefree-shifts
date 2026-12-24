# Erdős Problem #1209 — always-squarefree shifts of $2^{2^k}$: finite exclusion to $|n| \le 10^8$

> **Scope, up front.** This is a **partial computational result**. It does *not* settle the
> asymptotic conjecture: whether any shift makes $n + 2^{2^k}$ squarefree for every $k$ (or for
> infinitely many $k$) remains open. What is here is an exact, independently verified finite
> frontier: a witness certificate for every shift with $|n| \le 10^8$ except $n = \pm 1$, and a
> dual computation showing that no prime below $10^8$ rules out those two.

## The question

Erdős problem [#1209](https://www.erdosproblems.com/1209) asks, among other variants, whether
there is an integer $n$ such that

$$U_k(n) \;=\; n + 2^{2^k}$$

is **squarefree for every $k$**. A shift $n$ is *ruled out* as soon as some prime $p$ satisfies
$p^2 \mid U_k(n)$ for some $k$, because then $U_k(n)$ is not squarefree. We use $k \ge 1$, so the
certificates are valid whether the sequence is indexed from $k=0$ or from $k=1$.

## Result

**Finite theorem (computational, certificate-backed).**

* For every integer $n$ with $|n| \le$ <!-- const:1E8_N -->100000000<!-- /const --> and $n \notin \{-1, 1\}$
  there exist a prime $p \le$ <!-- const:1E8_MAX_WITNESS_P -->11497<!-- /const --> and an index
  $k \ge 1$ with $p^2 \mid n + 2^{2^k}$.
* The largest index ever needed is $k =$ <!-- const:1E8_MAX_WITNESS_K -->2181942<!-- /const -->
  (at $n =$ <!-- const:1E8_MAX_WITNESS_K_N -->-68841905<!-- /const -->).
* For $n = -1$ and $n = 1$, **no** prime $p \le$ <!-- const:PMAX -->100000000<!-- /const --> works.
  Equivalently, no prime $p \le 10^8$ has $\operatorname{ord}_{p^2}(2)$ equal to a power of two.

In particular, for positive shifts: **every $n$ with $2 \le n \le 10^8$ is ruled out; the only
positive shift up to $10^8$ that survives is $n = 1$**, for which $U_k(1) = F_k$ is the $k$-th
Fermat number. Likewise $U_k(-1) = 2^{2^k} - 1 = F_0 F_1 \cdots F_{k-1}$. So within this range
the existence question for always-squarefree shifts is exactly the question whether all Fermat
numbers are squarefree — the same equivalence noted in the working report below, now certified
over a range $10{,}000$ times larger.

| range | primes searched | survivors | largest witness prime | largest index | method A | method B |
|---|---|---|---|---|---|---|
| $|n| \le 10^6$ | $p \le 10^8$ | $-1, 1$ | <!-- const:1E6_MAX_WITNESS_P -->11497<!-- /const --> | <!-- const:1E6_MAX_WITNESS_K -->1287947<!-- /const --> | <!-- const:1E6_METHOD_A_SECONDS -->11.15<!-- /const --> s | <!-- const:1E6_METHOD_B_SECONDS -->13.18<!-- /const --> s |
| $|n| \le 10^7$ | $p \le 10^8$ | $-1, 1$ | <!-- const:1E7_MAX_WITNESS_P -->11497<!-- /const --> | <!-- const:1E7_MAX_WITNESS_K -->1807004<!-- /const --> | <!-- const:1E7_METHOD_A_SECONDS -->26.63<!-- /const --> s | <!-- const:1E7_METHOD_B_SECONDS -->38.83<!-- /const --> s |
| $|n| \le 10^8$ | $p \le 10^8$ | $-1, 1$ | <!-- const:1E8_MAX_WITNESS_P -->11497<!-- /const --> | <!-- const:1E8_MAX_WITNESS_K -->2181942<!-- /const --> | <!-- const:1E8_METHOD_A_SECONDS -->94.31<!-- /const --> s | <!-- const:1E8_METHOD_B_SECONDS -->354.76<!-- /const --> s |

Timings are wall-clock seconds on four cores of one x86-64 node.

## Why the certificates are complete

**Orbit structure.** Fix an odd prime $p$, let $T = \operatorname{ord}_{p^2}(2)$, $a = v_2(T)$ and
$T' = T / 2^a$ (odd). For $x_k = 2^{2^k} \bmod p^2$ we have $x_k = x_j$ with $k < j$ exactly when
$T \mid 2^j - 2^k$, i.e. when $k \ge a$ and $T' \mid 2^{\,j-k} - 1$. Hence the states with $k \ge 1$
are $x_1, \ldots, x_{a-1}$ (pre-period, only if $a \ge 2$) followed by a cycle of length
$h = \operatorname{ord}_{T'}(2)$ starting at $x_a$. The state set is therefore

$$S_p = \{x_1,\ldots,x_{a-1}\} \;\cup\; \{\, x_a^{\,2^i} : 0 \le i < h \,\},$$

and $n$ is ruled out by $p$ if and only if $-n \bmod p^2 \in S_p$. For $p = 2$ the state is $0$
for every $k \ge 1$, so $p = 2$ rules out exactly the multiples of $4$.

Two consequences drive the computation:

*Cycle membership.* The cycle is the orbit of $x_a$ under squaring inside the odd-order group
$H = \langle x_a \rangle$ of order $T'$. So $-n$ lies in the cycle iff $(-n)^{T'} \equiv 1 \pmod{p^2}$
and $e = \operatorname{dlog}_{x_a}(-n)$ is a power of two modulo $T'$ — the equations
$2^i \equiv e \pmod{Q^E}$, one per prime power $Q^E \| T'$, must admit one common exponent $i$.

*The survivors $\pm 1$.* $x_k = 1$ iff $T' = 1$ and $k \ge a$; $x_k = -1$ iff $T' = 1$ and $k = a - 1$.
Both need $\operatorname{ord}_{p^2}(2)$ to be a power of two, which forces $2^{p-1} \equiv 1 \pmod{p^2}$,
i.e. $p$ a base-2 Wieferich prime. The computation finds no prime $p \le 10^8$ with this property
(<!-- const:1E8_PRIMES_WITH_ODD_PART_OF_ORDER_1 -->0<!-- /const --> such primes among the
<!-- const:1E8_PRIMES_LE_P -->5761455<!-- /const --> primes $\le 10^8$). This agrees with the
literature: the only base-2 Wieferich primes below $6.7 \cdot 10^{15}$ are $1093$ and $3511$,
and neither has two-power order of $2$.

## Two independent implementations

**Method A — `method_a.c` (orbit sieve, then exact cycle membership).**
Phase 1 enumerates every state of every prime $p \le p_0$ by plain iteration $x \leftarrow x^2$ and
marks all $n \equiv -x \pmod{p^2}$ (no algebra is used; a range jump $x_k = 2^{2^k \bmod \varphi}$
lets several threads share one orbit). Phase 2 tests each surviving $n$ against the primes
$p_0 < p \le 10^8$ with the cycle-membership criterion and recovers the index $k$ by Pohlig–Hellman
discrete logs. Primes are processed in increasing order, so each stored witness has the smallest
hitting prime and, for that prime, its unique index.

**Method B — `method_b.c` (shift-driven membership scan).**
Shares no enumeration with A. For each prime it derives $T'$ as the order of $2^{2^{27}}$ inside the
odd part of $(\mathbb{Z}/p^2)^*$ (never computing $\operatorname{ord}(2)$ itself), finds the
pre-period by squaring from $x_1 = 4$ until a state lands in $H$, and then scans every shift $n$
prime by prime to find the smallest hitting prime. Its discrete log uses a different generator and
different code. B then re-checks every index recorded by A directly through
$2^{2^k \bmod \varphi(p^2)}$, and re-derives a deterministic sample by plain simulation.

**Agreement.** At $|n| \le 10^6$, B re-checked all <!-- const:1E6_METHOD_B_CONGRUENCE_CHECKS -->1999999<!-- /const -->
witnesses with <!-- const:1E6_METHOD_B_MISMATCHES -->0<!-- /const --> mismatches. At $10^7$ and
$10^8$ the two methods produce identical SHA-256 digests of the smallest-prime table:

| range | digest of smallest hitting prime, per $n$ (methods A and B) |
|---|---|
| $|n| \le 10^6$ | `<!-- const:1E6_SHA256_WP -->fa069ea73ca33c0ab3e0d1e40c3ccc1cc80c4b0121804f17800e9867f8bf5bbd<!-- /const -->` |
| $|n| \le 10^7$ | `<!-- const:1E7_SHA256_WP -->9ac3f6147e01941743678f7207d1c92cda66071df802021b6eeb058a4402e9ef<!-- /const -->` |
| $|n| \le 10^8$ | `<!-- const:1E8_SHA256_WP -->1202d67df5941a3201431ca04068d28bbd3f48975500b37708878924cc4d7086<!-- /const -->` |

**Working-report baseline, reproduced exactly.** With $|n| \le 10^4$ and primes $\le 1423$ both
methods reproduce every number printed in the
[erdosproblemaday.com working report](https://erdosproblemaday.com/report/1209) (2026-07-28):
<!-- const:1E6_PHASE1_PRIMES -->224<!-- /const --> primes, <!-- const:1E6_ORBIT_STATES -->4112370<!-- /const -->
orbit states, largest orbit <!-- const:1E6_LARGEST_ORBIT -->433622<!-- /const --> (at $p =$ <!-- const:1E6_LARGEST_ORBIT_P -->1319<!-- /const -->),
survivors $[-1, 1]$, and all ten published witnesses, for example $(n,p,k) = (27, 1423, 4350)$ and
$(9717, 1019, 250270)$. `python3 verify.py --baseline` re-derives these in pure Python.

## Verify

Python 3.9+ standard library only, about two seconds:

```sh
./verify.sh                    # full check plus the self-test; last line: RESULT: PASS
python3 verify.py              # full check of the published package
python3 verify.py --self-test  # planted faults must be rejected (exit 10), control accepted
python3 verify.py --baseline   # also reproduce the working-report numbers (pure Python)
```

`verify.py`:

1. recomputes $|n| \le 1000$ with every prime $\le 400$ by plain orbit enumeration with a
   set-based cycle detector (a third algorithm; <!-- const:INDEPENDENT_ORBIT_STATES -->175466<!-- /const --> orbit states) and requires record-for-record agreement of all <!-- const:INDEPENDENT_AGREEING_WITNESSES -->1986<!-- /const --> comparable witnesses with the certificate;
2. re-checks all <!-- const:1E6_FINAL_SURVIVORS -->2<!-- /const --> survivors and every one of the
   <!-- const:WITNESSES_CHECKED -->1499998<!-- /const --> witnesses of the compact certificate, simulating each prime's orbit once;
3. re-derives the survivor criterion for $\pm 1$ for every one of the <!-- const:SURVIVOR_CRITERION_PRIMES -->9592<!-- /const --> primes $\le 10^5$;
4. checks that the published run logs of A and B carry identical digests and `VERDICT AGREE`.

Determinism and negative control: the self-test plants five faults in the real verification
functions through child processes (a wrong index, a dropped witness, a fake witness for the
survivor $n=1$, a wrong survivor list, a tampered file digest). Each must exit with code 10 and
print `VIOLATION:`; the untouched data must exit 0 and print `CONTROL_OK`.

## Files

| file | content |
|---|---|
| `method_a.c`, `method_b.c` | the two implementations (`sha256.c/.h` is a small SHA-256) |
| `run_batch.sh` | production runs: $|n| \le 10^6$ (writes the certificate), $10^7$, $10^8$ |
| `verify.sh` | runs the verifier and its self-test; prints `RESULT: PASS` |
| `verify.py` | the verifier described above |
| `certificate/cert_1e6.bin.xz` | compact certificate for $|n| \le 10^6$: one 6-byte record per $n$ (prime as `u16`, index as `u32`), xz-compressed |
| `certificate/cert_1e6.bin.side.txt` | the two survivors (`S n`) and any witness too large for a record (`W n p k`) |
| `logs/run_a_*.out`, `logs/run_b_*.out` | verbatim program output of the six production runs |
| `results.json`, `constants.json` | published values and the constants bound into this page |

SHA-256 of the decompressed certificate file:
`<!-- const:1E6_CERTIFICATE_FILE_SHA256 -->773ce15b0451e54445dc0737463cded47df61c2f9a6c71dccda9c4e146e33631<!-- /const -->`.
SHA-256 over the $(p, k)$ pairs of the certificate:
`<!-- const:1E6_CERTIFICATE_SHA256 -->4b6a1e976442b44ed17f7cd26f9442cdff96fff4d7d6922fd9ec9a8738a38604<!-- /const -->`.
SHA-256 of the compressed file as published:
`<!-- const:1E6_CERTIFICATE_XZ_SHA256 -->5c77f14f4900a47baa40734fd6f3d40d3742875b696f875380c414fcf74adf88<!-- /const -->`.
For $10^7$ and $10^8$ only digests are published (the tables are 120 MB and 1.2 GB); they are
reproduced by `run_batch.sh` (about 0.5, 1 and 8 minutes in total on four cores).

## Reproduce

```sh
gcc -O3 -march=native -std=c11 -fopenmp -o method_a method_a.c sha256.c -lm
gcc -O3 -march=native -std=c11 -fopenmp -o method_b method_b.c sha256.c -lm
sh run_batch.sh        # about 0.5, 1 and 8 minutes in total on four cores
```

To test another range: `./method_a N p0 P cert.bin` (or `none` to skip writing the certificate)
followed by `./method_b N P cert.bin EXPECTED_SHA256_WP`.

## What this does not show

* It does not decide whether an always-squarefree shift exists. The two survivors are the Fermat
  shifts; ruling them out would require a squared prime factor of a Fermat number, and producing
  a positive example would require proving that every Fermat number is squarefree.
* It says nothing about the "infinitely many squarefree terms" variant: a single $p^2$-witness is
  irrelevant to that question.
* A finite computation cannot supply the uniform step. Extending the range again would only move
  the certified interval.

## Prior work and credits

* The [erdosproblemaday.com working report on #1209](https://erdosproblemaday.com/report/1209)
  (2026-07-28) established the finite obstruction for $|n| \le 10^4$ with primes $\le 1423$ and the
  equivalences for $n = \pm 1$. Its published numbers are the baseline reproduced here.
* E. Barschkis, *Erdős Problem #1209* (April 2026): the always-prime variant is impossible; the
  squarefree variants were left open.
* L. J. Warren and H. G. Bray, *On the square-freeness of Fermat and Mersenne numbers*,
  Pacific J. Math. 22 (1967): a squared prime factor of a Fermat number forces a Wieferich prime.
* F. G. Dorais and J. Klyve, *A Wieferich prime search up to $6.7 \cdot 10^{15}$*,
  J. Integer Seq. 14 (2011): the only Wieferich primes $1093$ and $3511$ in that range.
* Analytic results on positive squarefree shifts (Y. Yu, Zenodo deposits, December 2026) are
  unrelated to this finite exclusion.

## Licence

MIT (see `LICENCE`).

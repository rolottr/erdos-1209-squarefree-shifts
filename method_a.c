/*
 * Erdos problem #1209, always-squarefree variant.
 *
 *   U_k(n) = n + 2^(2^k),  k >= 1.
 * A shift n is "ruled out" when some prime p satisfies p^2 | U_k(n) for some k >= 1.
 *
 * Method A ("orbit sieve + exact cycle membership").
 *
 *   Orbit structure.  For odd p put T = ord_{p^2}(2), a = v_2(T), T' = T/2^a (odd) and
 *   h = ord_{T'}(2).  The states x_k = 2^(2^k) (mod p^2), k >= 1, are pairwise distinct
 *   on the pre-period x_1,...,x_{a-1}, after which x_a, x_{a+1}, ... has period h
 *   (x_{a+i} = x_a^(2^i), and 2^i mod T' has period h).  Hence the state set is
 *        S_p = {x_1..x_{a-1}}  UNION  C,   C = { x_a^(2^i) : 0 <= i < h }.
 *   Phase 1. For every prime p <= p0 all |S_p| states are enumerated and every
 *            n == -x (mod p^2), x in S_p, is marked (no algebraic test is used).
 *   Phase 2. For primes p0 < p <= P only survivors n are tested:
 *            r = -n mod p^2 is hit iff r is a pre-period state, or r^T' == 1 (mod p^2)
 *            (r in the group <x_a>) and dlog_{x_a}(r) lies in <2> modulo T'.
 *            The index k = a + i with 2^i == dlog (mod T') is then recovered.
 *
 *   Primes are processed in increasing order; inside a prime the state determines k
 *   uniquely.  So the stored witness is the smallest hitting prime and its index.
 *
 * build:  gcc -O3 -march=native -std=c11 -fopenmp -o method_a method_a.c sha256.c -lm
 * usage:  ./method_a N p0 P cert_a.bin|none
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <time.h>
#include <omp.h>
#include "sha256.h"

typedef uint64_t u64; typedef unsigned __int128 u128;
typedef uint32_t u32; typedef uint16_t u16; typedef uint8_t u8;
typedef long long ll;

static double now(void){ struct timespec ts; clock_gettime(CLOCK_MONOTONIC,&ts); return ts.tv_sec+1e-9*ts.tv_nsec; }
static inline u64 mulmod(u64 a,u64 b,u64 m){ return (u64)((u128)a*b%m); }
static u64 powmod(u64 a,u64 e,u64 m){ u64 r=1%m; a%=m; while(e){ if(e&1) r=mulmod(r,a,m); a=mulmod(a,a,m); e>>=1;} return r; }
static u64 isqrt(u64 n){ if(n==0) return 0; u64 r=(u64)sqrtl((long double)n); while(r>0 && r*r>n) r--; while((r+1)*(r+1)<=n) r++; return r; }
static u64 gcd64(u64 a,u64 b){ while(b){ u64 t=a%b;a=b;b=t;} return a; }

static int *SP; static int NSP;
static void build_small_primes(int limit){
  char *s=calloc(limit+1,1); NSP=0;
  for(int i=2;i<=limit;i++) if(!s[i]){ NSP++; for(int j=2*i;j<=limit;j+=i) s[j]=1; }
  SP=malloc((size_t)NSP*sizeof(int)); int k=0;
  for(int i=2;i<=limit;i++) if(!s[i]) SP[k++]=i;
  free(s);
}
static int is_prime_u64(u64 n){
  static const u64 bases[]={2,3,5,7,11,13,17,19,23,29,31,37};
  if(n<2) return 0;
  for(int i=0;i<12;i++){ if(n%bases[i]==0) return n==bases[i]; }
  u64 d=n-1; int r=0; while(!(d&1)){ d>>=1; r++; }
  for(int i=0;i<12;i++){
    u64 x=powmod(bases[i],d,n); if(x==1||x==n-1) continue;
    int ok=0; for(int j=1;j<r;j++){ x=mulmod(x,x,n); if(x==n-1){ ok=1; break; } }
    if(!ok) return 0;
  }
  return 1;
}
typedef struct{ u64 q; int e; } PF;
/* trial division by primes <= 1e5; the cofactor must be prime (certified) */
static int factor_u64(u64 n, PF *f){
  int nf=0;
  for(int i=0;i<NSP;i++){ u64 p=(u64)SP[i]; if(p*p>n) break; if(n%p==0){ int e=0; while(n%p==0){n/=p;e++;} f[nf].q=p; f[nf].e=e; nf++; } }
  if(n>1){
    if(!is_prime_u64(n)){ fprintf(stderr,"factor_u64: composite cofactor %llu\n",(unsigned long long)n); exit(3);}
    f[nf].q=n; f[nf].e=1; nf++;
  }
  return nf;
}
/* factorisation of phi(p^2) = p(p-1) for a prime p <= 1e8 */
static int factor_phi(u64 p, PF *f){
  int nf=factor_u64(p-1,f);
  if(p<=100000ULL){ for(int i=0;i<nf;i++) if(f[i].q==p){ f[i].e++; return nf; } }
  f[nf].q=p; f[nf].e=1; return nf+1;
}
/* factorisation of a divisor d of a number with known factorisation */
static int factor_divisor(u64 d, const PF *f, int nf, PF *g){
  int ng=0; u64 rem=d;
  for(int i=0;i<nf;i++){ if(rem%f[i].q==0){ int e=0; while(rem%f[i].q==0){ rem/=f[i].q; e++; } g[ng].q=f[i].q; g[ng].e=e; ng++; } }
  if(rem!=1){ fprintf(stderr,"factor_divisor: %llu does not divide\n",(unsigned long long)d); exit(3); }
  return ng;
}
static u64 order_of(u64 g,u64 mod,u64 gorder,PF *f,int nf){
  u64 t=gorder;
  for(int i=0;i<nf;i++){ while(t%f[i].q==0 && powmod(g,t/f[i].q,mod)==1) t/=f[i].q; }
  return t;
}
/* ord of 2 modulo the odd number T' whose factorisation is ft (|T'| > 1) */
static u64 ord2_mod(u64 Tp, PF *ft, int nft){
  if(Tp==1) return 1;
  PF F[48]; int nF=0; u64 phiT=1;
  for(int i=0;i<nft;i++){
    u64 Q=ft[i].q; int E=ft[i].e; u64 ph=Q-1; for(int t=1;t<E;t++) ph*=Q;
    PF fq[24]; int nfq=factor_u64(Q-1,fq);
    for(int j=0;j<nfq;j++){ int found=0; for(int t=0;t<nF;t++) if(F[t].q==fq[j].q){ F[t].e+=fq[j].e; found=1; break; } if(!found) F[nF++]=fq[j]; }
    if(E>=2){ int found=0; for(int t=0;t<nF;t++) if(F[t].q==Q){ found=1; break; } if(!found){ F[nF].q=Q; F[nF].e=E-1; nF++; } }
    phiT*=ph;
  }
  return order_of(2,Tp,phiT,F,nF);
}

/* inverse of A modulo B (gcd must be 1); signed Bezout coefficients, reduced correctly */
static u64 inv_mod(u64 A,u64 B){
  int64_t a=(int64_t)(A%B), b=(int64_t)B, x0=1, x1=0;
  while(b){ int64_t q=a/b, t=a-q*b; a=b; b=t; int64_t tx=x0-q*x1; x0=x1; x1=tx; }
  if(a!=1){ fprintf(stderr,"inv_mod: not invertible\n"); exit(5); }
  int64_t r=x0%(int64_t)B; if(r<0) r+=(int64_t)B; return (u64)r;
}
/* ---- Pohlig-Hellman discrete log in <g> (mod M), order n fully factored ---- */
typedef struct{ u64 *key; u32 *val; u32 mask; } HT;
static HT ht_new(u32 size){ u32 s=16; while(s<2*size) s<<=1; HT h; h.key=malloc((size_t)s*8); h.val=malloc((size_t)s*4); h.mask=s-1;
  for(u32 i=0;i<s;i++) h.key[i]=0;
  return h; }
static inline u32 hmix(u64 x){ x^=x>>33; x*=0xff51afd7ed558ccdULL; x^=x>>33; x*=0xc4ceb9fe1a85ec53ULL; x^=x>>33; return (u32)x; }
static void ht_put(HT *h,u64 k,u32 v){ u32 i=hmix(k)&h->mask; while(h->key[i]!=0) i=(i+1)&h->mask; h->key[i]=k; h->val[i]=v; }
static int ht_get(HT *h,u64 k,u32 *out){ u32 i=hmix(k)&h->mask; while(h->key[i]!=0){ if(h->key[i]==k){ *out=h->val[i]; return 1; } i=(i+1)&h->mask; } return 0; }
/* dlog of t (in <gamma>, gamma of prime order q) base gamma */
static u64 dlog_prime_order(u64 M,u64 gamma,u64 q,u64 t){
  u64 m=isqrt(q); if(m*m<q) m+=1; HT h=ht_new((u32)(m+2)); u64 e=1;
  for(u64 i=0;i<m;i++){ ht_put(&h,e,(u32)i); e=mulmod(e,gamma,M); }
  u64 ginv=powmod(gamma,q-1,M); u64 gm=powmod(ginv,m,M); u64 cur=t; u64 res=0; int found=0;
  for(u64 t2=0;t2<=m;t2++){ u32 v; if(ht_get(&h,cur,&v)){ res=t2*m+v; found=1; break; } cur=mulmod(cur,gm,M); }
  free(h.key); free(h.val);
  if(!found||res>=q||powmod(gamma,res,M)!=t){ fprintf(stderr,"dlog_prime_order failed\n"); exit(4); }
  return res;
}
/* returns x in [0,n) with g^x == r (mod M); r must lie in <g>, n = prod of f[i].q^f[i].e */
static u64 ph_dlog(u64 M,u64 g,u64 n,PF *f,int nf,u64 r){
  u64 ginv=powmod(g,n-1,M);
  u64 x=0, mod=1;
  for(int i=0;i<nf;i++){
    u64 q=f[i].q; int e=f[i].e; u64 qe=1; for(int j=0;j<e;j++) qe*=q;
    u64 gamma=powmod(g,n/q,M);
    u64 xq=0, ck=1;
    for(int j=0;j<e;j++){
      u64 t=mulmod(powmod(ginv,xq,M),r%M,M);
      t=powmod(t,n/(q*ck),M);
      u64 c=dlog_prime_order(M,gamma,q,t);
      xq+=c*ck; ck*=q;
    }
    u64 inv=inv_mod(mod,qe);
    u64 diff=((xq%qe)+(qe-(x%qe)))%qe;
    u64 t=(u64)((u128)diff*inv%qe);
    x=x+mod*t; mod*=qe;
  }
  if(powmod(g,x,M)!=r%M){ fprintf(stderr,"ph_dlog failed (target not in subgroup)\n"); exit(4); }
  return x;
}
/* general CRT: *r1 (mod *m1) and r2 (mod m2); 0 when inconsistent */
static int crt2(u64 *r1,u64 *m1,u64 r2,u64 m2){
  u64 g=gcd64(*m1,m2), m1g=*m1/g, m2g=m2/g;
  u64 d=((r2%m2)+m2-(*r1%m2))%m2;
  if(d%g!=0) return 0;
  d/=g;
  u64 inv=inv_mod(m1g,m2g);
  u64 t=(u64)((u128)d*inv%m2g);
  u128 lcm=(u128)(*m1)*m2g;
  if(lcm> ~(u64)0){ fprintf(stderr,"crt overflow\n"); exit(5); }
  u64 x=(u64)(((u128)(*m1)*t+*r1)%(u64)lcm);
  *r1=x; *m1=(u64)lcm; return 1;
}

/* canonical certificate hash: SHA-256 over (p as u32 LE, k as u32 LE) for n = -N..N */
static void cert_hex(const void *d, char *out){ for(int i=0;i<32;i++) sprintf(out+2*i,"%02x",((const u8*)d)[i]); }
static const char *cert_hash(const u32 *wp,const u64 *wk,ll M2){
  static char hex[65]; sha256_ctx c; sha256_init(&c);
  for(ll m=0;m<M2;m++){ u8 b[8]={ (u8)wp[m],(u8)(wp[m]>>8),(u8)(wp[m]>>16),(u8)(wp[m]>>24), (u8)wk[m],(u8)(wk[m]>>8),(u8)(wk[m]>>16),(u8)(wk[m]>>24) }; sha256_update(&c,b,8); }
  u8 dig[32]; sha256_final(&c,dig); cert_hex(dig,hex); return hex;
}

/* Does prime p (odd, > p0) hit shift n?  If so writes the index.  data: q, phi, T', a. */
static int hit_test(ll n,u64 p,u64 q,u64 phi,u64 Tp,u64 a,u64 *kout){
  ll nq=((n%(ll)q)+(ll)q)%(ll)q; u64 r=(q-(u64)nq)%q;        /* -n (mod q) */
  if(a>=2){ u64 x=4%q; for(u64 k=1;k<a;k++){ if(x==r){ *kout=k; return 1; } x=mulmod(x,x,q); } }
  if(powmod(r,Tp,q)!=1) return 0;                              /* not in <x_a> */
  u64 g=powmod(2,powmod(2,a,phi),q);                          /* x_a */
  if(Tp==1){ if(r==1){ *kout=(a>=1)?a:1; return 1; } return 0; }   /* single-state cycle {1} at x_a, a >= 1 since x_0 = 2 != 1 */
  if(r==1) return 0;   /* with T' > 1 the cycle is x_a^(2^i); it contains 1 only if T' | 2^i, impossible for odd T' > 1 */
  PF f[24]; int nf=factor_phi(p,f);
  PF ft[24]; int nft=factor_divisor(Tp,f,nf,ft);
  u64 e=ph_dlog(q,g,Tp,ft,nft,r);                              /* e = dlog_{x_a}(r) */
  /* e must lie in <2> modulo T': componentwise, e^(ord_{Q^E}(2)) == 1 (mod Q^E) */
  u64 ri=0, mi=1; int okc=1;
  for(int j=0;j<nft && okc;j++){
    u64 Q=ft[j].q; int E=ft[j].e; u64 QE=1; for(int t=0;t<E;t++) QE*=Q;
    PF fh[40]; int nh=0;
    PF fq[24]; int nfq=factor_u64(Q-1,fq); for(int t=0;t<nfq;t++) fh[nh++]=fq[t];
    if(E>=2){ fh[nh].q=Q; fh[nh].e=E-1; nh++; }
    u64 h=Q-1; for(int t=1;t<E;t++) h*=Q;
    u64 hQ=order_of(2,QE,h,fh,nh);
    if(powmod(e%QE,hQ,QE)!=1) okc=0;
    if(okc){
      PF fh2[40]; int nh2=factor_divisor(hQ,fh,nh,fh2);
      u64 dj=ph_dlog(QE,2,hQ,fh2,nh2,e%QE);                  /* 2^i == e (mod Q^E) */
      okc=crt2(&ri,&mi,dj,hQ);
    }
  }
  if(!okc) return 0;
  /* k = a + i is unique modulo h = ord_{T'}(2) = mi; k must be >= 1 (the sequence starts at k = 1) */
  u64 k=a+ri; if(k==0) k=mi;
  *kout=k; return 1;
}

int main(int argc,char**argv){
  if(argc<5){ fprintf(stderr,"usage: %s N p0 P cert_out.bin\n",argv[0]); return 2; }
  ll N=atoll(argv[1]); ll p0=atoll(argv[2]); ll P=atoll(argv[3]); const char*out=argv[4];
  if(P>100000000LL){ fprintf(stderr,"P must be <= 1e8\n"); return 2; }
  if(p0>65530){ fprintf(stderr,"p0 must be <= 65530 (certificate encoding)\n"); return 2; }
  build_small_primes(100000);
  ll M2=2*N+1;
  u32 *wp=calloc((size_t)M2,4); u64 *wk=calloc((size_t)M2,8);
  u8 *seen=calloc((size_t)(M2/8+2),1);
  if(!wp||!wk||!seen){ fprintf(stderr,"alloc failed\n"); return 1; }
  double t0=now();
  /* ---------- phase 1: orbit sieve for primes <= p0 ---------- */
  u64 states_total=0; ll big_orbit=0,big_p=0; ll np=0;
  { char *c=calloc(p0+1,1); for(ll i=2;i<=p0;i++) if(!c[i]) for(ll j=2*i;j<=p0;j+=i) c[j]=1;
    for(ll i=2;i<=p0;i++) if(!c[i]) np++;
    int *pr=malloc((size_t)np*sizeof(int)); ll k=0; for(ll i=2;i<=p0;i++) if(!c[i]) pr[k++]=(int)i;
    for(ll idx=0; idx<np; idx++){
      ll p=pr[idx];
      if(p==2){
        ll start=((N%4)+4)%4;                       /* m - N == 0 (mod 4) */
        for(ll m=start;m<M2;m+=4){ size_t by=(size_t)(m>>3); u8 bit=(u8)(1u<<(m&7)); if(!(__atomic_fetch_or(&seen[by],bit,__ATOMIC_RELAXED)&bit)){ wp[m]=2; wk[m]=1; } }
        states_total+=1;
        continue;
      }
      u64 q=(u64)p*(u64)p, phi=(u64)p*((u64)p-1);
      PF f[24]; int nf=factor_phi((u64)p,f);
      u64 T=order_of(2,q,phi,f,nf); u64 a=(u64)__builtin_ctzll(T); u64 Tp=T>>a;
      PF ft[24]; int nft=factor_divisor(Tp,f,nf,ft);
      u64 h=ord2_mod(Tp,ft,nft);
      u64 L=(a==0)?h:(a-1)+h;
      states_total+=L; if((ll)L>big_orbit){ big_orbit=(ll)L; big_p=p; }
      double marks=(double)(M2)/(double)q+1.0;
      ll chunk=(ll)(65536.0/marks); if(chunk<1) chunk=1; if(chunk>(ll)L) chunk=(ll)L;
      #pragma omp parallel
      {
        #pragma omp for schedule(dynamic,1)
        for(ll ks=1; ks<=(ll)L; ks+=chunk){
          ll ke=ks+chunk-1; if(ke>(ll)L) ke=(ll)L;
          u64 x=powmod(2,powmod(2,(u64)ks,phi),q);
          for(ll k=ks;k<=ke;k++){
            u64 r=(q-(x%q))%q;                       /* -x (mod q) */
            u64 start=((r+(u64)(N%(ll)q))%q);        /* m == r + N (mod q) */
            for(ll m=(ll)start;m<M2;m+=(ll)q){
              size_t by=(size_t)(m>>3); u8 bit=(u8)(1u<<(m&7));
              /* tasks of one prime touch disjoint n, but neighbouring bits of `seen` share a
                 byte: the fetch-or must be atomic or a lost bit lets a later prime overwrite
                 the minimal witness */
              if(!(__atomic_fetch_or(&seen[by],bit,__ATOMIC_RELAXED)&bit)){ wp[m]=(u32)p; wk[m]=(u64)k; }
            }
            x=mulmod(x,x,q);
          }
        }
      }
    }
    free(pr); free(c);
  }
  fprintf(stderr,"phase1: %lld primes <= %lld, orbit states %llu, largest orbit %lld (p=%lld), %.2fs\n",np,p0,(unsigned long long)states_total,big_orbit,big_p,now()-t0);
  /* ---------- survivors after phase 1 ---------- */
  ll nsurv=0; for(ll m=0;m<M2;m++) if(wp[m]==0) nsurv++;
  fprintf(stderr,"phase1 survivors: %lld\n",nsurv);
  { ll shown=0; for(ll m=0;m<M2 && shown<12;m++) if(wp[m]==0){ fprintf(stderr,"  phase1 survivor n=%lld\n",m-N); shown++; } if(nsurv>12) fprintf(stderr,"  ... (%lld more)\n",nsurv-12); }
  if(nsurv>200000){ fprintf(stderr,"too many survivors for phase 2\n"); return 6; }
  ll *surv=malloc((size_t)(nsurv+1)*sizeof(ll)); { ll k=0; for(ll m=0;m<M2;m++) if(wp[m]==0) surv[k++]=m; }
  /* ---------- phase 2 table: primes in (p0,P] with T' and a ---------- */
  double t1=now();
  ll npr=0; u32 *PR=NULL; u64 *TP=NULL; u8 *AA=NULL;
  if(P>p0){
    char *comp=calloc((size_t)(P+1),1);
    if(!comp){ fprintf(stderr,"alloc failed (sieve)\n"); return 1; }
    for(ll i=2;i<=P;i++) if(!comp[i]) for(ll j=2*i;j<=P;j+=i) comp[j]=1;
    for(ll i=p0+1;i<=P;i++) if(!comp[i]) npr++;
    PR=malloc((size_t)npr*4); TP=malloc((size_t)npr*8); AA=malloc((size_t)npr);
    ll k=0; for(ll i=p0+1;i<=P;i++) if(!comp[i]) PR[k++]=(u32)i;
    free(comp);
    ll nTp1=0;
    #pragma omp parallel for schedule(dynamic,64) reduction(+:nTp1)
    for(ll i=0;i<npr;i++){
      u64 p=PR[i], q=p*p, phi=p*(p-1); PF f[24]; int nf=factor_phi(p,f);
      u64 T=order_of(2,q,phi,f,nf); AA[i]=(u8)__builtin_ctzll(T); TP[i]=T>>AA[i];
      if(TP[i]==1) nTp1++;
    }
    fprintf(stderr,"phase2 table: %lld primes in (%lld,%lld], %lld with odd part T'=1, %.2fs\n",npr,p0,P,nTp1,now()-t1);
    printf("phase2_primes=%lld primes_with_Tprime_1=%lld\n",npr,nTp1);
  }
  /* ---------- phase 2: each survivor scans primes upward until hit ---------- */
  #pragma omp parallel for schedule(dynamic,1)
  for(ll s=0;s<nsurv;s++){
    ll m=surv[s]; ll n=m-N;
    for(ll i=0;i<npr;i++){
      u64 p=PR[i], q=p*p, phi=p*(p-1), Tp=TP[i]; u64 a=AA[i]; u64 kf=0;
      if(hit_test(n,p,q,phi,Tp,a,&kf)){
        u64 chk=powmod(2,powmod(2,kf,phi),q);
        ll nq=((n%(ll)q)+(ll)q)%(ll)q;
        if(chk!=(q-(u64)nq)%q){ fprintf(stderr,"witness check failed p=%llu k=%llu n=%lld\n",(unsigned long long)p,(unsigned long long)kf,n); exit(8); }
        wp[m]=(u32)p; wk[m]=kf; break;
      }
    }
  }
  fprintf(stderr,"phase2 done: %.2fs\n",now()-t1);
  /* ---------- report ---------- */
  ll final_surv=0; u64 kmax=0; ll kmax_n=0; u32 pmax=0; ll pmax_n=0; ll nphase2=0;
  for(ll m=0;m<M2;m++){
    if(wp[m]==0){ final_surv++; }
    else { if(wk[m]>kmax){kmax=wk[m];kmax_n=m-N;} if(wp[m]>pmax){pmax=wp[m];pmax_n=m-N;} if(wp[m]>p0) nphase2++; }
  }
  sha256_ctx c; sha256_init(&c);
  for(ll m=0;m<M2;m++){ u8 b[4]={ (u8)wp[m],(u8)(wp[m]>>8),(u8)(wp[m]>>16),(u8)(wp[m]>>24) }; sha256_update(&c,b,4); }
  u8 dig[32]; sha256_final(&c,dig);
  printf("N=%lld p0=%lld P=%lld\n",N,p0,P);
  printf("phase1_primes=%lld orbit_states=%llu largest_orbit=%lld largest_orbit_p=%lld\n",np,(unsigned long long)states_total,big_orbit,big_p);
  printf("phase1_survivors=%lld final_survivors=%lld phase2_witnesses=%lld\n",nsurv,final_surv,nphase2);
  for(ll m=0;m<M2;m++) if(wp[m]==0) printf("SURVIVOR %lld\n",m-N);
  printf("max_witness_p=%u max_witness_n=%lld max_witness_k=%llu max_witness_k_n=%lld\n",pmax,pmax_n,(unsigned long long)kmax,kmax_n);
  printf("sha256_wp=");
  for(int i=0;i<32;i++) printf("%02x",dig[i]);
  printf("\n");
  /* certificate: 6-byte records (u16 p, u32 k); witnesses with p>65535 or k>=2^32 and survivors go to a sidecar */
  ll nside=0;
  for(ll m=0;m<M2;m++){
    if(wp[m]==0) nside++;
    else if(wp[m]>65535 || wk[m]>=0xFFFFFFFFULL) nside++;
  }
  printf("certificate_sha256_le_u32_p_u32_k=%s\n",cert_hash(wp,wk,M2));
  if(strcmp(out,"none")!=0){
    FILE *fo=fopen(out,"wb"); if(!fo){ perror("open"); return 1; }
    char side[1024]; snprintf(side,sizeof(side),"%s.side.txt",out); FILE *fs=fopen(side,"w");
    if(!fs){ perror("open side"); return 1; }
    for(ll m=0;m<M2;m++){
      u16 pp; u32 kk;
      if(wp[m]!=0 && (wp[m]>65535 || wk[m]>=0xFFFFFFFFULL)){ fprintf(fs,"W %lld %u %llu\n",m-N,wp[m],(unsigned long long)wk[m]); pp=0xFFFF; kk=0xFFFFFFFF; }
      else if(wp[m]==0){ fprintf(fs,"S %lld\n",m-N); pp=0; kk=0; }
      else { pp=(u16)wp[m]; kk=(u32)wk[m]; }
      u8 rec[6]={ (u8)pp,(u8)(pp>>8),(u8)kk,(u8)(kk>>8),(u8)(kk>>16),(u8)(kk>>24) };
      fwrite(rec,1,6,fo);
    }
    fclose(fo); fclose(fs);
  }
  printf("sidecar_entries=%lld total_time=%.2fs\n",nside,now()-t0);
  return 0;
}

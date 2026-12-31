/* full_sieve_scan.c - sieve all primes below N = 2e9 and record, for every gap pair (a,b) with a,b <= 40,
 * the longest chain of consecutive primes with alternating gaps a,b. Output: a b length+1 first_prime count
 * (the printed length is one more than the number of primes; subtract 1).
 * Murtadha A. Sultan, 2026. Build: gcc -O3 -march=native full_sieve_scan.c -o full_sieve_scan */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define N 2000000000ULL
#define MG 40
int main(){
  uint64_t half=N/2+1; uint8_t *s=calloc(half/8+1,1); // bit=1 composite, index i -> 2i+1
  for(uint64_t i=1;(2*i+1)*(2*i+1)<=N;i++) if(!(s[i>>3]>>(i&7)&1)){uint64_t p=2*i+1;for(uint64_t j=p*p/2;j<half;j+=p) s[j>>3]|=1<<(j&7);}
  static long best[MG+1][MG+1]; static uint64_t bstart[MG+1][MG+1]; static long cnt[MG+1][MG+1];
  uint64_t prev=2, prevg=0, runstart=0; long run=0; int pa=0,pb=0;
  for(uint64_t i=1;i<half;i++){ if(s[i>>3]>>(i&7)&1) continue; uint64_t p=2*i+1; if(p>N)break;
    uint64_t g=p-prev;
    if(prevg && g!=prevg && g<=MG && prevg<=MG){
      int a=g<prevg?g:prevg,b=g<prevg?prevg:g;
      if(run>0 && a==pa && b==pb) run++;
      else { if(run>0){ if(run+1>best[pa][pb]){best[pa][pb]=run+1;bstart[pa][pb]=runstart;cnt[pa][pb]=0;} if(run+1==best[pa][pb])cnt[pa][pb]++; }
             pa=a;pb=b;run=2;runstart=prev-prevg; }
    } else { if(run>0){ if(run+1>best[pa][pb]){best[pa][pb]=run+1;bstart[pa][pb]=runstart;cnt[pa][pb]=0;} if(run+1==best[pa][pb])cnt[pa][pb]++; } run=0; }
    prevg=g; prev=p; }
  for(int a=2;a<=MG;a+=2)for(int b=a+2;b<=MG;b+=2) if(best[a][b]) printf("%d %d %ld %llu %ld\n",a,b,best[a][b]+1,(unsigned long long)bstart[a][b],cnt[a][b]);
}

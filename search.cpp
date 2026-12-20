// Exhaustive producer. GNU C++20. No input tables.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
#include <ctime>
using namespace std;
using U = uint64_t;
using Wide = unsigned __int128;
const Wide L = Wide(1000000000000000000ULL)*100000;
const U W=360360, D=300000000000ULL;
constexpr int K=120, Q=37*41;
uint16_t initial[Q][64];
void need(bool x){ if(!x) throw runtime_error("invalid"); }
string str(Wide x){string s; do{s=char('0'+x%10)+s;x/=10;}while(x);return s;}
Wide number(string s){
 Wide x=0; need(!s.empty()&&s.size()<=23);
 for(char c:s){need('0'<=c&&c<='9'); x=x*10+(c-'0');}
 return x;
}
int tau(U x){
 need(x!=0);
 int t=1;
 for(U p=2;p*p<=x;p++){
   int e=1;while(x%p==0)x/=p,e++;
   t*=e;
 }
 return t*(1+(x>1));
}
U divisor(U m,U r,int k){return gcd(m, r>=U(k)?r-k:k-r);}
vector<U> rows{0};
U M=W;
void wheel(){
 for(int p: {2,2,2,3,17,19,23,29,31}){
  vector<U> next;
  for(U r:rows){
   bool bad[32]{};
   for(int k=1;k<=K;k++){
    U d=divisor(M,r,k);
    if(d>D/p || 4*tau(d)<k+3 || 2*tau(d*p)<k+3)continue;
    for(int j=0;j<p;j++)
     if((r+M*j+M*p-k)%(d*p)==0)bad[j]=true;
   }
   for(int j=0;j<p;j++)if(!bad[j])next.push_back(r+j*M);
  }
  rows.swap(next);M*=p;
  fprintf(stderr,"modulus %lu rows %zu\n",M,rows.size());
 }
}
vector<int> primes;
constexpr int tile=4096, bytes=tile/8, limit=1021;
struct Pattern {
 int p,inv,stride;
 U reciprocal;
 alignas(64) uint8_t bits[limit+bytes];
 unsigned char good[limit];
 unsigned rem(unsigned t)const{
  unsigned r=t-p*((reciprocal*t)>>32);
  return r>=unsigned(p)?r-p:r;
 }
};
Pattern patterns[200];
int np,fast;
void init(int cutoff){
 for(int i=2;i<=65536;i++){
  bool ok=true;
  for(int p:primes){if(p*p>i)break; if(i%p==0){ok=false;break;}}
  if(!ok)continue;
  primes.push_back(i);
  if(i<37||i>limit)continue;
  need(np<200);auto &a=patterns[np++];a.p=i;a.inv=1;
  while((M%i)*a.inv%i!=1)a.inv++;
  if(i<=cutoff&&i>41){
   need(np<=64);
   int scale=1;
   while(scale*(8*Q%i)%i!=1)scale++;
   for(int j=0;j<Q;j++)initial[j][np-1]=scale*j%i;
   a.stride=(scale*8)%i;
  }
  a.reciprocal=(U(1)<<32)/i;
  if(i<=cutoff)fast=np;
 }
 need(np<200&&fast>0);
}
U baseD[K+1];int baseT[K+1];
void setup(Wide first,U r){
 int ks[K],l=0;
 for(int k=1;k<=K;k++){
  U d=baseD[k]=divisor(M,r,k);
  int t=baseT[k]=2*tau(d);
  if(2*t>=k+3)ks[l++]=k;
 }
 for(int z=0;z<np;z++){
  auto &a=patterns[z];int p=a.p,b=first%p;
  bool packed=z<fast&&p>41;
  if(packed)memset(a.bits,255,p);else memset(a.good,1,p);
  for(int j=0;j<l;j++){
   int k=ks[j]; if(baseD[k]*p>D)continue;
   int t=(k+p-b)*a.inv%p;
   if(packed){
    for(int i=(t*a.stride)%p;i<8*p;i+=p)a.bits[i/8]&=~(1u<<(i%8));
   }else a.good[t]=0;
  }
  if(packed){
   for(int len=p;len<p+bytes;len*=2)
    memcpy(a.bits+len,a.bits,min(len,p+bytes-len));
  }
 }
}
FILE *extra;
U passed1=0,passed2=0,passed3=0,missing=0;
Wide mass=0;
void residual(Wide n){
 // Try larger shifts using a fresh trial-division sieve.
 constexpr int H=1200;
 U d[H+1]; int t[H+1];
 fill_n(d,H+1,1);fill_n(t,H+1,2);
 for(int p:primes){
  int b=n%p;
  for(int k=b?b:p;k<=H;k+=p){
   if(d[k]>D/p)continue;
   int e=1;U pe=p;
   while(d[k]*pe<=D/p && (n-k)%(pe*p)==0)e++,pe*=p;
   d[k]*=pe;t[k]*=e+1;
   if(t[k]>=k+3){
    need((n-k)%d[k]==0 && 2*tau(d[k])>=k+3);
    need(fprintf(extra,"%s %d %lu\n",str(n).c_str(),k,d[k])>0);
    return;
   }
  }
 }
 missing++;
 printf("unresolved %s\n",str(n).c_str());fflush(stdout);
}
void tail(Wide n){
 U d[K+1];int t[K+1];
 memcpy(d,baseD,sizeof d);memcpy(t,baseT,sizeof t);
 for(int z=0;z<np;z++){
  int p=patterns[z].p,b=n%p;
  for(int k=b?b:p;k<=K;k+=p){
   if(d[k]*p>D)continue;
   d[k]*=p;t[k]*=2;
   if(t[k]>=k+3)return;
  }
 }
 passed3++;residual(n);
}
void scan(Wide first,unsigned size,U r){
 setup(first,r);
 int js[Q],count=0;
 for(int j=0;j<Q;j++)if(patterns[0].good[j%37]&&patterns[1].good[j%41])js[count++]=j;
 for(int l=0;l<count;l++){
  unsigned x=js[l];
  if(x>=size)continue;
  unsigned amount=(size-1-x)/Q+1;
  uint16_t phase[64];
  memcpy(phase,initial[x],sizeof phase);
  alignas(64) unsigned char field[bytes];
  for(U a=0;a<amount;a+=tile){
   memset(field,255,bytes);
   for(int i=2;i<fast;i++){
    auto &pat=patterns[i];auto data=pat.bits+phase[i];
    for(int j=0;j<bytes;j++)field[j]&=data[j];
    phase[i]=pat.rem(phase[i]+bytes);
   }
   for(unsigned j=0;j<bytes;j+=8){
    U v;memcpy(&v,field+j,8);
    while(v){
     U u=a+8*j+countr_zero(v);v&=v-1;
     if(u>=amount)continue;
     u=x+Q*u;
     passed1++;
     int i=fast;
     for(;i<np;i++)if(!patterns[i].good[patterns[i].rem(u)])break;
     if(i==np){
      Wide n=first+Wide(M)*u;
      need(passed2<1000000000ULL);
      passed2++;mass+=n-L;tail(n);
     }
    }
   }
  }
 }
}
int main(int argc,char **argv){
 static_assert(endian::native==endian::little);
 need(argc==3||argc==4);
 extra=fopen(argv[2],"w");need(extra!=nullptr);
 Wide diff=number(argv[1]);
 need(diff&&diff<=Wide(1000000000000000000ULL)*10000);
 wheel();init(251);need(fast>2);
 size_t cap=argc==4?size_t(number(argv[3])):rows.size();
 need(cap<=rows.size());
 Wide total=0;
 fprintf(stderr,"setup %.3fs\n",double(clock())/CLOCKS_PER_SEC);
 for(size_t i=0;i<cap;i++){
  U r=rows[i];Wide first=L+1+(r+M-U((L+1)%M))%M;
  if(first<=L+diff){
   Wide size=(L+diff-first)/M+1;need(size<=UINT32_MAX);
   scan(first,size,r);total+=size;
  }
  if((i+1)%20000==0||i+1==cap){
    printf("%zu %s %lu %lu %s %lu %lu\n",i+1,str(total).c_str(),passed1,passed2,str(mass).c_str(),passed3,missing);fflush(stdout);
    fprintf(stderr,"%zu %.3fs\n",i+1,double(clock())/CLOCKS_PER_SEC);
  }
 }
 need(fclose(extra)==0);
 if(!missing && cap==rows.size())
  printf("range %s %s %zu %s %lu %s %lu\n",str(L).c_str(),str(L+diff).c_str(),rows.size(),str(total).c_str(),passed2,str(mass).c_str(),passed3);
 return missing?2:0;
}

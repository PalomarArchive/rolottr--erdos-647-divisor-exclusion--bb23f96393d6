// Independent deterministic replay. GNU C++20.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
namespace replay {
using namespace std;
using Z=__uint128_t;
using word=uint64_t;
constexpr Z low=Z(1000000000000)*100000000000ULL;
constexpr Z high=Z(1040000000000)*100000000000ULL;
constexpr word start=360360, bound=300000000000ULL;
constexpr int K=120, Q=37*43, blocks=64, split=239;
constexpr array<int,9> lifts{2,3,2,2,19,17,29,23,31};
constexpr word wheel=[](){word v=start; for(int p:lifts)v*=p; return v;}();
void require(bool b,const char *s){
 if(!b){cerr<<"REJECT "<<s<<'\n';exit(1);}
}
string dec(Z x){return x<10?string(1,'0'+x%10):dec(x/10)+char('0'+x%10);}
Z read(istream& f) {
 string s;require(bool(f>>s)&&s.size()<=36,"missing or oversized field");
 Z x=0;
 for(char c:s){
  require('0'<=c&&c<='9',"nondecimal");
  x=10*x+(c-'0');
 }
 return x;
}
int count_divisors(word v){
 require(v>0&&v<=bound,"divisor size");
 int res=1;
 for(word a=2;a<=v/a;a++)if(v%a==0){
  int e=1;
  do{v/=a;++e;}while(v%a==0);
  res*=e;
 }
 return v==1?res:2*res;
}
bool valid(Z n,word k,word d){
 return k>0&&k<n&&d>0&&d<=bound&&Z(d)*d<n-k&&(n-k)%d==0
        &&k+3<=word(2*count_divisors(d));
}
struct Stats {
 Z rows=0,positions=0,after=0,sum=0,extras=0;
 bool operator==(const Stats&)const=default;
 void print()const{
  cout<<"range "<<dec(low)<<' '<<dec(high)<<' '<<dec(rows)<<' '<<dec(positions)
      <<' '<<dec(after)<<' '<<dec(sum)<<' '<<dec(extras)<<endl;
 }
} expected,observed;
map<Z,pair<int,word>> certificates;
void load(const char* path){
 ifstream f(path);string tag;f>>tag;
 require(tag=="range"&&read(f)==low&&read(f)==high,"endpoints");
 expected={read(f),read(f),read(f),read(f),read(f)};
 require(expected.extras<=1000000,"record count");
 for(Z i=0;i<expected.extras;i++){
  Z n=read(f),k=read(f),d=read(f);
  require(n>low&&n<=high&&n%start==0&&k<=1200&&d<=bound&&valid(n,k,d),
          "invalid certificate");
  require(certificates.emplace(n,make_pair(int(k),word(d))).second,"duplicate");
 }
 f>>ws;require(f.eof()&&!f.bad(),"extra records");
}
vector<int> tau(start+1);
void initial(){
 for(int a=1;a<=int(start);a++)
  for(int b=a;b<=int(start);b+=a)tau[b]++;
 for(word r=1;r<start;r++){
  bool killed=false;
  for(int k=1;k<=24;k++){
   word d=gcd(start,start+r-k);
   if(2*tau[d]>=k+3){killed=true;break;}
  }
  require(killed,"initial wheel");
 }
}
struct State {
 word div[K+1]{};
 int ways[K+1]{};
 State(){
  for(int k=1;k<=K;k++){
   div[k]=gcd(start,word(k));
   ways[k]=tau[div[k]];
   require(2*ways[k]<k+3,"initial zero class");
  }
 }
 // The modulus grows by p. Each gcd stays fixed or grows by p.
 bool lift(word newmod,word r,int p){
  int b=r%p;
  for(int k=b?b:p;k<=K;k+=p){
   if((newmod+r-k)%(div[k]*p))continue;
   int e=1;
   for(word x=div[k];x%p==0;x/=p)e++;
   div[k]*=p;
   ways[k]=ways[k]/e*(e+1);
   require(div[k]<=bound,"large base gcd");
   if(2*ways[k]>=k+3)return false;
  }
  return true;
 }
};
int inverse(int a,int p){
 for(int i=1;i<p;i++)if(i*a%p==1)return i;
 require(false,"nonunit");return 0;
}
vector<int> primes;
struct Band {
 int p,delta,index;
 word table[split+blocks];
 void build(const uint8_t* ok) {
  // At phase i, the next 64 bits include positions i through i+63.
  word window=0;
  for(int i=0;i<64;i++)window|=word(ok[i%p])<<i;
  int off=0,j=delta;
  for(int i=0;i<p;i++){
   table[off]=window;
   window=(window>>1)|(word(ok[j])<<63);
   if(++j==p)j=0;
   off+=index;if(off>=p)off-=p;
  }
  for(int i=p;i<p+blocks;i++)table[i]=table[i-p];
 }
};
Band bands[64];
int nb=0;
uint16_t rotation[Q+1][64];
struct Test {unsigned p; uint8_t ok[1024];};
Test tests[200];int nt=0;
void prepare(){
 for(int p=37;p<=1021;p++){
  if(count_divisors(p)!=2)continue;
  primes.push_back(p);
  if(p==37||p==43||p>split){
   require(nt<200,"too many tests");
   tests[nt++].p=p;
  }else{
   require(nb<64,"too many bands");
   int u=inverse(64*Q%p,p);
   for(int a=1;a<=Q;a++)rotation[a][nb]=a*u%p;
   bands[nb++]={p,64%p,inverse(64%p,p),{}};
  }
 }
 require(nt>2&&tests[0].p==37&&tests[1].p==43,"sieve factors");
}
void configure(Z origin,const State& s){
 int keys[K],len=0;
 for(int k=1;k<=K;k++)if(4*s.ways[k]>=k+3)keys[len++]=k;
 auto fillAllowed=[&](int p,int stride,uint8_t* out){
  uint8_t ok[1024];
  fill_n(ok,p,1);
  for(int j=0;j<len;j++){
   int k=keys[j];
   if(s.div[k]<=bound/p)ok[k%p]=0;
  }
  int b=origin%p, step=(wheel%p)*stride%p;
  for(int u=0;u<p;u++){
   out[u]=ok[b];
   b+=step;if(b>=p)b-=p;
  }
 };
 for(int z=0;z<nt;z++)fillAllowed(tests[z].p,1,tests[z].ok);
 for(int z=0;z<nb;z++){
  uint8_t cycle[split];
  fillAllowed(bands[z].p,Q,cycle);
  bands[z].build(cycle);
 }
}
template<class Output> void visit(unsigned span,Output emit){
 // u = a + Q*(64*w + bit), with 1 <= u <= span.
 for(unsigned a=1;a<=Q&&a<=span;a++){
  if(!tests[0].ok[a%37]||!tests[1].ok[a%43])continue;
  unsigned last=(span-a)/Q;
  uint16_t at[64];copy_n(rotation[a],nb,at);
  for(unsigned w=0;64*w<=last;w+=blocks){
   alignas(64) word keep[blocks];
   fill_n(keep,blocks,~word(0));
   for(int z=0;z<nb;z++){
    const auto& b=bands[z];
    const word *part=b.table+at[z];
    for(int i=0;i<blocks;i++)keep[i]&=part[i];
    int next=at[z]+b.delta;
    at[z]=(next<b.p?next:next-b.p);
   }
   for(int i=0;i<blocks;i++){
    word mask=keep[i];
    while(mask!=0){
     unsigned t=64*(w+i)+countr_zero(mask);
     mask&=mask-1;
     if(t>last)break;
     unsigned u=a+Q*t;
     int z=2;
     while(z<nt&&tests[z].ok[u%tests[z].p])++z;
     emit(u,z==nt);
    }
   }
  }
 }
}
void finish(Z n,const State& s){
 // Multiply in the first power of each extra prime that fits.
 State cur=s;
 for(int p:primes){
  int residue=n%p;
  for(int k=residue?residue:p;k<=K;k+=p){
   if(cur.div[k]>bound/p)continue;
   cur.div[k]*=p;
   cur.ways[k]*=2;
   if(cur.ways[k]*2>=k+3){
    require(valid(n,k,cur.div[k]),"tail arithmetic");
    return;
   }
  }
 }
 require(certificates.erase(n)==1,"missing fallback");
 ++observed.extras;
}
void row(word r,const State& s){
 word l=(low-r)/wheel,h=(high-r)/wheel;
 Z origin=Z(l)*wheel+r;
 require(origin<=low&&origin+wheel>low&&Z(h)*wheel+r<=high&&
         Z(h+1)*wheel+r>high&&h-l<100000000,"row endpoints");
 observed.positions+=h-l;
 configure(origin,s);
 visit(h-l,[&](unsigned u,bool alive){
  if(!alive)return;
  Z n=origin+Z(u)*wheel;
  require(low<n&&n<=high&&n%wheel==r,"survivor address");
  ++observed.after;observed.sum+=n-low;
  finish(n,s);
 });
 if(++observed.rows%20000==0)
  cerr<<dec(observed.rows)<<" rows "<<double(clock())/CLOCKS_PER_SEC<<" s\n";
}
template<class F> void enumerate(word m,word r,const State& s,size_t depth,F& process){
 if(depth==lifts.size()){
  require(m==wheel&&r<m&&r%start==0,"leaf");
  process(r,s);return;
 }
 int p=lifts[depth];
 for(int j=0;j<p;j++){
  word v=r+j*m;
  State child=s;
  if(child.lift(m*p,v,p))enumerate(m*p,v,child,depth+1,process);
 }
}
void selftest(){
 // Compare complete bit and scalar output with direct gcd and trial counts.
 // r=0 has the fewest active shifts and admits many survivors.
 State s;
 for(int k=1;k<=K;k++){
  s.div[k]=gcd(wheel,word(k));
  s.ways[k]=count_divisors(s.div[k]);
 }
 Z origin=low/wheel*wheel;
 configure(origin,s);
 constexpr unsigned span=7000123;
 vector<unsigned char> have(span+1),want(span+1);
 visit(span,[&](unsigned u,bool alive){
  require(0<u&&u<=span&&have[u]==0,"duplicate or out of range");
  have[u]=1+alive;
 });
 word c=0,f=0;
 vector<array<bool,1024>> forbidden;
 for(int p:primes){
  array<bool,1024> holes{};
  for(int k=1;k<=K;k++){
   word d=gcd(wheel,word(k))*p;
   if(d<=bound&&2*count_divisors(d)>=k+3)holes[k%p]=true;
  }
  forbidden.push_back(holes);
 }
 for(unsigned i=1;i<=span;i++){
  Z n=origin+Z(i)*wheel;
  size_t z=0;
  while(z<primes.size()&&!forbidden[z][n%primes[z]])++z;
  if(z==primes.size()){want[i]=2;++f;}
  else if(primes[z]>split)want[i]=1;
  c+=want[i]!=0;
 }
 require(have==want&&f>0,"direct comparison");
 auto it=find(have.begin(),have.end(),2);
 unsigned last=it-have.begin();
 *it=0;require(have!=want,"omission undetected");
 vector<unsigned> end;
 visit(last,[&](unsigned u,bool alive){if(alive)end.push_back(u);});
 require(end.size()==1&&end[0]==last,"inclusive final candidate");
 end.clear();
 visit(last-1,[&](unsigned u,bool alive){if(alive)end.push_back(u);});
 require(end.empty(),"truncation");
 cout<<"direct "<<span<<" after packed "<<c<<" final "<<f<<" first "<<last<<endl;
 require(valid(25,1,2)&&!valid(24,2,2)&&!valid(25,0,1)&&!valid(25,25,1),
         "small controls");
 cout<<"small controls and omission detected"<<endl;
}
} // namespace replay
int main(int argc,char **argv){
 using namespace replay;
 require(argc==2,"supply a certificate or --self-test");
 initial();prepare();
 if(string(argv[1])=="--self-test"){selftest();return 0;}
 load(argv[1]);
 State root;
 enumerate(start,0,root,0,row);
 observed.print();
 require(certificates.empty(),"unused certificates");
 require(observed==expected,"coverage mismatch");
 cout<<"all classes complete"<<endl;
}

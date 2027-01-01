// Exhaustion of seven-qubit codes with six independent Pauli symmetries.
#include <complex>
#include <array>
#include <vector>
#include <utility>
#include <algorithm>
#include <numeric>
#include <map>
#include <set>
#include <iostream>
#include <bitset>
using namespace std;
int b(int i) {return 1<<i;}
int pc(int x){return __builtin_popcount(x);}
int edge[7][7],tau[6][1<<11],rho[6][1<<10],cl[128];
struct Graph{
  int A; int adj[7]={};
  Graph(int g):A(g){
    for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)
      if(g&edge[i][j]){adj[i]|=b(j);adj[j]|=b(i);}
  }
  int syndrome(int v)const{
    int t=0;for(;v;v&=v-1)t^=adj[__builtin_ctz(v)];return t;
  }
  int lcomp(int j)const{return A^cl[adj[j]];}
  int trans(int j)const{return tau[j][A&2047]|rho[j][A>>11];}
};
void setup(){
 int d=0;for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)edge[i][j]=edge[j][i]=b(d++);
 for(int v=0;v<128;v++)for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)
    if((v&b(i))&&(v&b(j)))cl[v]|=edge[i][j];
 for(int k=0;k<6;k++){
  int p[]={0,1,2,3,4,5,6};swap(p[k],p[k+1]);
  for(int i=0;i<7;i++)for(int j=i+1;j<7;j++){
    int x=edge[i][j],y=edge[p[i]][p[j]];
    if(x<2048){for(int r=0;r<2048;r++)if(x&r)tau[k][r]|=y;}
    else {for(int r=0;r<1024;r++)if(x&(r<<11))rho[k][r]|=y;}
  }
 }
}
vector<int> graphs(){
 vector<int> rep,q;
 vector<bool> seen(1<<21,0);
 for(int r=0;r<(1<<21);r++)if(!seen[r]){
    rep.push_back(r);q.clear();seen[r]=1;q.push_back(r);
    auto put=[&](int h){if(!seen[h]){seen[h]=1;q.push_back(h);}};
    for(size_t k=0;k<q.size();k++){
      Graph g(q[k]);for(int j=0;j<7;j++)put(g.lcomp(j));
      for(int j=0;j<6;j++)put(g.trans(j));
    }
 }
 return rep;
}
vector<int> colwt(const Graph&g){
 vector<int> w(128);for(int x=0;x<128;x++)w[x]=x|g.syndrome(x);return w;
}
using L=array<int,3>;
using Lines=array<L,7>;
struct Flat {
 Lines a; // listed with repetitions
 vector<int> types;
 int rank;
 Flat(int g,int u,int v=0,int w=0,int z=0,int y=0) {
  Graph graph(g);
  int sv[]={u,v,w,z,y};rank=7;
  for(int k=0;k<5;k++)if(sv[k]){
    rank--;int m=1<<__builtin_ctz(sv[k]);
    for(int j=k+1;j<5;j++)if(sv[j]&m)sv[j]^=sv[k];
  }
  auto f=[&](int x){
    for(int t:sv)if(t&&(x&(t&-t)))x^=t;
    return x;
  };
  for(int i=0;i<7;i++){
    int x=f(b(i)),z=f(graph.adj[i]);a[i]={x,z,x^z};
  }
  int mult[128]={};for(L l:a)for(int t:l)mult[t]++;
  for(auto &l:a){
   sort(l.begin(),l.end());L w={};
   for(int j=0;j<3;j++)w[j]=l[j]?mult[l[j]]:24;
   sort(w.begin(),w.end());types.push_back(w[0]+32*w[1]+1024*w[2]);
  }
  // prioritize rare types, then small extensions
  bool inz[128]={};inz[0]=1;vector<int> span={0};
  for(int pos=0;pos<7;pos++){
    int best=-1,bv=-5000;
    for(int j=pos;j<7;j++){
      int score=count(types.begin(),types.end(),types[j])*(-1);
      for(int x:a[j])if(inz[x])score+=20;
      if(score>bv){bv=score;best=j;}
    }
    swap(a[pos],a[best]);swap(types[pos],types[best]);
    for(int x:a[pos])if(!inz[x]){
     int n=span.size();for(int j=0;j<n;j++)inz[x^span[j]]=1,span.push_back(x^span[j]);
    }
  }
  if(span.size()!=size_t(1<<rank))abort();
 }
 vector<int> inv()const{
  vector<int>sig=types;sort(sig.begin(),sig.end());
  // frequencies of weight of subgroup elements from character group
  int m[8]={};
  for(int x=0;x<128;x++){
    int n=0;for(L l:a)n+=((__builtin_parity(x&l[0]))||(__builtin_parity(x&l[1])));
    m[n]++;
  }
  sig.insert(sig.end(),m,m+8);return sig;
 }
 bool same(const Flat &o)const{
  int image[128],rev[128];int dom[128]={};
  fill(image,image+128,-1);fill(rev,rev+128,-1);image[0]=rev[0]=0;
  int n=1;
  auto add=[&](int x,int y){
   if(image[x]!=-1)return image[x]==y;
   if(rev[y]!=-1)return false;
   for(int k=0;k<n;k++){int xx=x^dom[k],yy=y^image[dom[k]];image[xx]=yy;rev[yy]=xx;dom[k+n]=xx;}
   n+=n;return true;
  };
  auto rec=[&](auto &&go,int i,int mask)->bool{
   if(i==7)return true;
   for(int j=0;j<7;j++)if(!(mask&b(j))&&types[i]==o.types[j]){
     L l=o.a[j];int prev=n;
     do{
       if(add(a[i][0],l[0])&&add(a[i][1],l[1])&&go(go,i+1,mask|b(j)))return true;
       while(n>prev){int x=dom[--n];rev[image[x]]=-1;image[x]=-1;}
     }while(next_permutation(l.begin(),l.end()));
   }
   return false;
  };
  return rec(rec,0,0);
 }
};
struct Families{
 map<vector<int>,vector<Flat>> known;
 bool introduce(const Flat&f){
   auto &x=known[f.inv()];for(const auto&g:x)if(f.same(g))return false;
   x.push_back(f);return true;
 }
};
using W=unsigned long long;
struct Bits{
 W a[6]={};
 void set(int j){a[j/64]|=1ULL<<(j%64);}
 void erase(int j){a[j/64]&=~(1ULL<<(j%64));}
 bool has(int j){return (a[j/64]>>(j%64))&1;}
 int pop(){for(int k=0;k<6;k++)if(a[k])return k*64+__builtin_ctzll(a[k]);return -1;}
 Bits operator&(const Bits&r)const{Bits res;for(int i=0;i<6;i++)res.a[i]=a[i]&r.a[i];return res;}
 Bits operator-(const Bits&r)const{Bits res;for(int i=0;i<6;i++)res.a[i]=a[i]&~r.a[i];return res;}
};
struct Instance{
 int r,u;
 int masks[64][6]={};int cnt[64]={};
 // idx = axis +3*sign
 int proj(int t){int p=u&-u; if(t&p)t^=u;return (t&(p-1))|((t>>1)&-p);}
 Instance(int r,int u):r(r),u(u){
   Graph g(r);int p=u&-u;
   for(int i=0;i<7;i++)for(int x=0;x<2;x++)for(int z=1-x;z<2;z++){
     int t=(x*g.adj[i])^(z*b(i)),X=(t&p)!=0,Z=x&&((u&b(i))!=0);
     int d=proj(t);cnt[d]++;
     for(int j=0;j<6;j++){
       int axis=j%3,sign=j/3;
       int flip=1^((axis!=1)*Z)^((axis!=0)*X); // axis 0=X,1=Z,2=Y
       masks[d][j]|=b(axis+3*(sign^flip));
     }
   }
 }
 bool compatible(int i,int j)const{
   int d=(i^j)&63;int x=i>>6,y=j>>6;
   if(d==0)return x%3==y%3&&x!=y&&!cnt[0];
   return !cnt[d]||masks[d][x]==b(y);
 }
 bool allowed(int j)const{return !cnt[0]||masks[0][j>>6]==b(j>>6);}
};
struct DFS{
 Instance g;
 Bits cand,link[384];
 W visits=0;
 int goal=25;
 int index[384],rev[384];int pick[40]={};int best=0;
 DFS(int r,int u,int target=25):g(r,u),goal(target){
  // A different vertex ordering speeds up the disconnected one-edge graph.
  for(int i=0;i<384;i++){
    index[i]=(r==1&&u==124)?(i%6)*64+i/6:i;
    rev[index[i]]=i;
  }
  for(int i=0;i<384;i++)if(g.allowed(index[i])){
    cand.set(i);
    for(int j=0;j<384;j++)if(g.allowed(index[j])&&g.compatible(index[i],index[j]))link[i].set(j);
  }
 }
 bool solve(int n,Bits p){
   if(n==goal)return true;

   visits++;best=max(best,n);
   int order[384],ceil[384],sz=0,c=0;
   for(Bits t=p;t.pop()>=0;){
     c++;Bits z=t;
     while(true){
       int j=z.pop();if(j<0)break;
       order[sz]=j;ceil[sz++]=c;t.erase(j);z.erase(j);z=z-link[j];
     }
   }
   while(sz>0){
      sz--;if(n+ceil[sz]<goal)return false;
      int j=order[sz];p.erase(j);pick[n]=j;
      if(solve(n+1,p&link[j]))return true;
   }
   return false;
 }
 bool test(){
   for(int i=0;i<3;i++){
      int j=rev[64*i];
      if(cand.has(j)){
         pick[0]=j;
         if(solve(1,cand&link[j]))return true;
      }
      for(int k=0;k<384;k++)if(index[k]/64%3==i)cand.erase(k);
   }
   return false;
 }
};

// Independently recheck the known match in the graph basis. Amplitudes are
// Gaussian integers and the factors 1/sqrt(2) can be discarded.
using C = complex<int>;
bool control(DFS&d){
   if(!d.test())return false;
   Graph g(d.g.r); int u=d.g.u,p=u&-u;
   C psi[24][128]={};
   for(int k=0;k<24;k++){
     int j=d.index[d.pick[k]],s=j&63,h=j>>6;
     s=(s&(p-1))|((s&-p)<<1);
     if(h%3==1)psi[k][s^(h>=3?u:0)]=1;
     else{psi[k][s]=1;psi[k][s^u]=(h>=3?-1:1)*(h%3==0?C(1,0):C(0,1));}
   }
   for(int i=0;i<7;i++)for(int a:{0,b(i)})for(int z:{0,b(i)}){
      int delta=g.syndrome(a)^z;
      for(int row=0;row<24;row++)for(int col=0;col<24;col++){
         C h=0;
         for(int t=0;t<128;t++)h+=(__builtin_parity(a&t)? -1:1)*conj(psi[row][t^delta])*psi[col][t];
         if((h!=C(0,0))!=(row==col&&!a&&!z))return false;
      }
   }
   return true;
}

int main(int argc,char**argv){
 setup();
 bool full=(argc==2&&string(argv[1])=="full");
 auto rep=graphs(); Families fam;
 int counted=0,uniq=0;W visits=0;
 if(rep.size()!=59)return 2;
 DFS check(2323,120,24);
 if(!control(check))return 3;
 cout<<"Positive control passes for K=24, all 21 errors."<<endl;
 for(int r:rep){
   Graph g(r);auto w=colwt(g);
   for(int u=1;u<128;u++){
    bool low=false;
    for(int v=1;v<128;v++)if(!__builtin_parity(u&v)&&pc(w[v])<3)low=true;
    if(!full&&low)continue;
    counted++;
    Flat f(r,u);
    if(!fam.introduce(f))continue;
    uniq++;
    DFS d(r,u);
    if(d.test()){cerr<<"K=25 match at "<<r<<" "<<u<<endl;return 4;}
    visits+=d.visits;
   }
 }
 cout<<"LC/permutation representatives "<<rep.size()
     <<", hyperplanes tested "<<counted<<", after isomorphism "<<uniq
     <<", search nodes "<<visits<<endl;
 if(counted!=(full?7493:1124)||uniq!=(full?448:50))return 5;
 cout<<"No 25-clique in any tested graph."<<endl;
}

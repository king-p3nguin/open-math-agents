// Check the normalized base 16 tree. Input and output labelled by edge depth.
// x * k ≡ k mod 15 and k ≡ 1 mod 5 permit k = 6 mod 15 when x != 1 mod 15.
#include <cassert>
#include <cstdint>
#include <algorithm>
#include <vector>
#include <gmpxx.h>
#include <iostream>
#include <fstream>
#include <chrono>
#include <immintrin.h>
using namespace std;
unsigned ds(const mpz_class& x){
 const auto n=mpz_size(x.get_mpz_t());
 const auto v=mpz_limbs_read(x.get_mpz_t());
 size_t i=0;
 const auto lo=_mm256_set1_epi8(15), z=_mm256_setzero_si256();
 auto tot=z;
 for(;i+4<=n;i+=4){
   auto a=_mm256_loadu_si256((const __m256i *)(v+i));
   auto s=_mm256_add_epi8(_mm256_and_si256(lo,a),_mm256_and_si256(lo,_mm256_srli_epi16(a,4)));
   tot=_mm256_add_epi64(tot,_mm256_sad_epu8(s,z));
 }
 uint64_t buf[4];
 _mm256_storeu_si256((__m256i*)buf,tot);
 unsigned r=buf[0]+buf[1]+buf[2]+buf[3];
 for(;i<n;i++){
    uint64_t q=0x0f0f0f0f0f0f0f0fULL;
    r+=(((v[i]&q)+((v[i]>>4)&q))*0x0101010101010101ULL)>>56;
 }
 return r;
}
int main(int argc,char**argv){
 auto start=chrono::steady_clock::now();
 int end=argc>1?atoi(argv[1]):927;
 vector<mpz_class> a={1},b;
 uint64_t states=0,tests=0,work=0,best=1,bdepth=0,pre=0;
 ofstream log("width.tsv"),edges("edges.tsv");
 for(int i=1;i<=end&&!a.empty();i++){
   b.clear();size_t mlen=0;
   for(size_t j=0;j<a.size();j++){
     auto& x=a[j];assert(x>0&& x%5==1 && x%16!=0);
     unsigned l=(mpz_sizeinbase(x.get_mpz_t(),2)+3)/4;
     unsigned u=l+(31-__builtin_clz(l))/4+3;
     unsigned stride=(x%15==1)?5:15;
     mlen=max(mlen,(size_t)l);
     states++;if(stride==5)pre++;
     mpz_class v;
     for(unsigned k=6;k<=15*u;k+=stride){
        tests++; work+=l;
        mpz_mul_ui(v.get_mpz_t(),x.get_mpz_t(),k);
        if(ds(v)!=k)continue;
        unsigned zeros=mpz_scan1(v.get_mpz_t(),0)/4;
        b.push_back(v>>(4*zeros));
        edges<<i<<'\t'<<j<<'\t'<<k<<'\t'<<zeros<<'\n';
     }
   }
   auto width=b.size();
   sort(b.begin(),b.end());
   b.erase(unique(b.begin(),b.end()),b.end());assert(width==b.size());
   if(width>best){best=width;bdepth=i;}
   log<<i<<'\t'<<a.size()<<'\t'<<width<<'\t'<<mlen<<'\t'<<states<<'\t'<<tests<<'\t'<<work<<'\n';
   if(i<=10||i%25==0||i>=920||b.empty()) {
     cout<<"step="<<i<<" next="<<width<<" len="<<mlen<<" states="<<states<<" tests="<<tests<<" digits="<<work<<" max="<<best<<"@"<<bdepth<<" t="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
     log.flush();edges.flush();
   }
   if(i==926){ofstream f("endpoints.txt");for(const auto& y:b)f<<y.get_str(16)<<'\n';}
   a.swap(b);
 }
 cout<<"states at 1 mod 15 "<<pre<<endl;
}

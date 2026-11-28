#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <array>
using U=uint64_t;
int main(){
for(int i=0;i<=6;++i){
 const int k=2*i,w=2*k+2;
 const U mask=(U(1)<<w)-1, lo=(U(1)<<k)-1;
 const U m0=U(1)<<(k+1);
 U c0=0;
 for(int j=1;j<w;j+=2)c0|=U(1)<<j;
 const U q=U(1)<<(2*i+2), A=(q-1)/3, B=(2*q-5)/3;
 U m=m0,c=c0,firstL=0,firstR=0,divL=0,divR=0;
 std::array<U,3> middle{};
 auto step=[&](int phase){
   middle[phase]|=U(1)<<(((m>>k)&1)*2+((c>>k)&1));
   U bg=(phase==1),next=(m^(~c|(((c<<1)|bg)&~((c>>1)|(bg<<(w-1))))))&mask;
   m=c;c=next;
 };
 for(U n=1;n<=A*B;++n){
   step(0);step(1);step(2);
   bool L=((m^m0)&lo)==0&&((c^c0)&lo)==0;
   bool R=(m>>(k+1))==(m0>>(k+1))&&(c>>(k+1))==(c0>>(k+1));
   if(L && !firstL)firstL=n;
   if(R && !firstR)firstR=n;
   if(L!=(n%A==0))++divL;
   if(R!=(n%B==0))++divR;
 }
 std::cout<<i<<" first "<<firstL<<' '<<firstR<<" expected "<<A<<' '<<B<<" mismatches "<<divL<<' '<<divR<<" middle phase masks "<<middle[0]<<' '<<middle[1]<<' '<<middle[2]<<'\n';
}}

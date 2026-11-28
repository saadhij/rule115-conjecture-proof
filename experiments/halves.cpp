#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
using U=uint64_t;
U return_time(int width,U m0,U c0,U bound) {
 if (!width) return 1;
 const U mask=(U(1)<<width)-1;
 U m=m0,c=c0;
 for (U t=1;t<=bound;++t) {
   for (U bg : {0,1,0}) {
     const U next=(m^(~c|(((c<<1)|bg)&~((c>>1)|(bg<<(width-1))))))&mask;
     m=c;c=next;
   }
   if(m==m0&&c==c0) return t;
 }
 return 0;
}
int main(){
 for(int i=0;i<=13;++i){
   const U A=((U(1)<<(2*i+2))-1)/3, B=2*A-1;
   U c_left=0,c_right=0;
   for(int j=1;j<2*i;j+=2) c_left|=(U(1)<<j);
   for(int j=0;j<2*i+1;j+=2) c_right|=(U(1)<<j);
   auto start=std::chrono::steady_clock::now();
   U left=return_time(2*i,0,c_left,2*A);
   U right=return_time(2*i+1,1,c_right,2*B);
   std::cout<<i<<" left "<<left<<" right "<<right<<" expected "<<A<<' '<<B
    <<" elapsed "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<'\n';
   if(left!=A||right!=B) return 3;
 }
}

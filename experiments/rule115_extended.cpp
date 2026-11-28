#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>

using U = uint64_t;
int main(int argc,char** argv) {
  int max_i = argc==2 ? std::atoi(argv[1]) : 6;
  if (max_i < 0 || max_i > 8) return 2;
  for (int i=0;i<=max_i;++i) {
    const int k=2*i;
    const int width=2*k+2;
    const U mask=(U(1)<<width)-1;
    const U m0=U(1)<<(k+1);
    U c0=0;
    for (int bit=1;bit<width;bit+=2) c0|=U(1)<<bit;
    const U P=(2*(U(1)<<(4*i+4))-7*(U(1)<<(2*i+2))+5)/3;
    const U limit=P/3;
    U memory=m0, current=c0;
    auto step=[&](U outside){
      const U left=(current<<1)|outside;
      const U right=(current>>1)|(outside<<(width-1));
      const U next=(memory^(~current|(left&~right)))&mask;
      memory=current; current=next;
    };
    U cycles=0;
    const auto start=std::chrono::steady_clock::now();
    do {
      step(0);step(1);step(0);++cycles;
    } while (cycles<limit && (memory!=m0 || current!=c0));
    std::cout<<i<<' '<<P<<' '<<3*cycles<<' '<<(memory==m0&&current==c0)
         <<" elapsed "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<std::endl;
  }
}

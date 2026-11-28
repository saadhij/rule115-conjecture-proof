from itertools import product
from math import gcd

def words(w):
    if w==0:
        yield ()
        return
    yield (3,)*w
    def suffix(length,last):
        if length==1:
            for a in (0,1,2):
                if a!=last: yield (a,)
        else:
            for a in (0,1,2):
                if a!=last:
                    for pre in suffix(length-1,a): yield pre+(a,)
    for s in range(w):
        for end in (1,2):
            if w-s==1:
                if s: yield (3,)*s+(end,)
                continue
            for pre in suffix(w-s-1,end):
                if s or pre[0]==0: yield (3,)*s+pre+(end,)

def tree_step(v, a, universe):
    s=next((j for j in range(len(v)) if v[j]!=3),len(v))
    if s<len(v) and v[s]==a:
        return v[:s]+(3,)+v[s+1:]
    if s:
        child=v[:s-1]+(a,)+v[s:]
        if child in universe: return child
    return v

def rotate(v, t):
    return tuple(3 if a==3 else (a+t)%3 for a in v)

def physical(v):
    return tuple(2*(b&1)+((b>>1)^((115>>(4*(a&1)+2*(b&1)+(c&1)))&1))
                 for a,b,c in zip(v,v[1:],v[2:]))

word_count=0
for w in range(13):
    universe=set(words(w))
    expect=(2**(w+2)+2*(-1)**w-3)//3
    assert len(universe)==expect
    for v in universe:
        for phase,a in enumerate((1,0,2)):
            out=rotate(physical(rotate((0,0)+v+(0,0),phase)),-(phase+1))
            assert out==(0,)+tree_step(v,a,universe)+(0,), (w,v,a,out)
    v=root=(3,)*w
    for z in range(1,expect+1):
        for a in (1,0,2): v=tree_step(v,a,universe)
        if v==root: break
    assert z==expect,(w,z,expect)
    word_count+=len(universe)
print("All colored edge moves match the scalar physical rule, including exterior cells,")
print("and each state graph is one cycle for widths 0..12:",word_count,"word states")

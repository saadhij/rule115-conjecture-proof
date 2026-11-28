from collections import Counter
from itertools import product

# States at phase 0, memory then current, with integer cell j increasing to the right.
def initial(i):
    k=2*i
    return k,1<<(k+1),sum(1<<j for j in range(1,2*k+2,2))
def advance(mem,cur,w):
    mask=(1<<w)-1
    for bg in (0,1,0):
        delta=~cur | (((cur<<1)|bg)&~((cur>>1)|(bg<<(w-1))))
        mem,cur=cur,(mem^delta)&mask
    return mem,cur
def scalar(m,c):
    for b in (0,1,0):
        d=[]
        for j in range(len(c)):
            left=c[j-1] if j else b
            right=c[j+1] if j+1<len(c) else b
            d.append(m[j]^((115>>(4*left+2*c[j]+right))&1))
        m,c=c,d
    return m,c
def pack(row):
    return sum(x<<j for j,x in enumerate(row))
def unpack(x,w):
    return [(x>>j)&1 for j in range(w)]

# Check all 262,144 three-phase row pairs at width 9 against a scalar truth-table oracle.
w=9
for m,c in product(range(1<<w),repeat=2):
    u,v=scalar(unpack(m,w),unpack(c,w))
    assert advance(m,c,w)==(pack(u),pack(v))
print("Three-step truth-table cross-check passed: full 9-cell state space")

for i in range(1,5):
    k,m0,c0=initial(i); w=2*k+2
    m,c=m0,c0
    n=0
    first=Counter()
    forms=[set() for _ in range(w)]
    while True:
        for j in range(w):
            forms[j].add(((m>>j)&1)*2+((c>>j)&1))
        first[(m>>(w-3),c>>(w-3))]+=1
        m,c=advance(m,c,w)
        n+=1
        if (m,c)==(m0,c0): break
    print(i,n,'site pair values',' '.join(''.join(map(str,sorted(a))) for a in forms),'right 3 patterns',len(first))
    print(' right 3 temporal frequencies:',sorted(first.items()))

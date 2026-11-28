from collections import Counter,defaultdict
def advance(m,c,w):
    for bg in (0,1,0):
        m,c=c,(m^(~c|(((c<<1)|bg)&~((c>>1)|(bg<<(w-1)))))) & ((1<<w)-1)
    return m,c
def orbit(w,m,c):
    start=(m,c)
    while True:
        yield m,c
        m,c=advance(m,c,w)
        if (m,c)==start:return
def enc(m,c,w):
    return ''.join(str(2*((m>>j)&1)+((c>>j)&1)) for j in range(w))
def language(w,m,c):
    return [enc(m,c,w) for m,c in orbit(w,m,c)]
for i in range(1,6):
    left=language(2*i,0,sum(1<<b for b in range(1,2*i,2)))
    right=language(2*i+1,1,sum(1<<b for b in range(0,2*i+1,2)))
    for label,data in [('left',left),('right',right)]:
        w=len(data[0])
        reducers=[]
        for j in range(1,w-1):
            groups=defaultdict(set)
            for x in data: groups[x[:j]].add(x[j:])
            reducers.append((len(groups),len(set(map(frozenset,groups.values())))))
        print(i,label,'trie width/detail',reducers,'boundary symbols',Counter(x[:2] for x in data),Counter(x[-2:] for x in data))
        if i<=2: print('order',data)

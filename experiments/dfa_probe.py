exec(open("half_languages.py").read().split("for i in range")[0])
for w in range(1,10):
    c=sum(1<<b for b in range(int(w%2==0),w,2))
    data=language(w,w%2,c)
    allowed=[set(x[d:d+2] for x in data) for d in range(w-1)]
    print(w,len(data),' | '.join(' '.join(sorted(s)) for s in allowed))
    if w>=6:
        for depth in range(1, min(w-1,6)):
            partial=defaultdict(set)
            for x in data: partial[x[:depth]].add(x[depth:])
            groups=defaultdict(list)
            for p,s in partial.items():groups[frozenset(s)].append(p)
            print(depth,'; '.join(f'{",".join(sorted(ps)[:9])}/{len(ps)} -> {len(s)}({sorted(s)[:2]})' for s,ps in sorted(groups.items(),key=lambda r: sorted(r[1])[0])))

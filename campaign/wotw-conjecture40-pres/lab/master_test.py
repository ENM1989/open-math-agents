import itertools, sys
def hyp_ok(B, T, A):
    for r in range(len(B)+1):
        for S in itertools.combinations(B,r):
            Ss=set(S); cnt=sum(1 for t in T if len(A[t]-Ss)<=1)
            if cnt > r: return False
    return True
def has_system(B, A, v):
    # rainbow pairs, one per set, linear forest, deg(v)<=1
    cand=[]
    for t in range(len(A)):
        cs=[p for p in itertools.combinations(sorted(B),2) if p[0] in A[t] and p[1] in A[t]]
        if not cs: return False
        cand.append(cs)
    n=len(A); found=[False]
    def bt(i, used, edges):
        if found[0]: return
        if i==n:
            deg={}
            for (x,y) in edges: deg[x]=deg.get(x,0)+1; deg[y]=deg.get(y,0)+1
            if any(d>2 for d in deg.values()): return
            if deg.get(v,0)>=2: return
            par={b:b for b in B}
            def find(x):
                while par[x]!=x: par[x]=par[par[x]]; x=par[x]
                return x
            for (x,y) in edges:
                rx,ry=find(x),find(y)
                if rx==ry: return
                par[rx]=ry
            found[0]=True; return
        for p in cand[i]:
            if p in used: continue
            used.add(p); edges.append(p)
            bt(i+1, used, edges)
            edges.pop(); used.remove(p)
    bt(0,set(),[]); return found[0]

fails=0; checked=0
nb=int(sys.argv[1])
B=list(range(nb))
subs=[frozenset(c) for r in range(2, nb+1) for c in itertools.combinations(B,r)]
for m in range(1, nb):
    for combo in itertools.combinations_with_replacement(range(len(subs)), m):
        A=[subs[i] for i in combo]
        if not hyp_ok(B,list(range(m)),A): continue
        for v in B:
            checked+=1
            if not has_system(B,A,v):
                fails+=1
                print("H2-FAIL:", nb, m, [sorted(a) for a in A], "v=",v)
                if fails>=3: raise SystemExit
print("b=",nb,"checked:",checked,"fails:",fails)

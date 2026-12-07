import itertools
def hyp_ok(B, T, A):
    for r in range(len(B)+1):
        for S in itertools.combinations(B,r):
            Ss=set(S); cnt=sum(1 for t in T if len(A[t]-Ss)<=1)
            if cnt > r: return False
    return True
def has_slack(B, A, v):
    nt=len(A); Bv=[b for b in B if b!=v]
    for t in range(nt):
        if v not in A[t]: continue
        good=True
        for rr in range(len(Bv)+1):
            for S in itertools.combinations(Bv,rr):
                Sf=set(S)|{v}
                c=sum(1 for t2 in range(nt) if t2!=t and len(A[t2]-Sf)<=1)
                if c > rr: good=False; break
            if not good: break
        if good: return True
    return False
def twoset_reduction_ok(B, A, v):
    nt=len(A); T=range(nt)
    twos=[(t,tuple(sorted(A[t]))) for t in T if len(A[t])==2 and v not in A[t]]
    for (t0,(x,y)) in twos:
        for (xr,yr) in ((x,y),(y,x)):
            B2=[b for b in B if b!=xr]
            A2=[A[t]-{xr} for t in T if t!=t0]
            if any(len(a)<2 for a in A2): continue
            if not hyp_ok(B2,[i for i in range(nt-1)],A2): continue
            # need residual system with {v,yr} non-interior
            if not (v in B2): continue
            systems=[]
            cand=[]
            for t in range(len(A2)):
                cs=[p for p in itertools.combinations(sorted(B2),2) if p[0] in A2[t] and p[1] in A2[t]]
                if not cs: cand=None; break
                cand.append(cs)
            if cand is None: continue
            n=len(A2)
            found=[False]
            def bt(i, used, edges):
                if found[0]: return
                if i==n:
                    deg={}
                    for (a,b) in edges: deg[a]=deg.get(a,0)+1; deg[b]=deg.get(b,0)+1
                    if any(d>2 for d in deg.values()): return
                    if any(deg.get(s,0)>=2 for s in (v,yr)): return
                    par={b:b for b in B2}
                    def find(x):
                        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
                        return x
                    for (a,b) in edges:
                        ra,rb=find(a),find(b)
                        if ra==rb: return
                        par[ra]=rb
                    found[0]=True; return
                for p in cand[i]:
                    if p in used: continue
                    used.add(p); edges.append(p)
                    bt(i+1, used, edges)
                    edges.pop(); used.remove(p)
            bt(0,set(),[])
            if found[0]: return True
    return False
B=list(range(5))
subs=[frozenset(c) for r in (2,3,4) for c in itertools.combinations(B,r)]
neither=0; checked=0; examples=[]
for combo in itertools.combinations_with_replacement(range(len(subs)),4):
    A=[subs[i] for i in combo]
    if not hyp_ok(B,[0,1,2,3],A): continue
    for v in B:
        if not any(v in a for a in A): continue
        checked+=1
        if has_slack(B,A,v) or twoset_reduction_ok(B,A,v): continue
        neither+=1
        examples.append((sorted(map(sorted,A)),v))
        if neither>=3:
            print("checked:",checked,"NEITHER:",neither); print(examples); raise SystemExit
print("checked:",checked,"NEITHER cases:",neither)

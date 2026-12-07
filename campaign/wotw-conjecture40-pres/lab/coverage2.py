import itertools, sys, random
def hyp_ok(B, A):
    for r in range(len(B)+1):
        for S in itertools.combinations(B,r):
            Ss=set(S); cnt=sum(1 for t in range(len(A)) if len(A[t]-Ss)<=1)
            if cnt > r: return False
    return True
def pair_sets(A): return set(frozenset(p) for p in A if len(p)==2)

def explore(B,A,mode,u1,u2,depth,path,seen,MAXD=40):
    # returns True if chain reaches a base
    if len(B)==2:
        if mode=='M':
            return len(A)==1 and A[0]==frozenset(B)   # forced pendant pair
        return None
    if len(B)==3:
        # tight: 2 colors on 3 vertices -> spanning path; pins: mode M: v=u1 end; RP2: both ends
        if len(A)!=2: return None
        opts=[set(itertools.combinations(sorted(a),2)) for a in A]
        good=False
        for e1 in opts[0]:
            for e2 in opts[1]:
                E={e1,e2}
                if len(E)<2: continue
                deg={}
                for (x,y) in E: deg[x]=deg.get(x,0)+1; deg[y]=deg.get(y,0)+1
                if any(d>2 for d in deg.values()): continue
                ends={v for v,d in deg.items() if d==1}
                if mode=='M':
                    # u1 non-interior: deg(u1)<=1; rest spanned: all 3 vertices covered
                    if deg.get(u1,0)<=1 and set(B)<=set(deg): good=True; break
                else:
                    if ends=={u1,u2} and set(B)<=set(deg): good=True; break
            if good: break
        return good
    k=(tuple(B),tuple(sorted(A)),mode,u1,u2)
    if k in seen: return False
    seen.add(k)
    if mode=='M':
        for t0 in range(len(A)):
            for x in A[t0]:
                for p in A[t0]:
                    if p==x: continue
                    if p==u1:
                        Bn=tuple(b for b in B if b!=p); An=tuple(sorted(a-{p} for i,a in enumerate(A) if i!=t0))
                        if any(len(a)<2 for a in An) or not hyp_ok(list(Bn),list(An)): continue
                        r=explore(Bn,An,'M',x,None,depth+1,path+[(tuple(sorted((p,x))),)],seen)
                        if r is True: return True
                    else:
                        if x==u1: continue
                        Bn=tuple(b for b in B if b!=p); An=tuple(sorted(a-{p} for i,a in enumerate(A) if i!=t0))
                        if any(len(a)<2 for a in An) or frozenset((x,u1)) in An or not hyp_ok(list(Bn),list(An)): continue
                        r=explore(Bn,An,'RP2',x,u1,depth+1,path+[(tuple(sorted((p,x))),)],seen)
                        if r is True: return True
    else:
        if frozenset((u1,u2)) in A: return False
        for u,other in ((u1,u2),(u2,u1)):
            for t0 in range(len(A)):
                if u not in A[t0]: continue
                for x in A[t0]:
                    if x==u or x==other: continue
                    if frozenset((x,other)) in A: continue
                    if any(a==frozenset((u,x,other)) for i,a in enumerate(A) if i!=t0): continue
                    Bn=tuple(b for b in B if b!=u); An=tuple(sorted(a-{u} for i,a in enumerate(A) if i!=t0))
                    if any(len(a)<2 for a in An) or frozenset((x,other)) in An or not hyp_ok(list(Bn),list(An)): continue
                    r=explore(Bn,An,'RP2',x,other,depth+1,path+[(tuple(sorted((u,x))),)],seen)
                    if r is True: return True
    return False

def master_exists(Bt, A_ls, v):
    B=list(Bt)
    cand=[]
    for t in range(len(A_ls)):
        cs=[p for p in itertools.combinations(sorted(B),2) if p[0] in A_ls[t] and p[1] in A_ls[t]]
        if not cs: return False
        cand.append(cs)
    n=len(A_ls); found=[False]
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

if __name__=='__main__':
    witnesses=[(5,[[0,1,2],[0,1,2],[0,3,4],[1,2,3,4]],3),
               (5,[[0,1,2],[0,1,2],[0,3,4],[1,2,3,4]],4),
               (5,[[0,1,2],[0,1,2],[0,2,3,4],[1,3,4]],3)]
    random.seed(7); extra=[]
    for _ in range(int(sys.argv[1]) if len(sys.argv)>1 else 150):
        nb=random.choice([5,6]); B=list(range(nb)); v=random.randrange(nb)
        m=nb-1
        subsAll=[frozenset(c) for r in range(2, nb) for c in itertools.combinations(B,r)]+[frozenset(B)]
        while True:
            A=[random.choice(subsAll) for _ in range(m)]
            if not hyp_ok(B,A): continue
            if any(len(a-{v})<=1 for a in A): continue
            slack=False
            for t0 in range(m):
                if v not in A[t0]: continue
                Bn=[b for b in B if b!=v]; An=[a-{v} for i,a in enumerate(A) if i!=t0]
                if any(len(a)<2 for a in An): continue
                if hyp_ok(Bn,An): slack=True; break
            if slack: continue
            extra.append((nb,[sorted(a) for a in A],v)); break
    inst=[(nb,[frozenset(x) for x in A],v) for nb,A,v in witnesses+extra]
    gaps=0
    for nb,A,v in inst:
        B=tuple(range(nb))
        ex=master_exists(B,A,v)
        if not ex: print("EXISTS=False unexpected!", nb, [sorted(a) for a in A], v); continue
        r=explore(B,tuple(A),'M',v,None,0,[],set())
        if r is not True:
            gaps+=1
            print("GAP b=%d v=%d A=%s" % (nb,v,[sorted(a) for a in A]))
            if gaps>=4: break
    print("coverage: instances=%d gaps=%d" % (len(inst), gaps))

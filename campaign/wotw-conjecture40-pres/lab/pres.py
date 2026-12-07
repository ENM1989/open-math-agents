import itertools, sys, random
def hyp_ok(B, A):
    for r in range(len(B)+1):
        for S in itertools.combinations(B,r):
            Ss=set(S); cnt=sum(1 for t in range(len(A)) if len(A[t]-Ss)<=1)
            if cnt > r: return False
    return True
B=list(range(int(sys.argv[1]))) if len(sys.argv)>2 else None
def pres_ok(B, A):
    m=len(A)
    if m==0: return None
    for t0 in range(m):
        for p in A[t0]:
            for x in A[t0]:
                if p==x: continue
                Bn=tuple(b for b in B if b!=p); An=[a-{p} for i,a in enumerate(A) if i!=t0]
                if any(len(a)<2 for a in An): continue
                if hyp_ok(list(Bn),An): return True
    return False
# exhaustive b=3..5 tight families
for nb in (3,4,5):
    B=list(range(nb)); m=nb-1
    subsAll=[frozenset(c) for r in range(2, nb) for c in itertools.combinations(B,r)]+[frozenset(B)]
    fails=0; tot=0
    for combo in itertools.combinations_with_replacement(range(len(subsAll)), m):
        A=[subsAll[i] for i in combo]
        if not hyp_ok(B,A): continue
        tot+=1
        if pres_ok(B,A) is not True:
            fails+=1
            print("PRES-FAIL b=%d A=%s" % (nb,[sorted(a) for a in A]))
            if fails>=3: break
    print("PRES b=%d: %d valid families, %d fails" % (nb,tot,fails))
    if fails: break

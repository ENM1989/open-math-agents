import itertools, sys, random
def hyp_ok(B, A):
    for r in range(len(B)+1):
        for S in itertools.combinations(B,r):
            Ss=set(S); cnt=sum(1 for t in range(len(A)) if len(A[t]-Ss)<=1)
            if cnt > r: return False
    return True
def presu_ok(B, A, V0):
    m=len(A)
    if m==0:
        return None
    for t0 in range(m):
        for p in A[t0]:
            for x in A[t0]:
                if p==x: continue
                V0n=(set(V0)-{p})|{x}
                if len(V0n)>2: continue
                Bn=tuple(b for b in B if b!=p); An=[a-{p} for i,a in enumerate(A) if i!=t0]
                if any(len(a)<2 for a in An): continue
                if hyp_ok(list(Bn),An): return True
    return False
fails=0
for nb in (3,4,5):
    B=list(range(nb)); m=nb-1
    subsAll=[frozenset(c) for r in range(2, nb) for c in itertools.combinations(B,r)]+[frozenset(B)]
    tot=0; nfam=0
    for combo in itertools.combinations_with_replacement(range(len(subsAll)), m):
        A=[subsAll[i] for i in combo]
        if not hyp_ok(B,A): continue
        nfam+=1
        for r in range(0,3):
            for V0 in itertools.combinations(B,r):
                tot+=1
                if presu_ok(B,A,V0) is not True:
                    fails+=1
                    print("PRESU-FAIL b=%d A=%s V0=%s" % (nb,[sorted(a) for a in A],V0))
                    if fails>=3: sys.exit()
    print("PRESU b=%d: %d families, %d (family,V0) checks, %d fails" % (nb,nfam,tot,fails))

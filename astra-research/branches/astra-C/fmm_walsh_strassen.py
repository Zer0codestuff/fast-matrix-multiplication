from itertools import combinations
# Entries 00,01,10,11; transposing output simply permutes the tested slots.
S=(
 ((1,0,0,1),(1,0,0,1),(1,0,0,1)),
 ((0,0,1,1),(1,0,0,0),(0,0,1,-1)),
 ((1,0,0,0),(0,1,0,-1),(0,1,0,1)),
 ((0,0,0,1),(-1,0,1,0),(1,0,1,0)),
 ((1,1,0,0),(0,0,0,1),(-1,1,0,0)),
 ((-1,0,1,0),(1,1,0,0),(0,0,0,1)),
 ((0,1,0,-1),(0,0,1,1),(1,0,0,0)),
)
def line(a):
    s=next(x for x in a if x)
    return tuple(x//s for x in a)
def lines(arr):
    a,b,c,d=arr
    return (line((a,c) if a or c else (b,d)),line((a,b) if a or b else (c,d)))
L={i:sum((lines(x) for x in S[i]),()) for i in range(1,7)}
def pairings(items,n):
    if not n:
        yield ();return
    for ai,bi in combinations(range(len(items)),2):
        a,b=items[ai],items[bi]
        for tail in pairings(tuple(i for i in items if i not in (a,b)),n-1):
            pairs=((a,b),)+tail
            if pairs==tuple(sorted(pairs)): yield pairs
def cert(pairs):
    out=[]
    for j in range(6):
        diff={frozenset((L[a][j],L[b][j])) for a,b in pairs if a and b and L[a][j]!=L[b][j]}
        if len(diff)>1: out.append(j)
    return out
if __name__=="__main__":
    print(L)
    GOOD=[]
    for P in pairings(tuple(range(7)),3):
        if not cert(P): GOOD.append(P)
    print("survivors",len(GOOD))
    print(*GOOD,sep="\n")

def axis_pairs(P):
    S0=[(a,b,(c[0],c[2],c[1],c[3])) for a,b,c in S]
    L={i:[lines(x) for x in S0[i]] for i in range(1,7)}
    E=[[] for _ in range(3)]
    def coeff(u,v,T):
        a,b=u;c,d=v
        # det(J u,v)
        w=(a*d+b*c,b*d,-a*c)
        return (w[0],w[2],w[1]) if T else w
    for a,b in P:
        if not (a and b): continue
        for f in range(3):
            for lr in range(2):
                u,v=L[a][f][lr],L[b][f][lr]
                if u==v:continue
                dst=(f+lr)%3
                E[dst].append(coeff(u,v,lr))
    return E

if __name__=="__main__":
    import sympy as sp
    strong=[]
    for P in GOOD:
        V=[sp.Matrix(E or [[0]*3]).nullspace() for E in axis_pairs(P)]
        if any(not B or all((w[0]*w[0]+w[1]*w[2])==0 for w in B+[x+y for x,y in combinations(B,2)]) for B in V): continue
        strong.append(P)
        print("strong",P,[[list(w) for w in B] for B in V])
    print("coupled survivors",len(strong))

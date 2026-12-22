from itertools import product,combinations
from pathlib import Path
import math,json

def structure(n,E):
    deg=[sum(i in a for a in E)for i in range(n)]
    A=[i for i in range(n)if deg[i]]
    if not A:return True
    b=len(A)
    return len(E)==b*(b-1)//2 or (len(E)==b-1 and max(deg)==b-1)
def matchings(n,E):
    for a,b,c,d in combinations(range(n),4):
        M=[int((u,v)in E and (x,y)in E)for (u,v),(x,y) in
           (((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c)))]
        if len(set(M))>1:return False
    return True
graph_count=0;ok=0
for n in range(1,7):
    G=list(combinations(range(n),2))
    for k in range(1<<len(G)):
        E={b for i,b in enumerate(G) if (k>>i)&1}
        assert matchings(n,E)==structure(n,E)
        graph_count+=1;ok+=int(structure(n,E))

def rank2_commute_check(S,p):
    a,b=S[0];c,d=S[1]
    det=(a*d-b*c)%p
    inv=pow(det,-1,p)
    N=[[d*inv%p,-b*inv%p],[-c*inv%p,a*inv%p]]
    # Normalized generator matrices satisfy U_i U_j = N_ij E_{0,z}.
    def mul(A,B):return [[sum(x*y for x,y in zip(row,col))%p for col in zip(*B)]for row in A]
    U=[]
    for i in range(2):
        A=[[0]*4 for _ in range(4)];A[0][1:3]=N[i];A[1+i][3]=1;U.append(A)
    assert (mul(*U)==mul(*U[::-1])) == (b==c)
weighted=0
for p in (2,3,5,7):
    for a,b,c,d in product(range(p),repeat=4):
        if (a*d-b*c)%p:
            rank2_commute_check([[a,b],[c,d]],p);weighted+=1

def target(I,E,weights):
    n=len(I);q=len(weights);J=[i for i in range(n)if I[i]!=0]
    if len(J)==1 and I[J[0]]==q+1:return 1
    if len(J)==2 and tuple(J)in E and I[J[0]]==I[J[1]]<=q:return weights[I[J[0]]-1]
    return 0
# Explicit polynomial formulas for diagonal clique and arbitrary stars with spectators.
coeffs=0;cases=0
for n,A,q in ((3,{0,1,2},1),(4,{0,1,2},2),(4,{0,1,2,3},3),(6,{0,2,3,5},2),(5,{0,2},2),(4,{0},1)):
    w=list(range(1, q+1));D=q+2
    for p in (2,3,5,7,11):
        if any(a%p==0 for a in w):continue
        for star in (False,True):
            if star and len(A)<2:continue
            E={(i,j)for i,j in combinations(sorted(A),2) if not star or i==min(A)}
            if not star and not E:continue
            for I in product(range(D),repeat=n):
                C={}
                def add(t,a):C[t]=(C.get(t,0)+a)%p
                if star:
                    h=min(A);rest=[I[j] for j in range(n)if j!=h]
                    if not any(rest):
                        if I[h]==q+1:add(1,1)
                        if I[h]==0:add(0,-1)
                        if 1<=I[h]<=q:add(0,-w[I[h]-1])
                    if I[h]==0 and all(j in (0,q+1) for j in rest):add(sum(bool(j)for j in rest),1)
                    if 1<=I[h]<=q and all(I[j] in ((0,I[h]) if j in A else (0,))for j in range(n)if j!=h):
                        add(sum(bool(j)for j in rest),w[I[h]-1])
                    low=1
                else:
                    for i in range(1,q+1):
                        if all(v in ((0,i) if j in A else (0,))for j,v in enumerate(I)):
                            add(1+sum(bool(v)for v in I),w[i-1])
                    if all(v in (range(q+1) if j in A else (0,))for j,v in enumerate(I)):
                        add(2*sum(bool(v)for v in I),-math.prod(w[v-1]for v in I if v))
                    if all(v in (0,q+1)for v in I):
                        d=3*sum(bool(v)for v in I);add(d,1);add(d+1,-sum(w))
                    low=3
                assert not any(C.get(i,0)for i in range(low))
                assert C.get(low,0)==target(I,E,w)%p
                coeffs+=1
            cases+=1
r=dict(status='PASS',labeled_graphs=graph_count,matching_accepted=ok,weighted_triangle_commutators=weighted,explicit_tape_fixtures=cases,explicit_tape_coefficients=coeffs)
Path(__file__).with_name('result.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r))

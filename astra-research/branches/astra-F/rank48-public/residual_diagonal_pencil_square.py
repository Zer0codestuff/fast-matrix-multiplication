#!/usr/bin/env python3
"""Four vertex blocks at the intersections of the diagonal-pencil eigenspaces."""
from residual_diagonal_pencil_matcomp import *
def dvec(v):return {j:x for j,x in enumerate(v) if x}
def mult(A,B):
    return [[sum(a*b for a,b in zip(u,v)) for v in zip(*B)] for u in A]
def trans(A):return list(map(list,zip(*A)))
def ident(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def inside(a,b):
    _,K=elim([dvec(v) for v in a+b],keep=True)
    U=[]
    for k in K:
        q=[sum(k.get(i,0)*b for i,b in enumerate(v)) for v in zip(*a)]
        assert any(q);U.append(q)
    return U
def inv(V):
    P,_=elim([dvec(v) for v in V],keep=True)
    O=[]
    for e in ident(len(V)):
        r,x=push(dvec(e),P);assert not r
        O.append([x.get(j,0) for j in range(len(V))])
    return trans(O)
def compute(name):
    D0,T,G,Ws,L0,X,P,K=setup(name)
    E=[[i for i,t in l[2]] for l in L0]
    Ui=[]
    for m in (0,1):
        UB=[]
        for a,b in itertools.product(range(2),range(2,4)):
            W=inside([T[i][m] for i in E[a]],[T[i][m] for i in E[b]])
            assert len(W)==2;UB.extend(W)
        Ui.append(inv(UB))
    print('four vertex A/B basis transforms exact',flush=True)
    rows=[]
    for e,l in enumerate(L0):
        i0=[e*2,e*2+1] if e<2 else [e-2,e]
        j0=[2*i+j for i in i0 for j in range(2)]
        q=[]
        for i,t in l[2]:
            a=[sum(x*y for x,y in zip(u,T[i][0])) for u in Ui[0]]
            b=[t*sum(x*y for x,y in zip(u,T[i][1])) for u in Ui[1]]
            assert all(a[u]==b[u]==0 for u in range(8) if u not in j0)
            q.append(([a[u] for u in j0],[b[u] for u in j0], [F(x)/t for x in T[i][2]]))
        S=mult(trans([a for a,b,c in q]),[b for a,b,c in q]);
        rd=[[sum(a*b*c[p] for a0,b0,c in q for a,b in [(a0[u],b0[v])]) for v in range(4)] for p in (0,1,4,5) for u in range(4)]
        print('edge',e,'vertices',i0,'quotient matrix',[[str(x) for x in u] for u in S],flush=True)
        rows.append({'vertex_ids':i0,'quotient_matrix':S,'common_fixed_base':rd})
    (D/(name+'_residual_diagonal_pencil_square.json')).write_text(json.dumps({'edge_data':rows,'inverses_A_B':Ui},default=str,separators=(',',':'))+'\n')
if __name__=='__main__':compute(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201')

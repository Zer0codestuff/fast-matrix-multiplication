#!/usr/bin/env python3
"""Identify low-interference coordinates in the common-core quadratic commutator model."""
from residual_diagonal_pencil_commuting import *
def x_in_core(name,write=True):
    D0,T,G,Ws,L0,X,P,K=setup(name)
    N=[u for n,U,E in Ws for u in U[n:]]
    H=elim(dict_rows(list(zip(*N))),keep=True)[1]
    q=[];ix=[]
    for i in range(8):
        v={j:w[i] for j,w in enumerate(H) if i in w}
        if len(elim(q+[v])[0])>len(q):q.append(v);ix.append(i)
    assert len(ix)==4
    aff=[]
    free=[max(u) for u in K]
    assert len(set(free))==16
    assert all([k.get(j,0) for j in free]==[int(i==j) for j in range(16)] for i,k in enumerate(K))
    def eval_curve(v,t):
        C=json.loads((D/(name+'_residual_verified_rational_curve_'+v+'.json')).read_text())['pade']
        W=scalar_poly_factors([(list(map(F,a)),list(map(F,b))) for a,b in C],t)
        out=[]
        for x in ix:
            Z={}
            for e,l in enumerate(L0):
                I=l[2]
                # Base A/B spaces give the matrix coordinates on this eigenblock.
                A=[T[i][0] for i,a0 in I]
                B=[[a0*y for y in T[i][1]] for i,a0 in I]
                J=[sm(a,b) for a,b in itertools.product(A,B)]
                PJ,_=elim(J,keep=True)
                V={}
                for j,(i,a0) in enumerate(I):
                    a,b,c=W[i]
                    add(V,sm(a,b),c[x])
                    V0=sm(T[i][0],T[i][1])
                    add(V,V0,-T[i][2][x])
                r,k=push(V,PJ);assert not r
                for j,z in k.items():Z[16*e+j]=z
            U=[Z.get(j,0) for j in free]
            zz={}
            for v,j in zip(U,K):add(zz,j,v)
            assert zz==Z
            out.extend(U)
        return out
    W=[eval_curve(s,F(-1,11)) for s in BY_GROUP]
    n=0
    for m in range(64):
        s=[k for k,w in enumerate(W) if w[m]]
        if len(s)==1:print('coordinate',m,'curve',s[0],'value',W[s[0]][m],flush=True);n+=1
    print('pure live candidate coordinate count',n)
    if write:
        R={'physical_C_indices':ix,'free_kernel_cols':free,'params_on_known_curves':[[str(a) for a in v] for v in W],'selected_trial_cols':[[m for m in range(64) if w[m] and all(not z[m] for j,z in enumerate(W) if j!=i)] for i,w in enumerate(W)]}
        (D/(name+'_residual_diagonal_pencil_curve_params.json')).write_text(json.dumps(R,separators=(',',':'))+'\n')
    return W
if __name__=='__main__':x_in_core(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201')

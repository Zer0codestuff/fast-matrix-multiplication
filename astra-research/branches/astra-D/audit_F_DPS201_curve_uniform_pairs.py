"""Finite projective exceptional census for the rank-17 rational family over Q(u)."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
import json
from audit_F_DPS201_reparam_local_diagonal import K,u,x,ff,compact,zero,one,locate,align,mul
from audit_F_DPS201_full_rational_poles import regularize
from audit_F_DPS201_punctured_strassen import counts
from audit_F_DPS201_full_rational_family import canon6
from sympy import Matrix,Poly,QQ

def rts(p):
    if not p or not p.degree():return set()
    return {Q(a) for a in Poly(p.as_expr(),x,domain=QQ).ground_roots()}
def cert(V,name,EX):
    U={};num=[]
    for i,f in enumerate(V):
        g=list(f);fp=set().union(*(rts(a.denom) for a in f if a));EX.update(fp)
        for j,r in U.items():
            w=g[j]
            if w:g=[a-w*b if b else a for a,b in zip(g,r)]
        if not any(g):continue
        j=next(j for j,a in enumerate(g) if a);q=g[j]
        U[j]=[a/q if a else a for a in g]
        EX.update(rts(q.numer)|rts(q.denom))
        num.append((i,j,str(q.as_expr())))
    if len(V)>5:print(name,len(U),'roots',sorted(EX),flush=True)
    return dict(name=name,rank=len(U),pivots=num)

def slice_(P,k,n):
    a,b=(k+1)%3,(k+2)%3
    L=[]
    for i,j in product(range(n),repeat=2):
        s=[0,0,0];s[a]=i;s[b]=j
        z=[]
        for h in range(n):
            s[k]=h;z.append(P[tuple(s)])
        L.append(z)
    return L

def main():
    data=json.load(open('audit_F_DPS201_reparam_exact_result.json'))
    V=[[[ff(t) for t in f] for f in q] for i,q in enumerate(data['recovered_factors']) if i not in data['local_inds']]
    U={v:ff(q) for v,q in zip(product(range(8),repeat=3),data['target_local_tensor'])}
    H,E=compact(U)
    E=[list(zip(*z)) for _,z in E]
    EX=set();O=[]
    BASE=json.load(open('audit_F_DPS201_reparam_local_diagonal_result.json'))
    G=[[list(map(ff,row)) for row in e] for e in BASE['ambient_from_canonical']]
    for k in range(3):
        q,p=(k+1)%3,(k+2)%3
        X=[[a*b for a,b in product(g,h)] for g,h in product(E[q],E[p])]
        Y=[[a*b for a,b in product(t[q],t[p])] for t in V]
        O.append(cert(X+Y,f'joint_pairs_{k}',EX));assert O[-1]['rank']==27
        # These 4x4 coordinate matrices reconstruct the cut orbit for regular parameters.
        O.append(cert(G[k],f'puncture_chart_{k}',EX));assert O[-1]['rank']==4
        # Detect all possible coincidences between the outside single factors and
        # arbitrary local factorizations; not needed to exclude pair dependence.
        for j,T in enumerate(V):
            O.append(cert(E[k]+[T[k]],f'external_single_{k}_{j}',EX));assert O[-1]['rank']==5
    R=list(map(Q,json.load(open('../astra-F/rank48-public/4x4x4_48_201_residual_8cube.json'))['residual']))
    result=dict(certifying_elimination=O,finite_exception_candidates=list(map(str,sorted(EX))),specializations=[])
    for z in [*sorted(EX),None]:
        A=[regularize(T,z) for T in V];v=[a for a,_ in A]
        P=dict(parameter='infinity' if z is None else str(z),outer_product_valuations=v)
        if all(a>=0 for a in v):
            T=[q for a,q in A if a==0]
            L={s:r-c for s,r,c in zip(product(range(8),repeat=3),R,counts(T,8))}
            local=[]
            for k in range(3):
                M=Matrix(slice_(L,k,8))
                local.append([list(a.T) for a in M.rowspace()])
            P.update(active=len(T),local_dims=list(map(len,local)),external_common_local_axis=[],joint_pair_ranks=[])
            for k in range(3):
                q,p=(k+1)%3,(k+2)%3
                X=[[a*b for a,b in product(g,h)] for g,h in product(local[q],local[p])]
                Y=[[a*b for a,b in product(t[q],t[p])] for t in T]
                P['joint_pair_ranks'].append(Matrix(X+Y).rank())
                P['external_common_local_axis'].append([j for j,t in enumerate(T) if Matrix(local[k]+[t[k]]).rank()==len(local[k])])
            # Reconstruct a fresh regular puncture at chart exceptions, including infinity.
            L0={a:K(t) for a,t in L.items()}
            H0,E0=compact(L0);A,S=locate(H0);perm,scale,F0=align(S)
            Q0=[]
            for k in range(3):
                Si=[[scale[4*k+j] if perm[k][j]==i else zero for i in range(4)] for j in range(4)]
                Q0.append(mul(mul(E0[k][1],A[k]),Si))
            a0,B=canon6()[0]
            I=[[[Q(str(sum((g*K(Q(w)) for g,w in zip(r,t[k])),zero).as_expr())) for r in G0] for k,G0 in enumerate(Q0)] for t in B]
            assert counts(I,8)==list(L.values())
            P['puncture_exact']=True
            P['regular_puncture_embedding']=[[[str(t.as_expr()) for t in r] for r in F] for F in Q0]
        print(P,flush=True)
        result['specializations'].append(P)
    Path('audit_F_DPS201_curve_uniform_pairs_result.json').write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':main()

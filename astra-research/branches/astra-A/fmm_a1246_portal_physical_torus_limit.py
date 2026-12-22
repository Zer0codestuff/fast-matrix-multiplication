"""Exact existence certificates for rational physical torus specializations."""
import itertools as it, collections as co, json, math
from fractions import Fraction as Q
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
import fmm_a1237_portal_native_shears as m
from fmm_a1239_portal_laurent_pole_packets import lseries
from fmm_a1244_portal_double_boundary_search import specs
from fmm_a1245_portal_jet_rank_cleanup import pairtrim
def ground(E):
    val=[]
    for F in E:
        D=[]
        for U in F:
            V={}
            for e in sorted(U):
                for i,c in U[e].items():
                    if i not in V:V[i]=(e,c)
            D.append(V)
        val.append(D)
    return val
def char(t):
    return tuple((h*6+t[h]//6,(h+1)%3*6+t[h]%6)for h in range(3))
def inequalities(G):
    D={}
    for i,F in enumerate(G):
        for t in it.product(*F):
            w=sum(U[k][0]for k,U in zip(t,F))
            q=[0]*18
            for u,v in char(t):q[u]+=1;q[v]-=1
            q=tuple(q)
            if any(q):
                v=D.get(q)
                if v is None or v[0]>w:D[q]=(w,i,t)
            elif w<0:return None,(i,t,w)
    return D,None
def try_limits(G,D):
    A=np.array(list(D),dtype='float64');b=np.array([v[0]for v in D.values()],dtype='float64')
    warm=linprog(np.zeros(18),A_ub=A,b_ub=b,bounds=(None,None),method='highs')
    if not warm.success:return [],warm.message
    points=[]
    for p in (warm,):
        x=[Q(float(t)).limit_denominator(10000)for t in p.x]
        if all(sum(a*c for a,c in zip(x,y))<=v[0]for y,v in D.items()):points.append(x)
    return points,'ok'
def limit(G,x):
    T=[]
    for F in G:
        Z=[];loss=0
        for h,U in enumerate(F):
            V={(k,e+x[(h+1)%3*6+k%6]-x[h*6+k//6]):c for k,(e,c)in U.items()}
            a=min(e for k,e in V);loss+=a
            Z.append({k:c for (k,e),c in V.items()if e==a})
        assert loss==0
        T.append(Z)
    m.brent(T)
    B=[m.rankmod(m.paired(T,h),m.P)for h in range(3)]
    return T,B
def main():
    H=[]; C=co.Counter();saved=[]
    for j,(X,c,k)in enumerate(specs()):
        E=lseries(X,c,emin=-19,emax=11);G=ground(E)
        A,w=inequalities(G)
        if w is not None:
            C['exact_neginvariant_obstruction']+=1;H.append((k,w));continue
        L,status=try_limits(G,A)
        if not L:
            C['lp_no_exact_solution']+=1;H.append((k,status));continue
        C['feasible']+=1
        for x in L:
            T,B=limit(G,x);entry=dict(case=j, label=k,rank=B,weights=list(map(str,x)));saved.append(entry)
            if min(B)<153:
                S=pairtrim(T); m.brent(S)
                if len(S)<153:
                    m.dump_tape(f'A1236/physical-toric-limit-{j}-exact-{len(S)}.json',S,entry)
                    raise SystemExit('verified 152 or below')
        if j%12==11: print('cases',j+1,C,flush=True)
    print(C,saved,flush=True)
    with Path('FMM-A1246-regular-physical-monomial-limit-result.json').open('x')as file:json.dump(dict(counts=C,obstructions=H,feasible=saved),file);file.write('\n')
if __name__=='__main__':main()

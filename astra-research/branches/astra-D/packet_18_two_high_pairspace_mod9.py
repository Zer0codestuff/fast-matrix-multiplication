"""Simultaneous mod-nine lift of the compact 7-space tangent construction."""
from collections import Counter
from itertools import product,combinations
from pathlib import Path
import math,json
import numpy as np
from packet_18_two_high_scout import D,P,subsolve,mat
from packet_18_saturated_segre_lifts import smith

def exact_system(H,w):
    # Quotient by a canonical echelon basis; result is a system in all
    # ambient generator increments and last RHS column.
    r=len(w)
    I=np.eye(r,dtype=np.int64)
    Q=mat([P.quotient(z,H) for z in I])
    v=mat(P.quotient(w,H))
    return np.concatenate([Q.T,v[:,None]],axis=1)

def elimination(T):
    R={};n=T.shape[1]-1
    for v in T:
        x=v.copy()
        for j,r in R.items():
            a=x[j]
            if a:x=(x-a*r)%3
        k=np.flatnonzero(x)
        if not len(k):continue
        j=int(k[0])
        if j==n:return None
        R[j]=x*x[j]%3
    return R

def run():
    Z=P.ZZ;F=Z.transpose(1,2,0).reshape(Z.shape[1],-1)
    w,E,C=smith(F.T.tolist())
    da,db,dc=P.ds;na,nb,nc=Z.shape
    EE=np.asarray(E,dtype=np.int64)
    T0=json.load(open('packet_18_two_high_scout_result.json'))['rank7_extensions'][0]
    ex=T0['extension'];k,L=list(D.GG.items())[ex];Lines=[*D.L0.values(),*L]
    def lift(x,y):
        a,b=np.zeros(na,dtype=np.int64),np.zeros(nc,dtype=np.int64)
        a[:da]=x;b[:dc]=y
        return np.outer(b,a).ravel()
    rs=[]
    for p,a,c in L:
        if list(p) not in T0['vectors']:continue
        h=lift(a,c);U=np.array([*EE,h])
        if len(P.basis(U%3))!=9:
            rs.append(dict(p=p,condition='p belongs to saturated image mod3; no unique projected extension'))
            continue
        UT=P.basis(U%3)
        E1=np.eye(na,dtype=np.int64);E2=np.eye(nc,dtype=np.int64)
        C0=[]
        def conditions(Ev):
            pp,aa,cc=Ev
            H=lift(aa,cc)
            r=np.zeros(na,dtype=np.int64);r[:da]=aa
            s=np.zeros(nc,dtype=np.int64);s[:dc]=cc
            q=subsolve(H%3,U%3)
            assert np.array_equal(q@U%3,H%3)
            carry=(H-q@U)//3
            assert np.all((H-q@U)%3==0)
            tangent=[*(np.outer(s,j).ravel() for j in E1),*(np.outer(j,r).ravel() for j in E2)]
            V=P.basis([*UT.values(),*tangent])
            if not q[-1]:
                y=P.quotient(carry%3,V)
                return None if any(y) else np.zeros((0,len(h)+1),dtype=np.int64)
            return exact_system(V,carry*q[-1]%3)
        data=[(t,u,v,conditions((t,u,v))) for t,u,v in Lines if t!=p]
        p0=conditions((p,a,c))
        assert p0 is not None
        ok=[r for r in data if r[-1] is not None];hist=Counter();witness=[]
        for U0 in combinations(ok,6):
            if len(P.basis([p,*[r[0] for r in U0]]))<7:
                hist['rank_failed']+=1;continue
            R=elimination(np.concatenate([p0,*[r[-1] for r in U0]])); 
            if R is None:
                hist['inconsistent']+=1;continue
            hist['possible']+=1
            if len(witness)<6:
                delta=np.zeros(len(h),dtype=np.int64)
                for j,v in sorted(R.items(),reverse=True):delta[j]=(v[-1]-v[:-1]@delta)%3
                witness.append(dict(rank=len(R),representative=delta.tolist(),six=[[list(a),list(c)] for _,a,c,_ in U0]))
        r=dict(p=p,retained_other_primitive_lines=len(ok),all_lines=len(data),hist=hist,witnesses=witness)
        rs.append(r);print(r,flush=True)
    Path('packet_18_two_high_pairspace_mod9_result.json').write_text(json.dumps(rs,indent=2,default=lambda u:int(u))+'\n')
if __name__=='__main__':run()

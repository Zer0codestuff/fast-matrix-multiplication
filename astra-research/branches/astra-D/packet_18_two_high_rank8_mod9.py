"""Two-high-pole residue extension with an eight-dimensional Segre span."""
from collections import Counter
from itertools import product,combinations
from time import perf_counter
from pathlib import Path
import math,json
import numpy as np
from packet_18_two_high_pairspace_mod9 import D,P,subsolve,mat,smith,exact_system,elimination
from packet_six_tangent_rank import projective,echelon

def run():
    Z=P.ZZ;F=Z.transpose(1,2,0).reshape(Z.shape[1],-1)
    w,E,C=smith(F.T.tolist())
    da,db,dc=P.ds;na,nb,nc=Z.shape
    EE=np.asarray(E,dtype=np.int64)
    def lift(x,y):
        a,b=np.zeros(na,dtype=np.int64),np.zeros(nc,dtype=np.int64)
        a[:da]=x;b[:dc]=y
        return np.outer(b,a).ravel()
    rs=[];N={}
    stats=Counter()
    for ex,(e,L) in enumerate(D.GG.items()):
        Lines=[*D.L0.values(),*L]
        V0=echelon([t for t,*_ in Lines])
        if len(V0)!=8:continue
        L0=mat([subsolve(t,V0) for t,*_ in Lines])
        for p,a,c in L:
            h=lift(a,c);U=np.array([*EE,h])
            if len(P.basis(U%3))!=9:
                stats['p_in_saturation']+=1
                continue
            UT=P.basis(U%3)
            E1=np.eye(na,dtype=np.int64);E2=np.eye(nc,dtype=np.int64)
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
            # If p is not in the compact saturated space, every AC direction may
            # still be projected to E9 as otherwise p outside rank9 would be impossible.
            if any(any(P.quotient(lift(aa,cc)%3,UT)) for tt,aa,cc in Lines):
                # Any six simple lines plus p, S, and tangent generate P8; all
                # P8 needs to lie in the same mod-3 E9.
                stats['full_extension_not_in_saturation_plus_p']+=1
                continue
            j0=next(i for i,e in enumerate(Lines) if e[0]==p)
            p0=conditions((p,a,c));assert p0 is not None
            cs=[conditions(v) if i!=j0 else None for i,v in enumerate(Lines)]
            ids=[j for j,z in enumerate(cs) if z is not None]
            span0=mat([L0[j0],*L0[ids,:]])
            if len(echelon(span0))<7:
                stats['rank_below_7_after_individual_mod9']+=1
                continue
            # T_p∩P8. A 7-space needs a missing quotient direction of the tangent.
            T=[*(np.outer(c,y).ravel() for y in np.eye(da,dtype=np.int64)),
                   *(np.outer(z,a).ravel() for z in np.eye(dc,dtype=np.int64))]
            R0=P.basis(V0)
            R=[P.quotient(z,R0) for z in T]
            S0={}
            KT=[]
            for j,r in enumerate(R):
                u=mat(r);d=np.eye(len(T),dtype=np.int64)[j]
                for k,(g,q) in S0.items():
                    y=u[k];u=(u-y*g)%3;d=(d-y*q)%3
                z=np.flatnonzero(u)
                if len(z):
                    jj=int(z[0]);y=u[jj];S0[jj]=(u*y%3,d*y%3)
                else:KT.append(subsolve(d@mat(T)%3,V0))
            if len(KT)<2:
                stats['degenerate_tangent_in_intersection']+=1
                continue
            U0=mat(list(projective(8)))
            ok=((U0@L0[j0])%3==0)&np.any(U0@mat(KT).T%3,axis=1)
            mask=U0[ok]@L0[ids,:].T%3
            valid6s=set()
            for v in mask:
                js=tuple(ids[i] for i,t in enumerate(v) if not t)
                if len(js)<6:continue
                if len(echelon(mat([L0[j0],*L0[list(js),:]])))<7:continue
                valid6s.update(combinations(js,6))
            S=Counter();ret=[]
            for v in valid6s:
                if len(echelon(mat([L0[j0],*L0[list(v),:]])))!=7:
                    S['dependent']+=1;continue
                R0=elimination(np.concatenate([p0,*[cs[j] for j in v]]))
                if R0 is None:S['mod9_inconsistent']+=1;continue
                S['possibles']+=1
                if len(ret)<10:ret.append(dict(lines=v,rank=len(R0)))
            row=dict(extension=ex,base=list(p),all_lines=len(Lines),remaining_individually=len(ids),good_planes=int(np.sum(ok)),counts=dict(S),witnesses=ret)
            rs.append(row);stats['checked_after_individual']+=1;print(row,flush=True)
    obj=dict(summary=dict(stats),rows=rs)
    print(obj,flush=True)
    Path('packet_18_two_high_rank8_mod9_result.json').write_text(json.dumps(obj,indent=2,default=lambda u:int(u))+'\n')
if __name__=='__main__':run()

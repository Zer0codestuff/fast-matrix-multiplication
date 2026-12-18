"""Can the all-dirty atom11 family contact the independent T18 rational families?"""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
from collections import Counter
import json
from sympy import Matrix
from packet_313_dirty_nonflip_family import pull,sc,score
from packet_313_dirty_nonflip_contacts import affine,unit3
from packet_313_rational_nonflip_families import write_germ,candidate,score as t18_score,canonical
from packet_313_nonflip_joint import pencil

def coeff(V,i):
    q=V.get(i)
    if q is None:return Q(0),Q(0)
    return tuple(Q(str(q.numer.get((k,),0)/q.denom.LC)) for k in (0,1))
def main():
    H,A,nz=pull()
    M=write_germ();Z=[];S=Counter()
    for i,T in zip(H['support'],A):
        for k,r in enumerate(T):
            V=affine(r)
            if not any(w.numer.degree()>0 for w in V.values()):continue
            R=list(zip(*(coeff(V,i) for i in range(len(r)))))
            X=Matrix.hstack(*(Matrix(v) for v in R))
            assert X.rank()==2
            for j,G in enumerate(M):
                for (b,l),(a0,b0) in pencil(G).items():
                    if l!=k:continue
                    Y=Matrix.hstack(Matrix(a0),Matrix(b0))
                    if Y.rank()<2:continue
                    N=Matrix.hstack(X,-Y).nullspace()
                    S[len(N)]+=1
                    if not N:continue
                    if len(N)>1:
                        Z.append(dict(axis=k,pair=[i,G['ids'][b]],family=j,coincident_line=True));continue
                    a,c,d,e=map(Q,N[0])
                    ta=c/a if a else None
                    tb=e/d if d else None
                    Q0=unit3(1+ta/2) if ta is not None else None
                    W0=candidate(G,tb) if tb is not None else None
                    ans=t18_score(canonical(W0)) if W0 else None
                    row=dict(axis=k,pair=[i,G['ids'][b]],family=j,t_atom11=str(ta),t_T18=str(tb),atom11_Z1_3=Q0 is not None,
                             T18_score=ans,T18_Z1_3=not ans[-1] if ans is not None else False)
                    Z.append(row);print(row,flush=True)
    Path('packet_313_dirty_nonflip_cross_contacts_result.json').write_text(json.dumps(dict(sha=H['source_sha'],comparisons=dict(S),intersections=Z),indent=2)+'\n')
    print(dict(S),flush=True)
if __name__=='__main__':main()

"""When the quadratic-pole pair's common residue is inside the B-image."""
from pathlib import Path
from itertools import product,combinations
from collections import Counter
import json
import numpy as np
from packet_18_two_high_scout import D,P,tangent,mat,subsolve
from packet_six_tangent_rank import echelon

def main():
    H=P.basis(list(D.L0));assert len(H)==6
    U=P.basis(D.E);assert len(U)==7
    out=[]
    for p,a,c in D.L0.values():
        T=tangent(a,c)
        # Joint membership conditions: a rank-two tangent correction must reach
        # the missing seventh direction of the B-image modulo its Segre hull.
        TH=P.basis([P.quotient(t,H) for t in T])
        survives=all(not any(P.quotient(P.quotient(t,H),TH)) for t in D.E)
        row=dict(base_pair=list(p),a=list(a),c=list(c),survives=survives,
                 tangent_intersection_with_residue=7-len(echelon([P.quotient(t,P.basis(T)) for t in D.E])))
        if survives:
            T0=[]
            W=[]
            for t in T:
                z=P.quotient(t,H)
                if len(echelon([*W,z]))>len(W):W.append(z);T0.append(t)
            Q=[P.quotient(t,H) for t in D.B]
            e=next(x for x in Q if any(x));i=next(i for i,v in enumerate(e) if v)
            b=mat([q[i]*e[i]%3 for q in Q]);tau=subsolve(e,W)@mat(T0)%3
            F=(mat(D.B)-b[:,None]*tau[None,:])%3
            assert not any(any(P.quotient(t,H)) for t in F)
            row['explicit_tangent']=tau.reshape(len(c),len(a)).tolist()
            row['base_B']=b.tolist()
            L=list(H.values())
            row['rank6_residual_in_hull']=[[int(a) for a in subsolve(f,L)] for f in F]
        out.append(row)
        print(row,flush=True)
    obj=dict(scope='p in residue, simple atoms plus p span the six-dimensional Segre hull',rows=out,
             survived=sum(x['survives'] for x in out))
    Path('packet_18_two_high_inside_result.json').write_text(json.dumps(obj,indent=2,default=lambda u:int(u))+'\n')
if __name__=='__main__':main()

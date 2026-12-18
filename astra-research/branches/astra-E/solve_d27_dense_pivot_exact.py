"""Solve the fourth global orbit basis vector over exact rationals, avoiding CRT truncation."""
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
import json,sys
from flint import fmpq_mat
from scout_global_orbit_pair_kernel import reads,coords
from replay_global_pair_kernel import pair_residual,exact_residual,as_tuple
HERE=Path(__file__).resolve().parent
P=10000019


def go():
    n='49x54x53_m60290_Q_pairmerged';Q,S=reads(27,n);D=coords(27,S);O={t:(f,i,size) for t,f,i,size in Q}
    X=next(a for a in json.load(open(HERE/'global-orbit-pair-kernel-d27-10000019.json')) if a['factor']==1)
    W=next(a for a in X['candidates'] if a['pivot'][0]=='C17');support=[as_tuple(t) for t,_,_,_ in W['tags']];pivot=as_tuple(W['pivot']);support.remove(pivot);N=len(support)
    R=defaultdict(dict)
    for i,tag in enumerate(support+[pivot]):
        H,N0=pair_residual(1,{tag:F(1)},O,D);assert N0==1
        for k,v in H.items():
            if v:R[k][i]=v if i<N else -v
        if (i+1)%100==0:print('columns',i+1,'rows',len(R),flush=True)
    basis={};rows=[]
    for row in sorted(R.values(),key=len):
        v={k:x%P for k,x in row.items() if k<N and x%P}
        while v:
            h=min(v);w=v[h];B=basis.get(h)
            if B is None:
                c=pow(w,-1,P);basis[h]={k:c*x%P for k,x in v.items()};rows.append(row);break
            for j,u in B.items():
                b=(v.get(j,0)-w*u)%P
                if b:v[j]=b
                else:v.pop(j,None)
        if len(rows)==N:break
    assert len(rows)==N
    A=fmpq_mat([[x.get(k,0) for k in range(N)] for x in rows]);b=fmpq_mat(N,1,[x.get(N,0) for x in rows]);print('exact solve',N,'unknowns',flush=True)
    z=A.solve(b);v=[F(int(z[i,0].numerator),int(z[i,0].denominator)) for i in range(N)];B=dict(zip(support,v))|{pivot:F(1)}
    assert exact_residual(1,B,O,D,27)
    (HERE/'global-d27-fixed-C17-solution.json').write_text(json.dumps(dict(pivot=pivot,relation=[[t,str(q)] for t,q in B.items()],exact_rows=len(R)),indent=2));print('wrote exact lift',len(B),flush=True)

if __name__=='__main__':go()

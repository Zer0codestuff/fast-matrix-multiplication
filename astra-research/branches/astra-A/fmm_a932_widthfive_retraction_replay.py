"""Independently replay one- and two-mark retractions found in A931."""
import argparse,glob,json,time
from pathlib import Path
import sympy as sp
p=argparse.ArgumentParser();p.add_argument('--offset',type=int,required=True);a=p.parse_args()
S=Path('fmm_a923_four_helper_retraction_replay.py').read_text().split('out=[]')[0]
exec(S,globals())
D=json.load(open(f'FMM-A931-rational-widthfive-multi-mark-offset{a.offset}.json'))
out=[]
for d in D:
    x=d['evidence']
    if not x:continue
    S=d['helpers'];a0,b,c=x['axis_a'],x['mode'],x['axis_c'];q=x['quotient'];n=x['marks']
    RR=[setup(S,k)for k in range(3)]
    A0,A,U=RR[a0];B0,B,V=RR[b];C0,C,Y=RR[c]
    L=mat(x['Z']);U0=mat(x['a0']);V0=mat(x['B0'])
    Z=sp.Matrix.hstack(*V)
    assert Z[B0:,:].rank()==q and Z[B0:,:]*L==sp.zeros(q,n)
    assert L.rank()==n and n==5-q
    Vt=Z*L
    assert not any(Vt[B0:,:])
    assert B[list(pivot[b]),:]*Vt==V0 and V0.rank()==n
    v=A[list(pivot[a0]),:A0].inv()*U0
    K=x['kill_K'];J=x['support_J'];g=dict(zip(J,map(sp.Rational,x['g'])))
    Ra=sorted(set(J)|set(j for j in range(len(S))if j not in K))
    pa=retraction(A0,U,Ra,[g.get(j,0)*v for j in Ra])
    pc=retraction(C0,Y,K,[sp.zeros(C0,1)]*len(K))
    assert pa is not None and pc is not None
    LL=sp.Matrix.hstack(*[Y[j][C0:,:]for j in K]).T
    E=sp.Matrix.vstack(*[L[j,:]/g[j]if j in g else sp.zeros(1,n)for j in K])
    dc=lin(LL,E)
    assert dc is not None
    ell=sp.zeros(n,C0).row_join(dc.T)
    for j in K:
        assert not any(pc*Y[j])
        if j in g:assert pa*U[j]==g[j]*v and (ell*Y[j]).T*g[j]==L[j,:]
        else:assert not any(ell*Y[j])
    assert all(not any(pa*U[j]) for j in range(len(S))if j not in K)
    out.append(dict(i=d['i'],helpers=S,mode=b,axis_a=a0,axis_c=c,quotient=q,marks=n,
                    pa=pa.tolist(),pc=pc.tolist(),ell=ell.tolist()))
f=Path(f'FMM-A932-widthfive-retraction-replay-offset{a.offset}.json')
with f.open('x')as file:json.dump(out,file,indent=2,default=str);file.write('\n')
print('verified exact retractions',len(out),'marks2',sum(x['marks']==2 for x in out),flush=True)

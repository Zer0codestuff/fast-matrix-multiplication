"""Shared-slice commutator images as an exact tensor-rank obstruction over Q."""
from pathlib import Path
from random import Random
from itertools import product
from fractions import Fraction as F
import json
from flint import nmod_mat
from E36_odd_edge_defect_abstract import abstract
p=Path(__file__).resolve().parent
P=10000019
def core():
 J=(1,4,6,7,8,9,10);X={j:(1,i)for i,j in enumerate(J)}|{2:(-1,0),5:(-1,1)}
 T=[[[0]*7 for _ in range(7)]for _ in range(7)]
 for w,*Q in abstract():
    H=[]
    for f in Q:
      h=[0]*7
      for j,c in enumerate(f):
        if j in X:
           s,k=X[j];h[k]+=c*s
      H.append(h)
    for i,j,k in product(range(7),repeat=3):T[i][j][k]+=int(w)*H[0][i]*H[1][j]*H[2][k]
 return T
def run():
 T=core();n=len(T);rg=Random(139871)
 rand=lambda q:[rg.randrange(-7,8)for _ in range(q)]
 def M(u):return nmod_mat([[sum(u[k]*T[k][i][j]for k in range(n))for j in range(n)]for i in range(n)],P)
 best=(0,0)
 for rr in range(128):
    I=rand(n);Q=M(I)
    if not Q.det():continue
    V=Q.inv();z=rand(n);A=M(z)*V;C=[]
    for j in range(28):
        t=rand(n);B=M(t)*V;R=A*B-B*A;rk=R.rank()
        if rk<6:continue
        if rk>6:print('ordinary commutator already proves residual rank≥11',rr,t,rk);return
        Z,k=R.transpose().nullspace();assert k==1
        H=[int(Z[i,0])for i in range(n)];C.append(dict(coeffs=t,rank=rk,normal=H))
        r2=nmod_mat([f['normal']for f in C],P).rank()
        if (r2,len(C))>best:
            if r2>best[0]:print('trial',rr,'normal rank',r2,'commutator count',len(C),flush=True)
            best=max(best,(r2,len(C)))
        if r2>=5:
            J=dict(tensor=T,prime=P,identity_slice=I,anchor_slice=z,commutators=C,normal_rank=r2,lower=11)
            (p/'E55-E36-residual-shared-commutator-certificate.json').write_text(json.dumps(J,indent=2)+'\n')
            print('PROVED residual rank≥11/packet≥35',rr,r2,len(C),flush=True);return
 print('no strengthening',best,flush=True)
if __name__=='__main__':run()

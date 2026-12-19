"""Linear simultaneous commutator-image bound for E36 residual."""
from pathlib import Path
from random import Random
from itertools import product,combinations
import json
from flint import nmod_mat
from E55_shared_commutator_images import core,P
p=Path(__file__).resolve().parent
def run():
 T=core();n=len(T);rg=Random(139871)
 rand=lambda q:[rg.randrange(-7,8)for _ in range(q)]
 def M(u):return nmod_mat([[sum(u[k]*T[k][i][j]for k in range(n))for j in range(n)]for i in range(n)],P)
 I=rand(n);Q=M(I);assert Q.det();V=Q.inv()
 C=[];R=[]
 for k in range(n):R.append([I[h]if k==i else 0 for h in range(n)for i in range(n)])
 O=set()
 for zz in range(32):
    z=rand(n);A=M(z)*V
    for jj in range(32):
        u=rand(n);B=M(u)*V;D=A*B-B*A;rk=D.rank()
        if rk!=6:continue
        Z,k=D.transpose().nullspace();assert k==1
        H=[int(Z[i,0])for i in range(n)]
        row0=[x*y%P for x in z for y in H];row1=[x*y%P for x in u for y in H]
        E=nmod_mat(R+[row0,row1],P)
        if E.rank()>len(R):C.append(dict(anchor=z,other=u,normal=H))
        # Keep independent equations for economical certificates.
        if nmod_mat(R+[row0],P).rank()>len(R):R.append(row0)
        if nmod_mat(R+[row1],P).rank()>len(R):R.append(row1)
        O.add(tuple(z));O.add(tuple(u))
    print(zz,'constraints',len(R),'dofs',n*n-len(R),flush=True)
 V,d0=nmod_mat(R,P).nullspace()
 def ev(u):return [[sum(x*int(V[h*n+i,j])for h,x in enumerate(u))%P for j in range(d0)]for i in range(n)]
 def mat(u):return nmod_mat(ev(u),P)
 V0=list(sorted(O));ranks=sorted(set(mat(x).rank()for x in V0));print('eval dims',ranks,flush=True)
 U0=[]
 for u,v in combinations(V0[:35],2):
    if (M(u)*Q.inv()*M(v)*Q.inv()-M(v)*Q.inv()*M(u)*Q.inv()).rank()!=6:continue
    A=ev(u);B=ev(v);r=nmod_mat([a+b for a,b in zip(A,B,strict=True)],P).rank();U0.append(r)
    if r<6:
        print('potential',u,v,r,flush=True);break
 else:print('paired ranks',sorted(set(U0)),flush=True)
 J=dict(prime=P,I=I,independent_constraints=len(R),dofs=d0,evals=ranks,paired_ranks=sorted(set(U0)),tests=C)
 (p/'E56-E36-commutator-linear-maps-scout.json').write_text(json.dumps(J,indent=2)+'\n')
if __name__=='__main__':run()

"""Look at exact flags before choosing the complementary-subspace test."""
from pathlib import Path
import itertools as it,json,random
import sympy as sp
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1240_pole_packet_ranks import P,mm,mat_inv,rank_dense
def main():
 H=exact();del H[(9,9,9)];R=[]
 for h in range(3):
  a,b=(h+1)%3,(h+2)%3;n=8
  M=[sp.Matrix(n,n,lambda i,j:H.get(tuple((k if r==h else i if r==a else j)for r in range(3)),0))for k in range(9)]
  rr=random.Random(6321970+h);B=None
  for tr in range(100):
    f,u,v=[[rr.randint(-2,2)for _ in range(9)]for _ in range(3)]
    def co(f):return sum((a*m for a,m in zip(f,M)),sp.zeros(8))
    N=co(f)
    if not N.det():continue
    U=N.inv();X=[m*U for m in M];A=co(u)*U;B0=co(v)*U;K=A*B0-B0*A
    if K.rank()!=6:continue
    G=sum((3**i*W for i,W in enumerate(X)),sp.zeros(8));E=G.eigenvects()
    simple=all(m==1 and e.is_Rational for e,m,_ in E) and len(E)==8
    if not simple:continue
    B=sp.Matrix.hstack(*(v[0]for e,m,v in E));B1=B.inv();X=[B1*m*B for m in X];A,B0=[B1*m*B for m in (A,B0)];K=A*B0-B0*A
    support={(i,j)for i,j in it.product(range(n),repeat=2)if i!=j and any(m[i,j]for m in X)}
    D={(i,j)for m,w in it.combinations(X,2)for i,j in it.product(range(n),repeat=2)if (m*w-w*m)[i,j]}
    rs=sorted({i for i,j in D});cs=sorted({j for i,j in D});closure=set(support)
    while True:
       T={(i,j)for i,k in closure for k1,j in closure if k==k1}
       if T<=closure:break
       closure|=T
    Drs=sorted({i for i,j in closure});Dcs=sorted({j for i,j in closure})
    print(h,'f,u,v',f,u,v,'det',N.det(),'sat',K.rank(),'slice',sorted(support),'comm',sorted(D),'axis',rs,cs,'closure',sorted(closure),flush=True)
    F=[]
    if len(rs)==len(cs)==6:
       Y=K.extract(rs,cs).inv()
       for W in (A,B0):
          F.append([(W*m-m*W).extract(rs,cs)*Y for m in X])
       for Q in F:
          S=sum((7**i*A for i,A in enumerate(Q)),sp.zeros(6));ev=S.eigenvects()
          print('eig',[(str(e),q)for e,q,v in ev],flush=True)
          if len(ev)!=6:continue
          T=sp.Matrix.hstack(*(v[0]for e,q,v in ev));Ti=T.inv()
          V=[Ti*m*T for m in Q];E={(i,j)for i,j in it.product(range(6),repeat=2)if i!=j and any(m[i,j]for m in V)}
          W=[tuple(I)for I in it.combinations(range(6),3)if not any(j in I and i not in I for i,j in E)]
          print('invariants',W,'edges',sorted(E),flush=True)
    R.append(dict(h=h,f=f,u=u,v=v,support=sorted(support),comm_support=sorted(D),rows=rs,cols=cs,closure=sorted(closure),basis=[[str(z)for z in r]for r in B.tolist()],normalized_slices=[[[str(z)for z in r]for r in m.tolist()]for m in X]));break
  print('no sample'if B is None else 'sample found',flush=True)
 with Path('FMM-A1626-double-L-flag-structure-pilot.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()

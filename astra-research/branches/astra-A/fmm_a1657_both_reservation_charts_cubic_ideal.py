"""Generate universal cubic minors after both legal rank-one slice reservations."""
from pathlib import Path
import itertools as it,json,random,collections as co,sys
import sympy as sp
from flint import nmod_mat as Mat,nmod_mpoly_ctx
from fmm_a1631_double_L_full_wedge_balanced_bidegree import det
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1573_free_boundary_dyad_adjugate_pilot import piv
p=1009
def main(i):
 D=json.loads(Path('FMM-A1655-single-hyperplane-rankone-slice-inventory.json').read_text());J=json.loads(Path('FMM-A1647-independent-double-ray-bilinear-replay.json').read_text())
 t=D[i];rr=random.Random(632303+i)
 def rv(Q):return int(Q.p)*pow(int(Q.q),-1,p)%p
 phi=J[i//2]['forms'][1-t['j']];f0=t['hyperplane'];h=t['h'];m=t['m'];n=3-h-m;ax=[m,h,n]
 H=exact()
 MM=[sp.Matrix(9,8,lambda i,j:H.get(tuple((idx,i,j)[ax.index(t)]for t in range(3)),0))for idx in range(8)]
 W0=sum((a*m for a,m in zip(f0,MM)),sp.zeros(9,8));assert W0.rank()==1
 c=W0.columnspace()[0];r=W0.rowspace()[0]
 P=sp.Matrix.hstack(*c.T.nullspace()).T
 R=sp.Matrix.hstack(*r.nullspace())
 us=[[P*M for M in MM],[M*R for M in MM]]
 mods=[[Mat([[rv(sp.Rational(z))for z in row]for row in A.tolist()],p)for A in S]for S in us]
 B0=sp.Matrix([f0,phi]);sol=B0.gauss_jordan_solve(sp.Matrix([0,1]),freevar=True)
 bb=sol[0].subs({x:0 for x in sol[1]});U0=sp.Matrix.hstack(bb,*B0.nullspace())
 U=[[rv(z)for z in row]for row in U0.tolist()]
 C3=nmod_mpoly_ctx.get(('F','X','Y'),p);F,X1,Y=C3.gens()
 C6=nmod_mpoly_ctx.get(tuple('v'+str(j)for j in range(6)),p);Z=C6.gens()
 def mons(d):
    return [tuple(t.count(j)for j in range(6))for k in range(d+1)for t in it.combinations_with_replacement(range(6),k)]
 mon=mons(3);assert len(mon)==84
 def vec(f):return [sum(a*r for a,r in zip(f,u))%p for u in zip(*U)]
 def pol(f):
    x=vec(f);return x[0]+sum(a*v for a,v in zip(x[1:],Z))
 def rng(q=8):return [rr.randint(-2,2)for _ in range(q)]
 def at(f,M,m=7,n=7):return sum((a*m for a,m in zip(f,M)),Mat(m,n,p))
 def rank_rows(A):return Mat(A,p).rank()if A else 0
 records=[];bank=[];charts=[]
 cols={}
 def save():
    q=dict(i=i,held=h,mode=m,hyperplane=f0,phi=phi,cols=mon,affine_mod_basis=U,charts=charts,cert=records,bank=bank)
    with Path(f'FMM-A1657-both-reservation-charts-cubic-ideal-{i}.json').open('x')as file:json.dump(q,file)
 for tr in range(28):
    side=tr%2
    W=mods[side];nr,nc=W[0].nrows(),W[0].ncols()
    # Pivot-set adapted to a random full slice, then independent rank-preserving dense selectors.
    for _ in range(10):
       f=rng();N=at(f,W,nr,nc);cs=piv(N)
       if len(cs)==7:break
    else:continue
    rs=piv(Mat([[int(N[i,j])for i in range(nr)]for j in cs],p))
    if len(rs)!=7:continue
    P0=[[int(j==k) if j in rs else rr.randint(-3,3)for j in range(nr)]for k in rs]
    Q0=[[int(j==k) if j in cs else rr.randint(-3,3)for k in cs]for j in range(nc)]
    Pm,Qm=Mat(P0,p),Mat(Q0,p);M=[Pm*A*Qm for A in W];T=at(phi,M)
    fs=[f for f in (rng()for _ in range(15))if at(f,M).det()]
    if not fs:continue
    current=dict(side=side,P=P0,Q=Q0,fs=fs)
    charts.append(current)
    for f in fs[:4]:
       G=at(f,M).inv();W=T*G;h0=sum(int(W[j,j])for j in range(7))%p
       div=(1-h0*F)**2
       assert W.rank()<=1
       for _ in range(5):
          u,v=rng(),rng();A=at(u,M)*G;B=at(v,M)*G;D0=A*B-B*A;X0=W*B-B*W;Y0=A*W-W*A;F0=A*W*B-B*W*A
          W1=[[int(D0[j,k])*(1-h0*F)+int(F0[j,k])*F-int(X0[j,k])*X1-int(Y0[j,k])*Y for k in range(7)]for j in range(7)]
          order=list(it.product(it.combinations(range(7),5),repeat=2));rr.shuffle(order)
          xx,yy,zz=pol(f),pol(u),pol(v)
          for rr0,cc0 in order[:100]:
             num=det([[W1[j][k]for k in cc0]for j in rr0],C3)
             if not num:continue
             Q,rem=divmod(num,div)
             assert not rem and Q.total_degree()<=3
             p0=sum(int(a)*xx**i*yy**j*zz**k for (i,j,k),a in Q.to_dict().items())
             P=p0.to_dict();row=[int(P.get(m,0))for m in mon]
             if rank_rows(bank+[row])==len(bank):continue
             bank.append(row);records.append(dict(chart=len(charts)-1,f=f,u=u,v=v,rs=rr0,cs=cc0))
             if len(bank)==84:break
          if len(bank)==84:break
       if len(bank)==84:break
    print(i,tr,'reserve',side,'bank',len(bank),'unit',rank_rows(bank+[[1]+[0]*83])==len(bank),flush=True)
    if len(bank)==84:break
 save()
if __name__=='__main__':main(int(sys.argv[1]))

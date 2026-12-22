"""Independent exact certificate via evaluations of literal stabilized commutators."""
from pathlib import Path
import itertools as it,json,random,hashlib
import sympy as sp
from flint import nmod_mat as Mat
from fmm_a1527_exact_completion_coordinates import exact
def main():
 H=exact();D=json.loads(Path('FMM-A1647-independent-double-ray-bilinear-replay.json').read_text())
 R=[]
 for i in range(12):
    path=Path(f'FMM-A1657-both-reservation-charts-cubic-ideal-{i}.json')
    raw=path.read_bytes();data=json.loads(raw)
    if len(data['cert'])!=84:
       print('skipping without full rank',i,len(data['cert']),flush=True);continue
    h,m=data['held'],data['mode'];j0=3-h-m;ax=[m,h,j0]
    MM=[sp.Matrix(9,8,lambda i,j:H.get(tuple((idx,i,j)[ax.index(t)]for t in range(3)),0))for idx in range(8)]
    def co(f):return sum((a*m for a,m in zip(f,MM)),sp.zeros(9,8))
    f0,phi=data['hyperplane'],data['phi'];assert [f0,phi] in [D[i//2]['forms'],D[i//2]['forms'][::-1]]
    flag=json.loads(Path('FMM-A1646-exact-third-ray-bilinear-obstruction.json').read_text())[i//2]
    h0=i//2;assert flag['h']==h and flag['side']==D[h0]['side']
    # Prove this is the shared character hyperplane, not the other polar.
    L0=sp.Matrix(flag['left']).applyfunc(sp.Rational);E0=sp.Matrix(flag['right']).applyfunc(sp.Rational)
    Y0=L0*E0;nonzero=[(j,k)for j,k in it.product(range(2),repeat=2)if Y0[j,k]]
    assert len(nonzero)==1
    j,k=nonzero[0]
    ax0=[h,(h+1)%3,(h+2)%3]
    S0=[sp.Matrix(8,8,lambda i,j:H.get(tuple((idx,i,j)[ax0.index(t)]for t in range(3)),0))for idx in range(9)]
    N0=sum((a*m for a,m in zip(flag['f'],S0)),sp.zeros(8));G0=N0.inv()
    SS=[m*G0 if flag['side']=='left' else (m*G0).T for m in S0]
    lf=L0[j,:];ey=E0[:,k];kk=next(i for i,v in enumerate(ey)if v)
    cs=[]
    for A in SS:
       u=A*ey;v0=u[kk]/ey[kk];assert u==v0*ey and lf*A==v0*lf;cs.append(str(v0))
    physical=lf if flag['side']=='left' else lf*G0.T
    assert sp.Matrix.vstack(physical,sp.Matrix([f0])).rank()==1

    W=co(f0);assert W.rank()==1;c=W.columnspace()[0];r=W.rowspace()[0]
    # The exact quotient selectors used by the witness, reconstructed from the physical slice.
    PL=sp.Matrix.hstack(*c.T.nullspace()).T
    PR=sp.Matrix.hstack(*r.nullspace())
    fphi=sp.Matrix([f0,phi]);S,P=fphi.gauss_jordan_solve(sp.Matrix([0,1]));b=S.subs({x:0 for x in P})
    ray=sp.Matrix.hstack(b,*fphi.nullspace())
    assert ray.rank()==7 and fphi*ray==sp.Matrix([[0]*7,[1]+[0]*6])
    RR=[]
    for J in data['charts']:
       Ll,Rr=[sp.Matrix(J[k])for k in ('P','Q')]
       A=[Ll*(PL*M if J['side']==0 else M*PR)*Rr for M in MM];H0=sum((a*m for a,m in zip(phi,A)),sp.zeros(7))
       assert H0.rank()<=1
       RR.append(A)
    hit=None
    for p in (1013,1019,1021,1031,1061,1009):
       def mod(q):q=sp.Rational(q);return int(q.p)*pow(int(q.q),-1,p)%p
       def mat(A):return Mat([[mod(x)for x in r]for r in A.tolist()],p)
       stages=[[mat(M)for M in S]for S in RR];Ray=mat(ray)
       seen={};certs=[];bad=False
       def at(M,u):return sum((a*m for a,m in zip(u,M)),Mat(7,7,p))
       for J in data['cert']:
          k=J['chart'];key=(k,*J['f'])
          if key not in seen:
             N=at(stages[k],J['f']);d=int(N.det())
             if not d:bad=True;break
             Hi=at(stages[k],phi);M0=N.inv();T=Hi*M0;tr=sum(int(T[j,j])for j in range(7))%p
             seen[key]=(N,Hi,M0,d,tr)
          N,Hi,M0,d,tr=seen[key]
          U=at(stages[k],J['u']);V=at(stages[k],J['v'])
          certs.append((key,J['u'],J['v'],U,V,J['rs'],J['cs']))
       if bad:continue
       rr=random.Random(63292117+i+p)
       E=[];grid=[];prev=0;good=0
       for _ in range(140):
          vals=[1]+[rr.randrange(p)for _ in range(6)]
          w=[sum(int(Ray[j,k])*v for k,v in enumerate(vals))%p for j in range(8)]
          def dot(v):return sum(a*b for a,b in zip(v,w))%p
          d1={key:(1-tr*dot(key[1:]))%p for key,(N,Hi,M0,d,tr)in seen.items()}
          if any(not x for x in d1.values()):continue
          nc={}
          for key,(N,Hi,M0,d,tr)in seen.items():
             Q=N-dot(key[1:])*Hi
             assert int(Q.det())==d1[key]*d%p
             nc[key]=Q.inv(),Q*M0
          row=[]
          for key,u,v,U,V,rs,cs in certs:
             N,Hi,M0,d,tr=seen[key];G,Q=nc[key];ds=d1[key]
             U0=(U-dot(u)*Hi)*G;V0=(V-dot(v)*Hi)*G
             K=ds*(U0*V0-V0*U0)*Q
             a=Mat([[int(K[i,j])for j in cs]for i in rs],p)
             row.append(int(a.det())*pow(ds,-2,p)%p)
          rank=Mat(E+[row],p).rank()
          if rank>prev:E.append(row);grid.append(vals[1:]);prev=rank
          good+=1
          if prev==84:break
       print(i,p,'exact-evaluation rank',prev,'good points',good,flush=True)
       if prev==84:hit=dict(index=i,p=p,rank=prev,grid=grid,input_sha256=hashlib.sha256(raw).hexdigest(),shared_exact_char=cs,shared_form=f0);break
    assert hit is not None, (i,'all replay primes fail')
    R.append(hit)
 with Path('FMM-A1658-independent-cubic-off-intersection-replay.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()

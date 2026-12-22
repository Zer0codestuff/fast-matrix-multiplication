"""Exact jet identities + independent literal commutator evaluation rank."""
from pathlib import Path
import itertools as it,json,random,hashlib
import sympy as sp
from flint import fmpq as Q,fmpq_mat as Mat,nmod_mat,fmpq_mpoly_ctx
from fmm_a1667_ranktwo_square_chart_reference_coverage import build,affine
from fmm_a1631_double_L_full_wedge_balanced_bidegree import det

def main():
 i,j=0,0
 D=json.loads(Path('FMM-A1666-original-ranktwo-correction-locus-probe.json').read_text())[i]
 path=Path(f'FMM-A1668-ranktwo-minor-polynomial-ideal-pilot-{i}-{j}-clean.json');raw=path.read_bytes();data=json.loads(raw)
 U0=affine(D['forms'],data['phi']);assert U0.cols==6
 a0=sp.Matrix([-1,0,0,0,0]);b0=sp.Matrix([0,1,0,0,0])
 a=U0*sp.Matrix([1,*a0]);b=U0*sp.Matrix([1,*b0])
 M=build(D)
 charts=[[sp.Matrix(J['P'])*m for m in M]for J in data['charts']]
 phi=data['phi']
 C=fmpq_mpoly_ctx.get(('F','X','Y'));F,X,Y=C.gens()
 def to(A):return Mat([[Q(str(z))for z in row]for row in A.tolist()])
 def rQ(u):return [Q(str(z))for z in u]
 charts=[[to(A)for A in w]for w in charts]
 hs=[sum((v*A for v,A in zip(phi,M)),Mat(8,8))for M in charts]
 def at(M,u):return sum((a*M for a,M in zip(u,M)),Mat(8,8))
 count=0
 for J in data['cert']:
    M=charts[J['chart']];U=at(M,J['u']);V=at(M,J['v']);Gi=at(M,J['f']).inv();H=hs[J['chart']]*Gi
    A,B=U*Gi,V*Gi;D0=A*B-B*A
    h=sum(H[k,k]for k in range(8));h2=sum(H[k,k]*H[l,l]-H[k,l]*H[l,k]for k,l in it.combinations(range(8),2));J0=H*H-h*H
    assert H.rank()<=2 and H*J0==-h2*H and h*h-4*h2
    d=1-h*F+h2*F*F
    L=[A*H*B-B*H*A,A*J0*B-B*J0*A,H*B-B*H,J0*B-B*J0,A*H-H*A,A*J0-J0*A]
    G=[[D0[i,j]*d+sum(A[i,j]*q for A,q in zip(L,(F,F*F,-X,-F*X,-Y,-F*Y)))for j in J['cs']]for i in J['rs']]
    P,T=divmod(det(G,C),d*d);assert not T and P.total_degree()<=4
    def point(v):return [Q(str(sum(a*b for a,b in zip(J[k],v))))for k in ('f','u','v')]
    aa,bb=point(a),point(b)
    assert not P(*bb)
    for k in range(3):
       for I in it.combinations_with_replacement(range(3),k):
          Q0=P
          for j in I:Q0=Q0.derivative(j)
          assert not Q0(*aa)
    count+=1
 print('exact jets',count,flush=True)
 # Independently evaluate the normalized commutator on rational points then reduce.
 for p in (1013,1019,1021,1009):
   def mod(q):return int(q.numerator)*pow(int(q.denominator),-1,p)%p
   def mat(A):return nmod_mat([[mod(z)for z in w]for w in A.tolist()],p)
   def at(M,u):return sum((a*M for a,M in zip(u,M)),nmod_mat(8,8,p))
   ch=[[mat(A)for A in W]for W in charts];ph=[mat(a)for a in hs]
   rows=[];dt=[];bad=False
   for J in data['cert']:
      M=ch[J['chart']];N=at(M,J['f']);U,V=[at(M,J[k])for k in ('u','v')]
      if not N.det():bad=True;break
      NN=N.inv();H=ph[J['chart']]
      rows.append((J,N,H,NN,U,V));dt.append(int(N.det()))
   if bad:continue
   E=[];grid=[];rr=random.Random(6324235+p)
   Q0=mat(to(U0))
   for tr in range(160):
      pt=[1]+[rr.randrange(p)for _ in range(5)];v0=[sum(int(Q0[i,k])*a for k,a in enumerate(pt))%p for i in range(8)]
      def sc(u):return sum(a*b for a,b in zip(u,v0))%p
      d=[];W=[]
      for J,N,H,NN,U,V in rows:
         G=N-sc(J['f'])*H
         d.append(int(G.det()))
         W.append(G)
      if not all(d):continue
      v=[]
      for (J,N,H,NN,U,V),N0,dd,dd0 in zip(rows,W,d,dt):
         s=dd*pow(dd0,-1,p)%p;Gi=N0.inv()
         U0=(U-sc(J['u'])*H)*Gi;V0=(V-sc(J['v'])*H)*Gi
         K=s*(U0*V0-V0*U0)*N0*NN
         M=nmod_mat([[int(K[i,j])for j in J['cs']]for i in J['rs']],p)
         v.append(int(M.det())*pow(s,-2,p)%p)
      r=nmod_mat(E+[v],p).rank()
      if r>len(E):E.append(v);grid.append(pt[1:])
      if r==104:break
   print(p,'evaluation rank',len(E),flush=True)
   if len(E)==104:break
 else:raise RuntimeError('independent evaluation rank')
 print('exact ray candidates',list(a),list(b))
 with Path('FMM-A1670-ranktwo-patch-exact-fat-point-certificate.json').open('x')as file:
   json.dump(dict(i=i,j=j,exact_jets=count,independent_rank=104,prime=p,grid=grid,
        candidates=[list(map(str,a)),list(map(str,b))],certificate_sha=hashlib.sha256(raw).hexdigest()),file)
if __name__=='__main__':main()

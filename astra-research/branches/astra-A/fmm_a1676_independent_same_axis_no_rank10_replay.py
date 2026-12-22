"""Orthogonal replay of all same-axis quotient controls including physical cover flags."""
from pathlib import Path
import itertools as it,json,collections as co,hashlib
import sympy as sp
from flint import fmpq as Q,fmpq_mat as Mat,fmpq_mpoly_ctx
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1673_double_same_axis_rank10_d_probe import make
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import marginal_pivots
def mat(A):return Mat([[Q(str(z))for z in row]for row in A])
def fmt(A):return [[str(z)for z in r]for r in A.tolist()]
def main():
 H=exact();del H[(9,9,9)]
 flags=json.loads(Path('FMM-A1540-all-three-fixed-L-quotients-rank13-result.json').read_text())
 cover=json.loads(Path('FMM-A1552-all-exterior-parameters-sharp-ratio-cones-result.json').read_text())
 chars=json.loads(Path('FMM-A1674-same-axis-diagonal-character-ray-charts.json').read_text())
 dirs=json.loads(Path('FMM-A1620-ranktwo-ratio-arrangement-replay-result.json').read_text())
 _,S=read('FMM-A1457-full-r153-core-variant-0.json');R=S[-14:]
 A=json.loads(Path('FMM-A1454-cyclic-seven-surgery-result.json').read_text());Lglobal=dict(A['formula'][0][2]);P=marginal_pivots(tensor(R))
 C=fmpq_mpoly_ctx.get(tuple('x'+str(i)for i in range(7)));X=C.gens()
 O=[]
 for h in range(3):
   ax=[h,(h+1)%3,(h+2)%3];m=[sp.Matrix(9,9,lambda i,j:H.get(tuple((k,i,j)[ax.index(a)]for a in range(3)),0))for k in range(8)]
   def co(v,M):return sum((a*m for a,m in zip(v,M)),sp.zeros(9))
   J=flags[h];N=co(J['source']['reference'],m);B=sp.Matrix(J['flags_basis']).applyfunc(sp.Rational)
   Z=[B.inv()*M*N.inv()*B for M in m]
   support={(i,j)for i,j in it.product(range(9),repeat=2)if i!=j and any(M[i,j]for M in Z)}
   assert support==set(map(tuple,J['support_offdiag']))
   assert all((i,k)in support for i,j in support for jp,k in support if j==jp)
   assert all((j,i)not in support for i,j in support)
   edge=list(map(tuple,cover[h]['matched_edges']))
   r,c=zip(*edge)
   assert len(set(r))==len(set(c))==6
   assert sum(all((i,j)in support for i,j in zip(r,Q0))for Q0 in it.permutations(c))==1
   assert all(not any((i,k)in support and (k,j)in support for k in range(9))for i,j in edge)
   E=[]
   for i,j in edge:
      G=sp.Matrix([[W[i,i]for W in Z],[W[j,j]for W in Z],[W[i,j]for W in Z]])
      assert G.rank()==3;E.append(G)
   target=sp.Matrix(dirs[h]['common_triple_direction']).applyfunc(sp.Rational)
   tri=[]
   for I in it.combinations(range(6),3):
      K=sp.Matrix.vstack(*[w.T for j in I for w in E[j].nullspace()]).nullspace()
      if K:
         assert len(K)==1 and sp.Matrix.hstack(K[0],target).rank()==1
         tri.append(I)
   assert len(tri)==4
   for J0 in chars[9*h:9*(h+1)]:
      j=J0['char'];assert J0['h']==h
      r=sp.Matrix(J0['ray']).applyfunc(sp.Rational);d=sp.Matrix([a[j,j]for a in Z])
      assert sp.Matrix.hstack(r,d).rank()==1
      P0=sp.Matrix(J0['projection']).applyfunc(sp.Rational);assert P0.rank()==7 and not any(P0*r)
      U=J0['comm'];assert U is not None
      S0=[co(u,m) for u in P0.tolist()]
      Ml=sp.Matrix(U['P']);Mr=sp.Matrix(U['Q'])
      N,A,B=[Ml*co(U[k],S0)*Mr for k in ('f','u','v')]
      assert N.det()==sp.Rational(U['det'])
      K=A*N.inv()*B-B*N.inv()*A
      assert K.rank()==U['rank']>4
   M,PB=make(h);assert PB.rank()==7
   v=sp.Matrix([sp.Rational(Lglobal.get(i,0))for i in P[h]])
   if h==2:v=-v
   k=next(k for k,u in enumerate(v)if u)
   F=sp.Matrix.hstack(*(sp.eye(9)[:,j]for j in range(9)if j!=k),v)
   Y=F.inv()*sp.Matrix(9,14,lambda i,j:sp.Rational(R[j][h].get(P[h][i],0)))
   U=sp.Matrix(fmt(PB)).applyfunc(sp.Rational)*Y[:8,:]
   lost=[j for j in range(14)if not any(U[:,j])];assert len(lost)==3
   path=Path(f'FMM-A1675-same-axis-d-exact-transport-h{h}-start2-n61.json');raw=path.read_bytes();data=json.loads(raw)
   assert len(data)==61 and len({d['t']for d in data})==61
   def con(f):return sum((a*m for a,m in zip(f,M)),Mat(9,9))
   polars=0;paired=0
   for D0 in data:
     f=[D0['t']**k for k in range(7)];assert D0['f']==f and D0['axes']==ax
     N0=con(f);assert N0.det()==Q(D0['refdet'])
     S0=[N0.transpose().solve(M.transpose()).transpose()for M in M]
     u,v=D0['u'],D0['v'];assert len(u)==len(v)==7
     A,B=[sum((q*m for q,m in zip(a,S0)),Mat(9,9))for a in (u,v)]
     rs,cs=D0['rs'],D0['cs'];assert len(rs)==len(cs)==2
     cut=lambda T:Mat([[T[i,j]for j in cs]for i in rs])
     K0=cut(A*B-B*A);assert K0.det()==Q(D0['det6']) and K0.det()
     PS=[]
     for U,J0,y in zip((A,B),D0['certificates'],(v,u)):
        W=[cut(U*M-M*U)for M in S0]
        M2=[[sum(M[i,j]*x for M,x in zip(W,X))for j in range(2)]for i in range(2)]
        K=M2[0][0]*M2[1][1]-M2[0][1]*M2[1][0]
        assert len(J0)==2
        forms=[list(map(Q,A['form']))for A in J0];assert Mat(forms).rank()==2
        P0,Q0=[sum(a*x for a,x in zip(w,X))for w in forms]
        scale=K0.det()/(sum(a*b for a,b in zip(forms[0],y))*sum(a*b for a,b in zip(forms[1],y)))
        assert K==scale*P0*Q0
        L=[]
        for i,v0 in enumerate(J0):
           Pj=[];Qj=[]
           for sy in v0['samples']:
             sy=list(map(Q,sy));assert sum(a*b for a,b in zip(forms[i],sy))==0 and sum(a*b for a,b in zip(forms[1-i],sy))
             G=sum((a*M for a,M in zip(sy,W)),Mat(2,2))
             A0,B0,C0,D1=G.entries();assert G.rank()==1 and A0*D1-B0*C0==0
             if A0 or B0:Qj.append([B0,-A0])
             else:Qj.append([D1,-C0])
             if A0 or C0:Pj.append([C0,-A0])
             else:Pj.append([D1,-B0])
             assert Mat([Pj[-1]])*G==Mat(1,2) and G*Mat([[a]for a in Qj[-1]])==Mat(2,1)
             polars+=1
           L.append((Pj,Qj))
        groups=[]
        for i in range(2):
           a,b=L[i][0],L[1-i][1]
           if Mat(a).rank()==Mat(b).rank()==1:groups.append((a,b))
        PS.append(groups)
     assert list(map(len,PS))==D0['groups']
     for (A0,B0),(C0,D1) in it.product(*PS):
        assert Mat(A0+C0).rank()<2 or Mat(B0+D1).rank()<2
        paired+=1
   print(h,'references',len(data),'chars',9,'polars',polars,'native killed',lost,'pair checks',paired,flush=True)
   O.append(dict(h=h,references=len(data),chars=9,polars=polars,pair_checks=paired,lost=lost,
                 sha256=hashlib.sha256(raw).hexdigest(),cover_triples=tri))
 with Path('FMM-A1676-independent-same-axis-no-rank10-replay.json').open('x')as file:json.dump(O,file,indent=2)
if __name__=='__main__':main()

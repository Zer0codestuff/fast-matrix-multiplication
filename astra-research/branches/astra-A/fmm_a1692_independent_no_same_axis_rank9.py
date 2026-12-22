"""Orthogonal exact replay of universal three-line same-axis lower bound."""
from pathlib import Path
import itertools as it,json,hashlib,collections as collections0,random
import sympy as sp
from flint import fmpq as Q,fmpq_mat as Mat,fmpq_mpoly_ctx,fmpq_poly,nmod_mat
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1684_finite_planes_order8_exact_transport import make as make8
from fmm_a1691_rankone_reserved_char_pairs_order7_transport import make as make7
from fmm_a1591_exceptional_infinity_character_pin import kshape
def cv(A):return Mat([[Q(str(x))for x in r]for r in A.tolist()])
def sv(A):return sp.Matrix([[str(v)for v in r]for r in A.tolist()]).applyfunc(sp.Rational)
def read(A):return Mat([[Q(x)for x in r]for r in A])
def cut(A,I,J):return Mat([[A[i,j]for j in J]for i in I])
def con(f,A,n=9):return sum((a*m for a,m in zip(f,A)),Mat(n,n))
def can(X):
 Y,p=X.rref();return Y[:len(p),:]
def ks(X):return sp.Matrix.hstack(*X.nullspace()).T if X.nullspace()else sp.zeros(0,X.cols)
def intersect(W):
 if not W:return sp.eye(7)
 return ks(sp.Matrix.vstack(*(ks(X)for X in W)))
def null(X):return [list(map(lambda v:Q(str(v)),list(a)))for a in sv(X).nullspace()]
def probe(S,X,Y,rs,cs,checks):
 n=S[0].nrows();A,B=[con(z,S,n)for z in (X,Y)];D=A*B-B*A;K=cut(D,rs,cs);assert K.det()
 CL=cut(D,range(n),cs)*K.inv();RL=K.inv()*cut(D,rs,range(n))
 ctx=fmpq_mpoly_ctx.get(tuple('x'+str(i)for i in range(len(S))));P=ctx.gens()
 G=[];np=0
 for U,forms,y in zip((A,B),checks,(Y,X)):
    W=[cut(U*M-M*U,rs,cs)for M in S]
    J0=[[sum(M[i,j]*p for M,p in zip(W,P))for j in range(2)]for i in range(2)]
    F=J0[0][0]*J0[1][1]-J0[0][1]*J0[1][0]
    L=[list(map(Q,v['form']))for v in forms];assert len(L)==2 and Mat(L).rank()==2
    d=K.det()
    for l in L:
      q=sum(a*b for a,b in zip(l,y));assert q;d/=q
    assert F==d*sum(a*p for a,p in zip(L[0],P))*sum(a*p for a,p in zip(L[1],P))
    vals=[]
    for i,rec in enumerate(forms):
       rs0=[];cs0=[]
       for q in rec['samples']:
          q=list(map(Q,q))
          assert not sum(a*b for a,b in zip(q,L[i])) and sum(a*b for a,b in zip(q,L[1-i]))
          T=con(q,W,2);A0,B0,C0,D0=T.entries();assert T.rank()==1
          l=[C0,-A0]if (A0 or C0)else [D0,-B0]
          r=[B0,-A0]if (A0 or B0)else [D0,-C0]
          assert Mat([l])*T==Mat(1,2) and T*Mat([[a]for a in r])==Mat(2,1)
          rs0.append(l);cs0.append(r);np+=1
       assert rs0
       vals.append((rs0,cs0))
    V=[]
    for j in range(2):
       a,b=null(Mat(vals[j][0])),null(Mat(vals[1-j][1]))
       if len(a)==len(b)==1:V.append((CL*Mat([[v]for v in a[0]]),Mat([b[0]])*RL))
    G.append(V)
 return A,B,D,G,np

def transport(h,k,kind):
 if kind==8:
    M,_=make8(h,k);n=8;count=46
    path=Path(f'FMM-A1684-finite-planes-order8-projective-transport-{h}-{k}.json')
 else:
    M,D=make7(h,k);n=7;count=41
    path=Path(f'FMM-A1691-rankone-reserved-char-pairs-order7-transport-{h}-{k}.json')
 raw=path.read_bytes();data=json.loads(raw)
 if kind==7:assert D['reserved_form']==data['reserved_form']
 R=data['references'];assert len(R)==count and len({d['t']for d in R})==count
 polar=0;bad=0
 for rec in R:
    f=[rec['t']**i for i in range(6)];assert f==rec['f']
    P,Q0=[read(rec[k])for k in ('P','Q')]
    W=[P*M*Q0 for M in M];N=con(f,W,n)
    assert N.det() and N.det()==Q(rec['refdet'])
    Z=[N.transpose().solve(M.transpose()).transpose()for M in W]
    A,B,K,G,t=probe(Z,rec['u'],rec['v'],rec['rs'],rec['cs'],rec['certificates']);polar+=t
    assert list(map(len,G))==rec['counts']
    fs=[]
    for (U0,BR0),(U1,BR1)in it.product(*G):
      AA=Mat([a+b for a,b in zip(U0.tolist(),U1.tolist())])
      if AA.rank()!=2 or Mat(BR0.tolist()+BR1.tolist()).rank()!=2:continue
      # Search for a 2×2 invertible row selector without RREF.
      I=next(I for I in it.combinations(range(n),2)if cut(AA,I,[0,1]).det())
      P=cut(AA,I,[0,1]).solve(cut(K,I,range(n)))
      V0=Mat([P.tolist()[1]]);V1=-Mat([P.tolist()[0]])
      if U1*V0-U0*V1!=K:continue
      if Mat(V0.tolist()+BR0.tolist()).rank()!=1 or Mat(V1.tolist()+BR1.tolist()).rank()!=1:continue
      f0=None
      for m,S in enumerate(Z):
         rows=[];rhs=[]
         for T,a,b in ((A,U0,V0),(B,U1,V1)):
            D=T*S-S*T
            for i,j in it.product(range(n),repeat=2):
               rows.append([Q(ii==i)*b[0,j]for ii in range(n)]+[-Q(jj==j)*a[i,0]for jj in range(n)])
               rhs.append(D[i,j])
         if Mat([r+[z]for r,z in zip(rows,rhs)]).rank()>Mat(rows).rank():f0=m;break
      assert f0 is not None
      fs.append(f0)
    assert fs==rec['fail']
    bad+=len(fs)
 return dict(refs=count,polar=polar,linear_recoveries=bad,sha256=hashlib.sha256(raw).hexdigest())

def main():
 H=exact()
 D=json.loads(Path('FMM-A1680-same-axis-rank9-exceptional-planes-pilot.json').read_text())
 E=json.loads(Path('FMM-A1679-char-ray-second-direction-cover-arrangement.json').read_text())
 F=json.loads(Path('FMM-A1681-uniform-one-parameter-same-axis-rank9.json').read_text())
 flags=json.loads(Path('FMM-A1540-all-three-fixed-L-quotients-rank13-result.json').read_text())
 data=[]
 for J,E0,F0,J0 in zip(D,E,F,flags):
    h=J['h'];ax=[h,(h+1)%3,(h+2)%3]
    M=[sp.Matrix(9,9,lambda i,j:H.get(tuple((idx,i,j)[ax.index(a)]for a in range(3)),0))for idx in range(8)]
    def co(u):return sum((a*m for a,m in zip(u,M)),sp.zeros(9))
    N=co(J0['source']['reference']);B=sp.Matrix(J0['flags_basis']).applyfunc(sp.Rational)
    Z=[B.inv()*M*N.inv()*B for M in M]
    chars=[sp.Matrix([[a[i,i]for a in Z]])for i in range(9)]
    # Independently enumerate covers and all minimal selecting masks, instead of incremental arrangement.
    supp={(i,j)for i,j in it.product(range(9),repeat=2)if i!=j and any(M[i,j]for M in Z)}
    planes={tuple(can(A.col_join(B)))for A,B in it.combinations(chars,2)if A.col_join(B).rank()==2}
    for V in E0['char_cases']:
       r0=V['char'];A=sp.Matrix(V['project']).applyfunc(sp.Rational)
       assert A.cols==7 and A.rank()==7 and not any(chars[r0]*A)
       P={(i,j)for i,j in supp if r0 not in (i,j)}
       edges=sorted((i,j)for i,j in P if not any((i,k)in P and (k,j)in P for k in range(9)))
       assert set(edges)==set(map(tuple,V['cover_edges']))
       L=[can(sp.Matrix.vstack(chars[i],chars[j],sp.Matrix([[M[i,j]for M in Z]]))*A)for i,j in edges]
       T=[]
       for I in it.combinations(range(len(edges)),3):
           a,b=zip(*(edges[i]for i in I))
           if len(set(a))!=3 or len(set(b))!=3:continue
           if sum(all(t in P for t in zip(a,w))for w in it.permutations(b))!=1:continue
           S=set(i for i in I if L[i].rows==3)
           if S:T.append(S)
       S0=[]
       for k in range(len(edges)+1):
          for I in it.combinations(range(len(edges)),k):
             V0=set(I)
             if any(s<=V0 for s in S0)or any(not s&V0 for s in T):continue
             S0.append(V0)
       K=[can(intersect([L[i]for i in I]))for I in S0];uni={tuple(A):A for A in K if A.rows}
       keep=[A for A in uni.values()if not any(B.rows>A.rows and B.col_join(A).rank()==B.rows for B in uni.values())]
       assert {tuple(A)for A in keep}=={tuple(sp.Matrix(u).applyfunc(sp.Rational))for u in V['exceptional']}
       Ap=sp.Matrix(V['project']).applyfunc(sp.Rational)
       for X in keep:
          if X.rows==1:
             u=Ap.T.gauss_jordan_solve(X.T,freevar=True)
             q=u[0].subs({a:0 for a in u[1]})
             planes.add(tuple(can(chars[r0].col_join(q.T))))
    unique=sp.Matrix(E0['unique_nochar_plane']).applyfunc(sp.Rational)
    assert any(unique.col_join(x).rank()==2 for x in chars)
    planes.add(tuple(unique))
    cases={tuple(sp.Matrix(D['plane']).applyfunc(sp.Rational)):D for D in J['cases']}
    # Evaluate the univariate proof by literal normalized commutator times its invertible reference.
    fixed=sp.Matrix(F0['fixed']).applyfunc(sp.Rational)
    r0=sp.Matrix(F0['reference_direction']).applyfunc(sp.Rational)
    r1=sp.Matrix(F0['varying_direction']).applyfunc(sp.Rational)
    A0=cv(co(r0));A1=cv(co(r1));Z0=[cv(co(z))for z in fixed.T.tolist()]
    g=None
    for A in F0['charts']:
       n=A['n'];P,Q0=[read(A[k])for k in ('P','Q')]
       poly=fmpq_poly(list(map(Q,A['poly'])))
       count=0;k=len(A['rows']);degree=n*(k+1)
       assert poly.degree()<=degree and poly
       for t in range(-4,100):
          T=[A0+t*A1,*Z0];N,U,V=[P*con(A[x],T)*Q0 for x in ('f','u','v')]
          if not N.det():continue
          N0=N.transpose().inv().transpose()
          X,Y=U*N0,V*N0;W=(X*Y-Y*X)*N
          assert poly(t)==N.det()**(k+1)*cut(W,A['rows'],A['cols']).det()
          count+=1
          if count==degree+1:break
       assert count==degree+1
       g=poly if g is None else g.gcd(poly)
    assert list(map(str,g.coeffs()))==F0['gcd']
    v=sp.symbols('t');pg=sp.Poly(sum(sp.Rational(str(q))*v**i for i,q in enumerate(g.coeffs())),v)
    Fs=pg.factor_list()[1];assert all(p0.degree()==1 for p0,e in Fs)
    for t in [None]+[-p0.nth(0)/p0.nth(1)for p0,e in Fs]:
       W=sp.Matrix.hstack(r1 if t is None else r0+t*r1,fixed)
       P=can(ks(W.T));assert tuple(P)in cases
       planes.add(tuple(P))
    assert planes<=set(cases)
    checks=collections0.Counter();Re=[]
    for V in sorted(planes):
       A=cases[V];k=J['cases'].index(A)
       W=sp.Matrix(A['quotient']).applyfunc(sp.Rational);P0=sp.Matrix(A['plane']).applyfunc(sp.Rational)
       assert W.rank()==6 and not any(P0*W.T)
       Z=[cv(co(w))for w in W.tolist()]
       if A['comm']:
          C0=A['comm'];n=C0['order'];P,Q0=[read(C0[k])for k in ('P','Q')]
          N,U,V=[P*con(C0[x],Z)*Q0 for x in ('f','u','v')]
          assert N.det()==Q(C0['det'])
          G=N.inv();K=U*G*V-V*G*U
          assert K.rank()==C0['rank']>2*(9-n);checks['direct']+=1
       elif A['koszul']and A['koszul']['rank']>9*A['koszul']['atom']:
          K=A['koszul'];p=1013
          def mod(x):return int(x.numerator)*pow(int(x.denominator),-1,p)%p
          d0=K['d'];n=K['n'];hd=K['hd'];a,b=(hd+1)%3,(hd+2)%3
          sh=[6,9,9]
          masks=list(it.combinations(range(n),d0));coefs=list(it.combinations(range(n),d0+1));S={u:i for i,u in enumerate(coefs)}
          Q0=[[0]*(len(masks)*sh[a])for _ in range(len(coefs)*sh[b])]
          for i,j,k0 in it.product(*map(range,sh)):
             z=mod(Z[i][j,k0]);coord=(i,j,k0)
             if not z:continue
             for jj,Mask in enumerate(masks):
                for v in range(n):
                  if v in Mask or not K['projection'][v][coord[hd]]:continue
                  s=tuple(sorted((*Mask,v)));sgn=(-1)**sum(x<v for x in Mask)
                  Q0[S[s]*sh[b]+coord[b]][jj*sh[a]+coord[a]]+=sgn*z*K['projection'][v][coord[hd]]
          rank=nmod_mat([[x%p for x in r]for r in Q0],p).rank()
          assert rank>9*K['atom'];checks['koszul']+=1
       else:
          kind=7 if A['sources'][0][0]=='chars' else 8
          tr=transport(h,k,kind);Re.append(tr);checks[f'transport{kind}']+=1
    print(h,len(planes),dict(checks),'ref',sum(r['refs']for r in Re),'polars',sum(r['polar']for r in Re),flush=True)
    data.append(dict(h=h,planes=len(planes),checks=dict(checks),transport=Re))
 with Path('FMM-A1692-independent-no-same-axis-rank9.json').open('x')as file:json.dump(data,file)
if __name__=='__main__':main()

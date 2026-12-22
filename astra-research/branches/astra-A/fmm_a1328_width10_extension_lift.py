"""Attempt a 9-term lift of the width-ten core from the 4-quotient plus 3 kernel characters."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,collections as co,json
import sympy as sp
from fmm_a1245_portal_jet_rank_cleanup import matrix_decomp
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import outer,pivots,residue
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
def main():
    H=next(E for E in json.loads(Path('FMM-A1320-one-plus-core-flattten-bounds.json').read_text())if E['index']==59)
    X={tuple(k):Q(v)for k,v in H['compact_tensor']};R=[]
    for h in range(3):
      a,b=(h+1)%3,(h+2)%3
      M=[sp.zeros(7)for _ in range(7)]
      for t,c in X.items():M[t[h]][t[a],t[b]]=sp.Rational(c)
      V=None
      for z in range(1,10):
        T=sum((z**i*A for i,A in enumerate(M)),sp.zeros(7))
        if T.det():V=T;break
      Y=[A*V.inv()for A in M];C=[A*B-B*A for A,B in it.combinations(Y,2)]
      W=sp.Matrix.vstack(*C).nullspace()
      G=list(W)
      for j in range(7):
          e=sp.eye(7)[:,j]
          if sp.Matrix.hstack(*G,e).rank()>len(G):G.append(e)
      G=sp.Matrix.hstack(*G);Z=[G.inv()*B*G for B in Y]
      assert all(B[:3,:3].is_diagonal()and B[3:,:3]==sp.zeros(4,3)for B in Z)
      # Choose row-frame of quotient with sum of row-matrix ranks 6.
      transforms=[sp.eye(4)]
      for i,j in it.permutations(range(4),2):
          for a0 in (-1,1):
              J=sp.eye(4);J[i,j]=a0;transforms.append(J)
      def rr(F):
          Q0=[F*A[3:,3:]for A in Z]
          U=[sp.Matrix([list(A.row(i))for A in Q0])for i in range(4)]
          return sum(A.rank()for A in U),U
      r,_,F=min((rr(F)[0],k,F)for k,F in enumerate(transforms))
      r,rows=rr(F);assert r<=6
      D=[]
      for i,W in enumerate(rows):
          Q0={j:{k:Q(W[k,j])for k in range(7)if W[k,j]}for j in range(4)}
          K=matrix_decomp({j:X for j,X in Q0.items()if X})
          D.extend((i,chi,v)for v,chi in K)
      assert len(D)==r
      Z0=[outer(chi,v)for i,chi,v in D]
      sol=[]
      for j in range(3):
          c={l:Q(A[j,j])for l,A in enumerate(Z)if A[j,j]}
          W={4*l+k:Q(A[j,3+k])for l,A in enumerate(Z)for k in range(4)if A[j,3+k]}
          E=[*Z0,*(outer(c,{k:Q(1)})for k in range(4))]
          # outer uses stride 36; adapt target and basis to the same convention.
          W={36*(q//4)+q%4:v for q,v in W.items()}
          R0=coordinate_target(E,W)
          P=pivots(E);rema=residue(W,P);assert (R0 is None)==bool(rema)
          sol.append(R0)
          print(h,j,'row ranks',[A.rank()for A in rows],'compatible',R0 is not None,'obstruction',[[k//36,k%36,str(v)]for k,v in rema.items()],flush=True)
      # Exact reconstruction if the compatible geometry is reached.
      if all(v is not None for v in sol):
          G0=sp.diag(sp.eye(3),F)
          Fterms=[]
          for i,(l,c,v)in enumerate(D):
              u=sp.Matrix([*[sp.Rational(w.get(i,0))for w in sol],*[int(k==l)for k in range(4)]])
              v0=sp.Matrix([[0,0,0,*[sp.Rational(v.get(k,0))for k in range(4)]]])
              a1=G*G0.inv()*u;b1=v0*G.inv()*V
              Fterms.append((c,a1,b1))
          for j in range(3):
              c={l:Q(A[j,j])for l,A in enumerate(Z)if A[j,j]}
              u=sp.eye(7)[:,j];v=sp.zeros(1,7);v[0,j]=1
              for k in range(4):v[0,3+k]=sp.Rational(sol[j].get(len(D)+k,0))
              Fterms.append((c,G*u,v*G.inv()*V))
          for i,A0 in enumerate(M):
              assert A0==sum((sp.Rational(c.get(i,0))*u*w for c,u,w in Fterms),sp.zeros(7))
          data=dict(mode=h,terms=len(Fterms),compact=[[[i,str(v)]for i,v in c.items()]+[]for c,u,w in Fterms],
                    factors=[[[[i,str(x)]for i,x in c.items()],[[i,str(x)]for i,x in enumerate(u)if x],[[i,str(x)]for i,x in enumerate(v)if x]]for c,u,v in Fterms])
          with Path('FMM-A1328-width10-exact-9-compact.json').open('x')as file:json.dump(data,file)
          raise SystemExit('verified compact rank 9')
      R.append(dict(mode=h,quotient_r=r,compatible=[a is not None for a in sol]))
    with Path('FMM-A1328-width10-extension-lift-result.json').open('x')as file:json.dump(R,file);file.write('\n')
if __name__=='__main__':main()

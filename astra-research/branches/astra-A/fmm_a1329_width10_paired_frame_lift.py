"""Solve coordinated rank-six quotient frames and lift to the full 7^3 core."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,collections as co,json
import sympy as sp
import fmm_a1237_portal_native_shears as m
from fmm_a1245_portal_jet_rank_cleanup import matrix_decomp
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import outer,pivots,residue
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
def setup(M):
    for z in range(1,10):
        T=sum((z**i*A for i,A in enumerate(M)),sp.zeros(7))
        if T.det():break
    Y=[A*T.inv()for A in M];C=[A*B-B*A for A,B in it.combinations(Y,2)]
    G=sp.Matrix.vstack(*C).nullspace()
    for j in range(7):
        e=sp.eye(7)[:,j]
        if sp.Matrix.hstack(*G,e).rank()>len(G):G.append(e)
    G=sp.Matrix.hstack(*G);Z=[G.inv()*B*G for B in Y]
    assert all(B[:3,:3].is_diagonal()and B[3:,:3]==sp.zeros(4,3)for B in Z)
    transforms=[sp.eye(4)]
    for i,j in it.permutations(range(4),2):
        for a0 in (-2,-1,Q(-1,2),Q(1,2),1,2):
            J=sp.eye(4);J[i,j]=a0;transforms.append(J)
    def rr(F):
        Q0=[F*A[3:,3:]for A in Z];U=[sp.Matrix([list(A.row(i))for A in Q0])for i in range(4)]
        return sum(A.rank()for A in U),U
    r,_,F=min((rr(F)[0],k,F)for k,F in enumerate(transforms))
    return r,T,G,Z,F,rr(F)[1]
def rowdecomp(rows):
    D=[]
    for i,W in enumerate(rows):
        Q0={j:{k:Q(W[k,j])for k in range(7)if W[k,j]}for j in range(4)}
        K=matrix_decomp({j:X for j,X in Q0.items()if X})
        D.append([(chi,v)for v,chi in K])
    return D
def charts(D):
    B=[]; extra=[]
    for r,L in enumerate(D):
        R={}
        for chi,v in L:m.add(R,outer(chi,v),1)
        B.append(R)
        if len(L)==2:
            (a,b),(c,d)=L
            H=outer(a,b);m.add(H,outer(c,d),-1)
            extra.append([H,outer(a,d),outer(c,b)])
    return B,extra
def lin_solve(Z,D,B,E):
    A=[];p=0;K=[]
    for j in range(3):
        c={l:Q(F[j,j])for l,F in enumerate(Z)if F[j,j]}
        W={36*l+k:Q(F[j,3+k])for l,F in enumerate(Z)for k in range(4)if F[j,3+k]}
        Native=[*B,*(outer(c,{k:Q(1)})for k in range(4))]
        H=pivots(Native)
        T=[residue(X,H)for L in E for X in L];R=residue(W,H)
        keys=sorted(set(R)|set().union(*(X.keys()for X in T)))
        M=sp.Matrix([[X.get(k,0)for X in T]for k in keys]);Y=sp.Matrix([R.get(k,0)for k in keys])
        try:z,L=M.gauss_jordan_solve(Y)
        except ValueError:return None,j
        z=z.subs(dict(zip(L,[sp.Symbol(f't{i}')for i in range(p,p+len(L))])))
        p+=len(L);A.append(tuple(z));K.append([Native,W])
    return (A,K,p),None
def search(A,p):
    polys=[]
    for r in range(2):
        for j,k in it.combinations(range(3),2):
            for a,b in it.combinations(range(3),2):
                v=A[j][3*r+a]*A[k][3*r+b]-A[j][3*r+b]*A[k][3*r+a]
                v=sp.expand(v)
                if v:polys.append(v)
    print('parameters',p,'frame equations',list(dict.fromkeys(map(str,polys))),flush=True)
    t=[sp.Symbol(f't{i}')for i in range(p)]
    if not p:R=[{}]if not polys else []
    elif p<=8:
        G=sp.groebner(polys,*t,order='grevlex',domain=sp.QQ)
        print('basis',list(map(str,G.exprs)),flush=True)
        if G.exprs==[1]:return []
        try:R=sp.solve(G.exprs,t,dict=True,simplify=False)
        except (NotImplementedError,ValueError):return []
    else:R=[{}]
    sol=[]
    for d in R:
        U0=sorted(set(t)-d.keys(),key=str)
        for V in it.product([Q(0),Q(1),Q(-1),Q(2),Q(-2),Q(1,2),Q(-1,2)],repeat=len(U0)):
            if len(U0)>4:break
            W=dict(zip(U0,map(sp.Rational,V)));W.update({k:v.subs(W)for k,v in d.items()})
            if any(not v.is_Rational for v in W.values()):continue
            if any(p0.subs(W)!=0 for p0 in polys):continue
            Q0=[[Q(q.subs(W))for q in row]for row in A]
            S=[];OK=True
            for r in range(2):
                d0=next((R[3*r:3*r+3]for R in Q0 if any(R[3*r:3*r+3])),[Q(1),Q(0),Q(0)])
                a,b,c=d0;v=a*a+b*c
                if v<=0:OK=False;break
                u=sp.sqrt(v)
                if not u.is_Rational:OK=False;break
                S.append((d0,Q(u)))
            if OK:sol.append((S,W))
    return sol
def decomp_frames(D,S):
    R=[];rr=0
    for i,L in enumerate(D):
        if len(L)==1:
            a,b=L[0];R.append((i,a,b));continue
        (a,b),(c,d)=L;u,v,w=S[rr][0];q=S[rr][1];rr+=1
        for sign in (-1,1):
            P=[[Q(1,2)*(1+sign*u/q),Q(1,2)*sign*v/q],[Q(1,2)*sign*w/q,Q(1,2)*(1-sign*u/q)]]
            X=next(X for X in matrix_decomp({j:{i:t for i,t in enumerate(W)if t}for j,W in enumerate(P)}))
            x,y=X
            A={};B={}
            for i,c0 in x.items():m.add(A,[a,c][i],c0)
            for i,c0 in y.items():m.add(B,[b,d][i],c0)
            R.append((i if False else len(R),A,B))
        R[-2]=(i,R[-2][1],R[-2][2]);R[-1]=(i,R[-1][1],R[-1][2])
    return R
def main():
    H=next(E for E in json.loads(Path('FMM-A1320-one-plus-core-flattten-bounds.json').read_text())if E['index']==59)
    X={tuple(k):Q(v)for k,v in H['compact_tensor']};out=[]
    for h in range(3):
      a,b=(h+1)%3,(h+2)%3
      M=[sp.zeros(7)for _ in range(7)]
      for t,c in X.items():M[t[h]][t[a],t[b]]=sp.Rational(c)
      r,T,G,Z,F,W=setup(M)
      if r!=6:print(h,'skip row rank',r,flush=True);continue
      D=rowdecomp(W);B,E=charts(D)
      if len(E)!=2:continue
      L,fail=lin_solve(Z,D,B,E)
      if L is None:
          print(h,'linear impossibility at row',fail,flush=True);out.append(dict(mode=h,linear_fail=fail));continue
      S=search(L[0],L[-1])
      print(h,'split compatible frame systems',len(S),flush=True)
      for C,V in S:
          QQ=decomp_frames(D,C);Q0=[outer(a,b)for i,a,b in QQ]
          z=[]
          for j in range(3):
              native,other=L[1][j]
              E0=Q0+native[-4:]
              sol=coordinate_target(E0,other);assert sol is not None
              z.append(sol)
          # Full reconstruction formula validated before export.
          G0=sp.diag(sp.eye(3),F)
          Fterms=[]
          for i,(l,c,v)in enumerate(QQ):
              u=sp.Matrix([*[sp.Rational(w.get(i,0))for w in z],*[int(k==l)for k in range(4)]])
              v0=sp.Matrix([[0,0,0,*[sp.Rational(v.get(k,0))for k in range(4)]]])
              a1=G*G0.inv()*u;b1=v0*G.inv()*T
              Fterms.append((c,a1,b1))
          for j in range(3):
              c={l:Q(A[j,j])for l,A in enumerate(Z)if A[j,j]}
              u=sp.eye(7)[:,j];v=sp.zeros(1,7);v[0,j]=1
              for k in range(4):v[0,3+k]=sp.Rational(z[j].get(len(QQ)+k,0))
              Fterms.append((c,G*u,v*G.inv()*T))
          for i,A0 in enumerate(M):assert A0==sum((sp.Rational(c.get(i,0))*u*w for c,u,w in Fterms),sp.zeros(7))
          data=dict(mode=h,terms=len(Fterms),factors=[[[[i,str(x)]for i,x in c.items()],[[i,str(x)]for i,x in enumerate(u)if x],[[i,str(x)]for i,x in enumerate(v)if x]]for c,u,v in Fterms])
          with Path('FMM-A1329-width10-exact-9-compact.json').open('x')as file:json.dump(data,file)
          raise SystemExit('verified compact rank 9')
      out.append(dict(mode=h,free=L[-1],linear_fail=None,split_solutions=len(S)))
    with Path('FMM-A1329-width10-paired-frame-lift-result.json').open('x')as file:json.dump(out,file)
if __name__=='__main__':main()

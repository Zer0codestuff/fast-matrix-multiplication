"""One-parameter Case115: common displacement subspaces in a width-two commuting extension."""
from pathlib import Path
from itertools import product,combinations
import sympy as s,json,random
F=json.loads(Path('C-FMM-660-Ballard-rankone-shift-diagnostics.json').read_text())['115:1'];x=s.symbols('x:5');p=s.symbols('p');T=list(map(s.sympify,F['core'])); R=list(map(s.sympify,F['rankone_matrices']));M=sum((w*r for w,r in zip(x,T)),s.zeros(6,6))
sets=[(1,2,3,1,1),(2,1,-1,1,1),(1,-1,2,3,3),(2,3,5,7,7),(1,0,1,1,1),(1,0,1,2,3),(1,3,2,1,-3),(1,-2,3,4,1)]
O={}
def det(Z):return s.factor(Z.det(method='domain-ge'))
def nullrows(A,I,J):
 n=A.rows;I0=[i for i in range(n) if i not in I];B=A[I,J];d=det(B)
 C=A[I0,J]*B.adjugate(method='domain-ge');D=s.zeros(n-len(I),n)
 for jj,j in enumerate(I):D[:,j]=-C[:,jj]
 for jj,j in enumerate(I0):D[jj,j]=d
 return D.applyfunc(s.expand),d
for branch,sh in [('I',x[4]+p*x[3]),('II',(1-p)*(x[2]+x[3])+p*x[4])]:
 V=M+sh*R[0];U=[V.diff(z) for z in x];rac=[]
 def make(v):return sum((a*m for a,m in zip(v,U)),s.zeros(6,6))
 rr=random.Random(682);zz0=[tuple(int(k==i) for k in range(5)) for i in range(5)]
 vec=zz0+[tuple(rr.choice((1,0,-1)) for i in range(5)) for _ in range(12)]
 q0=[make(a) for a in vec];g=s.S.Zero
 for v in sets:
  S=make(v);d=s.factor(S.det(method='domain-ge'))
  if not d:continue
  A=S.adjugate(method='domain-ge').applyfunc(s.expand)
  for pi,P in enumerate(q0):
   C=[(P*A*Q-Q*A*P).applyfunc(s.expand) for Q in q0]
   for o in (0,1):
    for h in (0,1,-1,2,3):
     c0=[Z if o==0 else Z.T for Z in C];Zs=[];ms=[]
     for j,Z in enumerate(c0):
      K=Z.subs(p,h);J=list(K.rref()[1])
      if len(J)!=4:continue
      I=list(K[:,J].T.rref()[1]);Y,dz=nullrows(Z,I,J);Zs.append(Y);ms.append((j,I,J,dz))
     if len(Zs)<3:continue
     Y=s.Matrix.vstack(*Zs);KY=Y.subs(p,h);J=list(KY.rref()[1])[:5]
     if len(J)<5:continue
     I=list(KY[:,J].T.rref()[1])[:5];g0=s.factor(det(Y[I,J])*s.prod(ms[i//2][3] for i in set(I)));before=g;g=s.gcd(g0,g)
     if g!=before:
      rac.append({'base':v,'pvec':vec[pi],'orientation':o,'qvecs':[(vec[j],II,JJ) for j,II,JJ,_ in ms],'rows':I,'cols':J,'poly':str(g0),'gcd':str(g)});print(branch,'updated',g,flush=True)
     if g==1 or branch=='II' and g and not s.cancel(g/(p-1)**s.Poly(g,p).degree()).free_symbols:break
    if g==1 or branch=='II' and g and not s.cancel(g/(p-1)**s.Poly(g,p).degree()).free_symbols:break
   if g==1 or branch=='II' and g and not s.cancel(g/(p-1)**s.Poly(g,p).degree()).free_symbols:break
  print(branch,v,'overlap-gcd',g,flush=True)
  if g==1 or branch=='II' and g and not s.cancel(g/(p-1)**s.Poly(g,p).degree()).free_symbols:break
 O[branch]={'tests':rac,'gcd':str(g)};Path('C-FMM-682-Ballard-case115-width-two-intersections.json').write_text(json.dumps(O,indent=2))

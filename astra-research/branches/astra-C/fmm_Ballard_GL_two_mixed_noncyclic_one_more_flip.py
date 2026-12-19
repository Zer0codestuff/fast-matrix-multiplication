"""Noncyclic two-generation mixed family with nine independent parameters."""
import sys,argparse,json
from pathlib import Path
from itertools import combinations
from sympy import symbols,groebner,factor,Matrix,sympify
P=argparse.ArgumentParser()
P.add_argument('--out',required=True)
a=P.parse_args()
sys.argv=[__file__,'--out',a.out]
from fmm_Ballard_GL_two_mixed_family import terms,rot
t=symbols('t:3');u=symbols('u:3');v=symbols('v:3')
W=t+u+v
i,j,k=3,10,18
aa,bb,cc=[Matrix(q.tolist()) for q in terms[i]]
dd,ee,ff=[Matrix(q.tolist()) for q in terms[j]]
g=[Matrix(q.tolist()) for q in terms[k]]
C=cc+ff
T=[[Matrix(q.tolist()) for q in terms[l]] for l in range(23)]
for r in range(3):
    w=(1-t[r])*bb+t[r]*ee
    X=[aa+u[r]*g[0],(1-u[r]*v[r])*w+v[r]*g[1],C]
    Y=[(-v[r])*aa+(1-u[r]*v[r])*g[0],(-u[r])*w+g[1],C]
    Z=[aa,bb-ee,t[r]*cc+(t[r]-1)*ff]
    for l,P0 in zip((i,j,k),(X,Z,Y)):
        T[rot(l,r)]=[P0[(h-r)%3] for h in range(3)]
A=[]
for m in range(3):
 D={}
 for i,j in combinations(range(23),2):
    Q=[]
    for p,q in combinations(range(9),2):
        f=T[i][m][p]*T[j][m][q]-T[i][m][q]*T[j][m][p]
        if f:Q.append(f)
    G=list(groebner(Q,*W,domain='QQ'))
    if G==[1]:continue
    D[(i,j)]=G
 A.append(D)
 print('mode',m,'contacts',len(D),flush=True)
def det2(a,b,i,j):return a[i]*b[j]-a[j]*b[i]
def minors3(M):
    out=[]
    for S in combinations(range(9),3):
        q=M[list(S),:].det()
        if q:out.append(q)
    return out
z=symbols('z')
cnt=0;paired=[];degen=[];survivors=[]
for (i,j),G0 in A[0].items():
  for k in range(23):
    if k in (i,j):continue
    for g in (i,j):
        P0=tuple(sorted((g,k)))
        if P0 not in A[0]:continue
        L=list(groebner(G0+A[0][P0],*W,domain='QQ'))
        if L!=[1]:degen.append(dict(i=i,j=j,k=k,contact=list(map(str,L))))
    B=Matrix.hstack(T[i][1],T[j][1],T[k][1]);C=Matrix.hstack(T[i][2],T[j][2],T[k][2])
    G=groebner(G0+minors3(B)+minors3(C),*W,domain='QQ')
    cnt+=1
    if list(G)==[1]:continue
    E=dict(i=i,j=j,k=k,plane_conditions=list(map(str,G)))
    seen=set();found=None;n=0
    for h in range(9):
      ai=T[i][0][h];aj=T[j][0][h]
      if G.reduce(ai.expand())[1]==0:continue
      for p,q in combinations(range(9),2):
        DB=det2(*[B[:,r] for r in (0,1)],p,q)
        if G.reduce(DB.expand())[1]==0:continue
        u1=det2(*[B[:,r] for r in (2,1)],p,q);u2=det2(*[B[:,r] for r in (0,2)],p,q)
        for r,s in combinations(range(9),2):
          DC=det2(*[C[:,v0] for v0 in (0,1)],r,s)
          if G.reduce(DC.expand())[1]==0:continue
          v1=det2(*[C[:,q0] for q0 in (2,1)],r,s);v2=det2(*[C[:,q0] for q0 in (0,2)],r,s)
          f=G.reduce((ai*DB*DC*(aj*u1*v1+ai*u2*v2)).expand())[1]
          if f==0 or f in seen:continue
          seen.add(f);n+=1
          H=list(groebner(list(G)+[z*f-1],z,*W,domain='QQ'))
          if H!=[1]:
            found=dict(a_index=h,b_rows=[p,q],c_rows=[r,s],nonzero_poly=str(f),chart_ideal=list(map(str,H)))
            break
        if found:break
      if found:break
    E.update(charts=n,live=found)
    print(E,flush=True)
    paired.append(E)
    if found:survivors.append(E)
O=dict(candidate_count=cnt,same_mode_triples=degen,possible_plane_membership=paired,live=survivors)
Path(a.out).write_text(json.dumps(O,indent=2))
print('checked',cnt,'same mode triples',len(degen),'plane membership',len(paired),'live',len(survivors),flush=True)

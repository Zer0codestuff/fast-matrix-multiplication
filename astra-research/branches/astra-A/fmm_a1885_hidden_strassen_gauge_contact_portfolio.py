"""Finite projective-frame gauge portfolio for the hidden MM2 extraction."""
from fmm_a1884_hidden_mm2_exact_154_seeds import *
from fmm_a1245_portal_jet_rank_cleanup import shorten,pairtrim
import numpy as np,math
from fmm_a1237_portal_native_shears import ray

def sv(X):
 u=tuple(int(v)for v in X.ravel())
 s=next((x for x in u if x),0)
 if not s:return ()
 g=math.gcd(*map(abs,u))
 return tuple(q*(1 if s>0 else -1)//g for q in u)
def inverse(X):
 a,b,c,d=map(int,X.ravel());det=a*d-b*c
 assert abs(det)==1
 return np.array([[d,-b],[-c,a]],dtype=np.int64)*det
def main():
 S,I,_,_=frame();H=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 base=tensor(S);RES=[];V0=[]
 G=[np.array(x,dtype=np.int64).reshape(2,2)for x in it.product(range(-1,2),repeat=4)if next((a for a in x if a),0)==1 and abs(x[0]*x[3]-x[1]*x[2])==1]
 GI=list(map(inverse,G));n=len(G);ST=[tuple(np.array(x,dtype=np.int64).reshape(2,2)for x in T)for T in strassen()]
 A0={}
 for idx,j in it.product(range(n),repeat=2):
  A0[idx,j]=[[(G[idx].T@F[0]@GI[j].T),(G[idx].T@F[1]@GI[j].T),(GI[idx]@F[2]@G[j])]for F in ST]
 for k in range(3):
  F=[[S[k0]for k0 in J]for J in (H[k],H[k+3])];d0=[len(span(X[j]for U in F for X in U))for j in range(3)];A=[d0.index(k)for k in (8,6,4)]
  U,(E,N,ax)=materialize(F,A);old=set(H[k]+H[k+3]);outer=[V for i,V in enumerate(S)if i not in old];outside=outer+U[7:]
  O=[]
  for j,h in enumerate(ax):
   span0=pivots(E[j]);Y=co.defaultdict(list)
   for i,V in enumerate(outside):
    if residue(V[h],span0):continue
    w=coordinate_target(E[j],V[h]);v0=list(w.values());L=math.lcm(*(x.denominator for x in v0))
    M=np.array([int(L*w.get(i,0))for i in range(4)],dtype=np.int64)
    Y[sv(M)].append(i)
   O.append(Y)
  C=[]
  for p,q,r in it.product(range(n),repeat=3):
   matrices=[(U[0],V[1],W[2])for U,V,W in zip(A0[p,q],A0[q,r],A0[p,r])]
   L=tuple((d,i,tuple(O[d][s]))for i,X in enumerate(matrices)for d in range(3)if (s:=sv(X[d]))in O[d])
   score=(sum(x<143 for d,i,J in L for x in J),len(L),sum(sum(abs(int(z))for z in U.ravel()) for X in matrices for U in X))
   if L:C.append(((-score[0],-score[1],score[2]),L,(p,q,r),matrices))
  C.sort(key=lambda t:t[:3]);seen=set();R=[]
  for cost,L,P,Mat in C:
   if L in seen:continue
   seen.add(L)
   II=[ax.index(j)for j in range(3)]
   U0=[[v(E[d],F[d].ravel())for d in range(3)]for F in Mat]
   U1=[[F[i]for i in II]for F in U0]
   assert tensor(U1)==tensor(U[:7])
   T=outer+U1+U[7:];J=pairtrim(T);cl=len(J)
   assert tensor(J)==base
   seq=len(R)
   file=f'FMM-A1885-hidden-mm2-gauge-block{k}-seed{seq}-r{cl}.json'
   assert m.brent(J)==36**3
   m.dump_tape(file,J,dict(block=k,contacts=L,frames=[G[j].tolist()for j in P]))
   R.append(dict(file=file,counts=cost,contacts=L))
   if seq>=11:break
  print(k,'gauge frames',n,'distinct sampled contact patterns',len(R),'top',R[0]['counts'],'ranks',[int(x['file'].split('-r')[-1][:-5])for x in R],flush=True)
  RES.append(dict(block=k,gauges=n,pilots=R,total_pencils=len(C)))
 with open('FMM-A1885-hidden-strassen-gauge-contact-portfolio-result.json','x')as file:json.dump(RES,file,indent=2)
if __name__=='__main__':main()

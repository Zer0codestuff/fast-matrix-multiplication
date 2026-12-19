"""Generate explicitly signed rank63/65 bridge seeds over Z for the aligned exact macro."""
from pathlib import Path
from itertools import product
import argparse,json,collections,random
import sympy as sp
from fmm_a507_integer_macro_linear_lift_independent import expand

def ix(x):return [i for i in range(x.bit_length())if x>>i&1]
def vec(x,n):return [int(j in ix(x))for j in range(n)]
def sx(a,b):return [x+y for x,y in zip(a,b)]
def sc(a,v):return [a*x for x in v]
def zero(n):return [0]*n

def vblock(b,x):return x*(3) if b==3 else zero(9*b)+x+zero(27-9*b-9)
def ublock(b,x):return zero(6*b)+x+zero(24-6*b-6)

def native_exact(Z,L):
 J=json.loads(L.read_bytes());T=json.loads(Path(J['base']).read_bytes());D=[sp.Matrix.hstack(*(sp.Matrix(list(map(sp.Rational,z)))for z in B))for B in J['global_lift']];
 Q=[]
 for b,q in enumerate(Z['cores']):
  I=q['slots'];R=[]
  for axis,k in enumerate('wvu'):
   B=D[axis][:,6*b:6*b+6]if axis!=1 else D[axis][:,9*b:9*b+9]if b<3 else sum([D[axis][:,9*j:9*j+9]for j in range(3)],sp.zeros(D[axis].rows,9));
   S=sp.Matrix.hstack(*(sp.Matrix(T[k][i])for i in I));ix0=B.T.rref()[1];C=B[ix0,:].inv()*S[ix0,:];assert B*C==S and all(x.q==1 for x in C);R.append([list(map(int,C[:,i]))for i in range(C.cols)])
  Q.append(list(zip(*R)))
 return Q

def norm(T):
 S=[]
 for u,v,w in T:
  s=1 if next(x for x in v if x)>0 else -1;S.append((u,sc(s,v),sc(s,w)))
 return S

def main():
 p=argparse.ArgumentParser();p.add_argument('core',type=Path);p.add_argument('escape',type=Path);p.add_argument('--lift',type=Path,required=True);p.add_argument('out',type=Path);p.add_argument('--samples',type=int,default=128);a=p.parse_args();d=json.loads(a.core.read_bytes());T0=native_exact(d,a.lift);v=json.loads(a.escape.read_bytes());Q=[(u,[z[3*j+i]for i,j in product(range(3),range(3))],[w[3*k+j]for j,k in product(range(3),range(2))])for u,w,z in zip(v['u'],v['v'],v['w'])];assert all(expand(T)==expand(Q)for T in T0);T0,Q=[norm(T)for T in T0],norm(Q);B=[];rr=random.Random(508);E=expand([(ublock(i,u),vblock(i,v),ublock(i,w))for i in range(4)for u,v,w in Q]);
 for s in range(a.samples):
  mask=s%16;C=[Q if mask>>i&1 else T0[i] for i in range(4)];A=[{tuple(v):(u,w)for u,v,w in U}for U in C];H=set.intersection(*(set(z)for z in A));
  if not H:continue
  x=list(rr.choice(sorted(H)));F=[(ublock(i,u),vblock(i,v),ublock(i,w))for i in range(4)for u,v,w in C[i]];assert expand(F)==E
  if s%8!=0:
   i,j=rr.sample(range(4),2);u,w=A[i][tuple(x)];p,q=A[j][tuple(x)];f=list(rr.choice(sorted({tuple(z[2])for z in C[i]}-{tuple(w),tuple(sc(-1,w))})));g=list(rr.choice(sorted({tuple(z[0])for z in C[j]}-{tuple(p),tuple(sc(-1,p))})));ui,wi,fi=ublock(i,u),ublock(i,w),ublock(i,f);uj,wj,gj=ublock(j,p),ublock(j,q),ublock(j,g);aa,bb=vblock(i,x),vblock(j,x);
   S=[(sx(ui,gj),aa,sx(sx(wi,fi),wj)),(sx(ui,sx(uj,gj)),bb,sx(fi,wj)),(sx(ui,gj),sc(-1,sx(aa,bb)),sx(fi,wj)),(gj,sc(-1,aa),wi),(uj,sc(-1,bb),fi)];K=[(ui,aa,wi),(uj,bb,wj)];Y=[z for z in F if z not in K]+S;assert len(Y)==63;
  else:
   ed=[(0,3),(1,3),(2,3)]if s%16==0 else [(0,1),(1,2),(2,3)];S=[];K=[];mp=[1,1,1,-1];
   for e,(i,j) in enumerate(ed):
    n={i};
    for _ in range(3):
     for m,(v,w) in enumerate(ed):
      if m!=e and (v in n or w in n):n.update((v,w))
    a0=zero(27)
    for i0 in n:a0=sx(a0,sc(mp[i0],vblock(i0,x)))
    u,w=A[i][tuple(x)];p,q=A[j][tuple(x)];ui,wi=ublock(i,u),ublock(i,w);uj,wj=ublock(j,p),ublock(j,q);zi,zj=sc(mp[i],wi),sc(-mp[j],wj);S+=[(sx(ui,uj),a0,sx(zi,zj)),(ui,sc(-1,a0),zj),(uj,sc(-1,a0),zi)];
    for z in [(ui,vblock(i,x),wi),(uj,vblock(j,x),wj)]:
     if z not in K:K.append(z)
   assert len(K)==4;Y=[z for z in F if z not in K]+S;assert len(Y)==65
  assert is_active(Y) and expand(Y)==E;B.append(dict(mask=mask,rank=len(Y),seed=Y))
 print(collections.Counter(z['rank']for z in B),flush=True);
 with a.out.open('x')as f:json.dump(dict(core=str(a.core),escape=str(a.escape),native_local=T0,escape_local=Q,integer_macro=F,verified_seeds=B,scope='Strict local recipe and alternate independently verify standard 3×2×3 compact tensor. Every gadget is exactly signed and all seed coefficients expanded over integers before any search.'),f,separators=(',',':'));f.write('\n')

def is_active(Y):return all(all(any(r)for r in z)for z in Y)
if __name__=='__main__':main()

"""True mixed rank+3 dependent bridge seeds, and rank+5 independent four-core tree seeds."""
from pathlib import Path
from itertools import product
import argparse,json,random
from fmm_a477_coupled_macro_ordinary_and_exterior_bounds import rank,ix

def xor(xs):
 r=0
 for x in xs:r^=x
 return r

def coeff(T,a,b,c):
 H=[0]*c
 for u,v,w in T:
  d=sum(v<<(b*i)for i in ix(u))
  for j in ix(w):H[j]^=d
 return H

def V(i,x):return x<<(9*i)if i<3 else x|(x<<9)|(x<<18)

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('local_search',type=Path);p.add_argument('out',type=Path);p.add_argument('--samples',type=int,default=128);a=p.parse_args();T=[tuple(z)for z in json.loads(a.source.read_bytes())['cores'][3]['canonical_slots']];D=a.local_search.read_text().splitlines();i=D.index('ALTERNATIVE 15');Q=[tuple(map(int,l.split()))for l in D[i+1:i+16]];assert len(set(Q))==15 and set(T)!=set(Q);assert coeff(T,6,9,6)==coeff(Q,6,9,6);
 orig=[(u<<(6*p),V(p,v),w<<(6*p))for p in range(4)for u,v,w in T];E=coeff(orig,24,27,24);R=[];rr=random.Random(492);counts={};
 for l in range(a.samples):
  mode=l%4;C=[Q if ((mode>>i)&1) else T for i in [0,1,1,0]];A=[{v:(u,w)for u,v,w in z}for z in C];H=set.intersection(*(set(z)for z in A));x=rr.choice(sorted(H));F=[(u<<(6*p),V(p,v),w<<(6*p))for p in range(4)for u,v,w in C[p]];assert coeff(F,24,27,24)==E
  if l%8!=0:
   i,j=rr.sample(range(4),2);u,w=A[i][x];p,q=A[j][x];f=rr.choice(sorted({z[2]for z in C[i]}-{w}));g=rr.choice(sorted({z[0]for z in C[j]}-{p}));ui,wi,fi=u<<(6*i),w<<(6*i),f<<(6*i);uj,wj,gj=p<<(6*j),q<<(6*j),g<<(6*j);aa,bb=V(i,x),V(j,x);
   S=[(ui^gj,aa,wi^fi^wj),(ui^uj^gj,bb,fi^wj),(ui^gj,aa^bb,fi^wj),(gj,aa,wi),(uj,bb,fi)];K={(ui,aa,wi),(uj,bb,wj)};Y=[z for z in F if z not in K]+S;assert len(Y)==63;
   R.append(dict(kind='dependent-rank63',mode=mode,directions=[i,j],x=x,seed=Y,metadata=[f,g]));
  else:
   ed=[(0,3),(1,3),(2,3)]if l%16==0 else [(0,1),(1,2),(2,3)];S=[];K=set();
   for e,(i,j) in enumerate(ed):
    n={i};
    for _ in range(3):
     for m,(v,w) in enumerate(ed):
      if m!=e and (v in n or w in n):n.update((v,w))
    a0=xor(V(i0,x)for i0 in n);u,w=A[i][x];p,q=A[j][x];ui,wi=u<<(6*i),w<<(6*i);uj,wj=p<<(6*j),q<<(6*j);S.extend([(ui^uj,a0,wi^wj),(ui,a0,wj),(uj,a0,wi)]);K.update([(ui,V(i,x),wi),(uj,V(j,x),wj)]);
   assert len(K)==4;Y=[z for z in F if z not in K]+S;assert len(Y)==65;
   R.append(dict(kind='independent-rank65',mode=mode,directions=ed,x=x,seed=Y));
  assert all(u and v and w for u,v,w in Y) and coeff(Y,24,27,24)==E
  counts[R[-1]['kind']]=counts.get(R[-1]['kind'],0)+1
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),local_alt=Q,local_overlap=len(set(T)&set(Q)),counts=counts,seeds=R,scope='Every seed independently expanded against the raw same 24×27×24 tensor. Dependent three-bridge gadget already cancels one cross direction algebraically, with two corrective products left. Exact mixed starting points, no rank saving asserted.'),f,separators=(',',':'));f.write('\n')
 print(counts,'exact local alternate changed',15-len(set(T)&set(Q)),flush=True)
if __name__=='__main__':main()

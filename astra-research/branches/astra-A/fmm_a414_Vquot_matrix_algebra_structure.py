"""Recognize an exact duplicated matrix algebra inside the V-quotient slice space."""
from pathlib import Path
from collections import defaultdict,Counter
import argparse,json,time
from fmm_a384_dyad_dictionary_bruteforce_audit import pos,add,in_span

def xor(X):
 r=0
 for x in X:r^=x
 return r

def rows(x,m,n):return [(x>>(n*i))&((1<<n)-1)for i in range(m)]
def cols(x,m,n):return [sum(((x>>(n*i+j))&1)<<i for i in range(m))for j in range(n)]
def basis(L):
 B={}
 for x in L:add(B,x,0)
 R={}
 for j in sorted(B,reverse=True):R[j]=B[j][0]^xor(w for k,w in R.items() if (B[j][0]>>k)&1)
 return tuple(R.values())
def span(B):
 R=[0]
 for x in B:R += [x^y for y in R]
 return R

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);a=p.parse_args();start=time.monotonic();z=list(map(int,a.source.read_text().split()));m,n,r,k=z[:4];S=z[4:];assert (m,n,r,k)in {(7,8,12,0),(6,8,12,0)}
 M=span(S);C={x:basis(cols(x,m,n))for x in M};R={x:basis(rows(x,m,n))for x in M};O=basis([x for x in M if len(C[x])==1]);assert len(O)==3
 OS=span(O);O_C=basis(y for x in O for y in C[x]);O_R=basis(y for x in O for y in R[x]);D={}
 for x in M:
  if len(C[x])==6:D[C[x],R[x]]=x
 P=[];hist=Counter()
 for (c,b),x in D.items():
  U=set(span(c));W=set(span(b));Q=[y for y in M if all(z in U for z in C[y]) and all(z in W for z in R[y])];r0=len(Q).bit_length()-1;assert len(Q)==1<<r0
  hist[(r0,sum(o in Q for o in OS))]+=1
  if r0<8:continue
  # Compact the two subspaces into an explicitly invertible 6 by 6 slice.
  cu={v:i for i,v in enumerate(span(c))};cv={v:i for i,v in enumerate(span(b))};
  def coord(x):
   X=cols(x,m,n);C0=[cu[y]for y in X];rr=[sum(((C0[j]>>i)&1)<<j for j in range(n))for i in range(6)];
   return sum(cv[y]<<(i*6)for i,y in enumerate(rr))
  q0=coord(x);d0=list(map(coord,Q));
  def mul(x,y):
   c0=rows(y,6,6);return sum(xor(c0[k]for k in pos(w))<<(6*i)for i,w in enumerate(rows(x,6,6)))
  X={v:w for w in range(64)for v in [xor(rows(q0,6,6)[k]for k in pos(w))]};assert len(X)==64
  inv=sum(X[1<<i]<<(6*i)for i in range(6));G={mul(y,inv)for y in d0};E=basis(G);closed=all(mul(g,h) in G for g in E for h in E);I=sum(1<<(i*6+i)for i in range(6));assert I in G
  ids=[g for g in G if g and g==mul(g,g) and len(basis(rows(g,6,6)))==2];central=[g for g in G if all(mul(g,h)==mul(h,g)for h in E)]
  ortho=None
  for e in ids:
   for f in ids:
    if mul(e,f)==mul(f,e)==0 and (g:=I^e^f) in ids:ortho=[e,f,g];break
   if ortho:break
  P.append(dict(ucols=c,wrows=b,slice_count=len(Q),intersection_with_zero=sum(o in Q for o in OS),ambient_slice_basis=list(map(hex,basis(Q))),identity_matrix_slice=hex(x),six_dyad_matrix=hex(q0),algebra_closed=closed,algebra_center=len(central),rank_two_idempotents=len(ids),ortho_idempotents=None if ortho is None else list(map(hex,ortho))))
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),ordinary_rank_histogram=dict(Counter(len(R[x])for x in M)),coset_candidates=len(D),intersections=[(i,j,k)for (i,j),k in sorted(hist.items())],all_rankone_U_span=O_C,all_rankone_W_span=O_R,all_rankone_basis=list(map(hex,O)),max_core_cases=P,elapsed=time.monotonic()-start,scope='Exhaust all row/col support pairs arising from rank-six slices. Identify actual intersections with S, and independently normalize the resulting 6×6 slices by the invertible member before testing multiplication closure and rank-two orthogonal idempotents. Structure recognition does not itself establish a rank lower bound.'),f,indent=2);f.write('\n')
 print(dict(pair_supports=len(D),intersections=hist,Uo=O_C,Wo=O_R,large=len(P),algebras=sum(x['algebra_closed']for x in P),elapsed=time.monotonic()-start),flush=True)
if __name__=='__main__':main()

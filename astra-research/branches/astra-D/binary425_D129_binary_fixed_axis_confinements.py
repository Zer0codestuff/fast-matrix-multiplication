"""Matrix multiplication contraction bounds and exact tight-slice confinements over F2."""
from pathlib import Path
from collections import Counter
import itertools,json,sys,math
from fractions import Fraction
from binary425_D109_single_axis_tangent import D,bits,calc,target,solve_lin
from binary425_D110_mixed_slot_screen import insert,rem
def bases(L):
 P={}
 for x in L:insert(P,x)
 return list(P.values())
def common(A,B):
 C=[rem(lookup(B),x) for x in A]
 _,N,_=solve_lin(C,0)
 return [xor(A[j]for j in bits(v))for v in N]
def xor(V):
 t=0
 for v in V:t^=v
 return t
def lookup(A):
 B={}
 for v in A:insert(B,v)
 return B
def directions(M):
 return [sum(int(x)<<(i)for i,x in enumerate(v))for v in M]
def lifts_to_original(d):
 def p(x,m,n):return sum(((x>>(i*n+j))&1)<<(j*m+i)for i in range(m)for j in range(n))
 return [(p(u,4,2),p(w,5,4),p(v,2,5))for u,v,w in d]
def original_target():
 return [(i*4+j,j*5+k,k*2+i) for i in range(2) for j in range(4) for k in range(5)]
DIM=[8,20,10];X=original_target()
def constraints(a):
 b,c=[i for i in range(3)if i!=a];V=[0]*DIM[a];M=[]
 for i in range(DIM[a]):
  R=[0]*DIM[b]
  for e in X:
   if e[a]==i:R[e[b]]^=1<<e[c]
  M.append(R)
 for m in range(1,1<<DIM[a]):
  R=[0]*DIM[b]
  for i in bits(m):R=[u^v for u,v in zip(R,M[i])]
  B=bases(R);C=bases(sum(((u>>j)&1)<<i for i,u in enumerate(R))for j in range(DIM[c]))
  assert len(B)==len(C)
  yield m,C,B
def normalize(v):
 q=[Fraction(x)for x in v];den=math.lcm(*(x.denominator for x in q));u=[int(x*den)for x in q];g=math.gcd(*u);assert g
 return sum(((x//g)&1)<<j for j,x in enumerate(u))
def poly(z,t):
 h=Fraction(0)
 for x in reversed(z):h=h*t+x
 return h
def curate():
 R=json.loads(Path('binary425-D124-three-curves-exact-Q.json').read_bytes())['curves']
 for r in R:
  for t in (0,1,-1,2,-2,Fraction(1,2),Fraction(-1,2),3,Fraction(1,3),Fraction(-1,3)):
   U=[]
   for P,Q in r['factors']:
    q=poly(Q,t)
    if not q:break
    U.append(poly(P,t)/q/2)
   else:
    if len(U)==1216:
     V=[]
     for j in range(32):
      row=[];a=j*38
      for d in DIM:
       v=U[a:a+d];a+=d
       if not any(v):break
       row.append(normalize(v))
      else:V.append(row)
     if len(V)==32:yield f"AE-curve{r['direction']}@{t}",V
 J=json.loads(Path('binary425-D108-input-bits.json').read_bytes())['pool']
 for k,row in enumerate(J):
  T=lifts_to_original(row['terms'])
  for kill in range(33):yield f'binary-{k}-drop{kill}',T[:kill]+T[kill+1:]
def audit(T,a,S,constrain=True):
 W=[x[a]for x in T];r=len(W);assert all(W)
 b,c=[i for i in range(3)if i!=a]
 L=[[[1<<i for i in range(DIM[d])]for _ in range(r)]for d in(b,c)]
 masks=[];neg=[];margin=10**9
 for h,C,B in S:
   active=[j for j,w in enumerate(W)if (h&w).bit_count()%2]
   e=len(active)-len(C);margin=min(margin,e)
   if e<0:
    neg.append((h,e));continue
   if e==0:masks.append((active,C,B))
 if neg:return {'min_slack':margin,'bad':len(neg),'first_bad':neg[:3]}
 if constrain:
   for A,C,B in masks:
    for j in A:
     L[0][j]=common(L[0][j],C);L[1][j]=common(L[1][j],B)
     if not all(G[j]for G in L):
      return {'min_slack':margin,'tight':len(masks),'zero_necessarily':j}
   if any(len({x[a]for x in T})<DIM[a]for k in [0]):
    pass
 return {'min_slack':margin,'tight':len(masks),'possible_factor_dimensions':[dict(Counter(map(len,G)))for G in L],'confinements':L}
def main():
 P=Path('binary425-D129-fixed-axis-curated-results.json')
 R=[];modes=[0,2] if len(sys.argv)==1 else list(map(int,sys.argv[1:]))
 Z={i:list(constraints(i))for i in modes}
 for name,T in curate():
    for a,S in Z.items():
     h=audit(T,a,S)
     h.update({'source':name,'fixed_axis':a,'direction':[t[a]for t in T]})
     R.append(h)
     if 'confinements'in h:print(name,a,{k:v for k,v in h.items()if k not in ('direction','confinements')},flush=True)
 P.write_text(json.dumps({'shape':[2,4,5],'results':R},separators=(',',':'))+'\n')
 print(Counter('bad'if 'bad'in r else 'zero'if 'zero_necessarily'in r else 'survives'for r in R))
if __name__=='__main__':main()

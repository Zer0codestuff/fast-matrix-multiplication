"""Exact principal parts and denominator-9 circuit structure in the 313 Q certificate."""
from fmm_a26_integral_smith_basis import *
from itertools import product

def flat(t,sh):
  aa,bb,cc=[[(j,x) for j,x in enumerate(v) if x] for v in t]
  return {(i*sh[1]+j)*sh[2]+k:a*b*c for (i,a),(j,b),(k,c) in product(aa,bb,cc)}

def addmap(A,B,c,p=None):
  for i,v in B.items():
    t=A.get(i,0)+c*v
    if p:t%=p
    if t:A[i]=t
    elif i in A:del A[i]

def deps3(xs):
  G={};ret=[]
  for j,x in enumerate(xs):
    z={i:v%3 for i,v in x.items() if v%3};y={j:1}
    for i,(w,u) in G.items():
       if i in z:
         a=z[i];addmap(z,w,-a,3);addmap(y,u,-a,3)
    if not z:ret.append(y);continue
    i=min(z);a=pow(z[i],-1,3)
    G[i]=({j:v*a%3 for j,v in z.items()},{j:v*a%3 for j,v in y.items()})
  return ret

def modeclasses(Y,ids):
   R=[]
   for k in range(3):
     H=defaultdict(list)
     for i,t in zip(ids,Y):
        v=[x%3 for x in t[k]];u=next((x for x in v if x),None)
        assert u
        g=tuple(x*pow(u,-1,3)%3 for x in v);H[g].append(i)
     R.append(sorted(H.values()))
   return R

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
  (m,n,p0),T=data(a.input);dims=(m*n,n*p0,p0*m)
  Y=[];W=[];I0=[];I1=[]
  for i,t in enumerate(T):
     q=list(map(primitive,t));y=tuple(x[0] for x in q);v=q[0][1]*q[1][1]*q[2][1]
     Y.append(y);W.append(v)
     if v.denominator==9:I0.append(i)
     if v.denominator==3:I1.append(i)
     assert v.denominator in (1,3,9)
  S0={};S1={}
  for i in I0:addmap(S0,flat(Y[i],dims),int(9*W[i]))
  assert all(t%3==0 for t in S0.values())
  S={i:t//3 for i,t in S0.items()}
  for i in I1:addmap(S1,flat(Y[i],dims),int(3*W[i]))
  Z=dict(S)
  addmap(Z,S1,1)
  assert all(t%3==0 for t in Z.values())
  K=deps3([flat(Y[i],dims) for i in I0])
  sol={}
  for c in product(range(3),repeat=len(K)):
    r={}
    for u,v in zip(c,K):addmap(r,v,u,3)
    if not r:continue
    h=pow(r[min(r)],-1,3);z=tuple(sorted((I0[i],t*h%3) for i,t in r.items()))
    sol[z]={j for j,t in z}
  circuits=[r for r in sorted(sol) if not any(w<sol[r] for w in sol.values())]
  report=dict(format=[m,n,p0],rank=len(T),pole2_terms=I0,pole1_terms=I1,pole2_relation_dim=len(K),
    circuits=circuits,pole2_mod3_groups=modeclasses([Y[i] for i in I0],I0),
    pole1_carry_nonzero=sum(x%3!=0 for x in S.values()),
    final_carry_nonzero=sum(x!=0 for x in Z.values()))
  with a.out.open('x') as q:json.dump(report,q,indent=2);q.write('\n')
  print(report)
if __name__=='__main__':main()

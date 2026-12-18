"""Optimal corank-one same-format restriction by complementary annihilator and projection."""
from fmm_a34_force_smith_contact import *
import sys
def matrix(v,m,n):
    return [list(v[i*n:(i+1)*n]) for i in range(m)]
def outer_dir(M):
    q=next((x for x in M if any(x)),None)
    if q is None:return None
    d=primitive(q)[0];j=next(i for i,x in enumerate(d) if x)
    if all(all(a*d[j]==z*d[i] for i,a in enumerate(r)) for r in M for z in [r[j]]):return d
    return None
def co(U,V):
    return sum(a*b for a,b in zip(U,V))
def dual(v):
    R=complete_unit(v,len(v)-1)
    return tuple(invint(R)[-1])
def opt(T,sh,k,integral):
    n=sh[k];a,b=(k+1)%3,(k+2)%3
    L=defaultdict(set);R=defaultdict(set)
    for i,t in enumerate(T):
       x=outer_dir(zip(*matrix(t[k],sh[k],sh[a])))
       y=outer_dir(matrix(t[b],sh[b],sh[k]))
       if x:L[x].add(i)
       if y:R[y].add(i)
    for u in list(L):R.setdefault(dual(u),set())
    for v in list(R):L.setdefault(dual(v),set())
    P=max((len(A|B),len(A),len(B),u,v,tuple(sorted(A|B))) for u,A in L.items() for v,B in R.items()
          if (abs(co(u,v))==1 if integral else co(u,v)!=0))
    return P,len(L),len(R)
def cut(T,sh,k,u,v):
    a,b=(k+1)%3,(k+2)%3
    d=sh[k];J=complete_unit(v,d-1);c=co(u,v)
    for j in range(d-1):
       λ=F(co(u,[r[j] for r in J]),c)
       for i,r in enumerate(J):r[j]-=λ*v[i]
    S=matinv([list(map(F,r)) for r in J]);L=[r[:-1] for r in J];K=S[:-1]
    assert mm(K,L)==eye(d-1)
    R=[]
    for t in T:
       X=list(t);Pla=matrix(X[k],sh[k],sh[a]);Plb=matrix(X[b],sh[b],sh[k])
       X[k]=tuple(x for r in mm(list(map(list,zip(*L))),Pla) for x in r)
       X[b]=tuple(x for r in mm(Plb,list(map(list,zip(*K)))) for x in r)
       if all(any(v) for v in X):R.append(tuple(X))
    sh0=list(sh);sh0[k]-=1
    return sh0,R
def merge(T):
    T=list(T)
    while True:
       change=False
       for k in range(3):
          i,j=(k+1)%3,(k+2)%3;R=defaultdict(list)
          for n,t in enumerate(T):
             a,b=primitive(t[i]),primitive(t[j]);R[a[0],b[0]].append((n,a[1]*b[1]))
          hit=False
          for (a,b),rows in R.items():
             if len(rows)<2:continue
             X=[F(0)]*len(T[0][k]);ids={p for p,c in rows}
             for p,c in rows:X=add(X,T[p][k],b=c)
             V=[None]*3;V[k]=tuple(X);V[i]=tuple(map(F,a));V[j]=tuple(map(F,b))
             T=[q for i0,q in enumerate(T) if i0 not in ids]+([tuple(V)] if any(X) else [])
             change=True;hit=True;break
          if hit:break
       if not change:return T
def main():
  import argparse
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('output',type=Path);p.add_argument('--integral',action='store_true')
  a=p.parse_args();sh,T=data(a.input);O=[]
  for k in range(3):
      (n,n1,n2,u,v,ids),L,R=opt(T,sh,k,a.integral)
      D,V=cut(T,sh,k,u,v);assert len(V)==len(T)-n
      V=merge(V)
      if a.integral:assert all(x.denominator==1 for t in V for w in t for x in w)
      Q=dict(axis=k,shape=D,vanished=n,left=n1,right=n2,
          complementary_pairing=int(co(u,v)),annihilator=list(u),kernel=list(v),old_slots=ids,
          dual_pairs=[L,R],after_merge=len(V))
      f=a.output.with_name(a.output.stem+f'-axis{k}-scheme.json');render(D,V,f);Q['scheme']=str(f)
      print(Q,flush=True);O.append(Q)
  with a.output.open('x') as q:json.dump(dict(source_format=sh,source_rank=len(T),results=O,
      scope='Exact corank-one restriction of this fixed scheme, optimizing pairs of vanished slots before any rebase. Integral option restricts pairing to +/-1.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()

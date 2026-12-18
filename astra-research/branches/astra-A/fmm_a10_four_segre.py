"""Enumerate all four-term supports permitting a nontrivial rank-one point and construct samples."""
from fmm_a09_segre_triples import *
from fmm_a08_two_flip_certificate import tensor
from fmm_a04_bfs import facts,key
from itertools import product,combinations

def four_support(T,i):
    D=targets(T);S=D[i];H=fast_coords(S);b={};kinds=Counter()
    for x,y in combinations(range(len(S)),2):
      h=lin_key(H[x],H[y])
      if h in b:b[h].update((x,y))
      else:b[h]={x,y}
    ret=set()
    for _,_,g,_ in S:
      if len(g)>=4:ret.update(combinations(g,4))
    for (a0,_,g,_),(a1,_,h,_) in combinations(S,2):
      if len(g)+len(h)<4:continue
      for n in range(1,4):
        if len(g)<n or len(h)<4-n:continue
        for u,v in product(combinations(g,n),combinations(h,4-n)):
          ret.add(tuple(sorted(u+v)))
    for g in b.values():
      if len(g)<3:continue
      for c0 in (3,4):
        for dirs in combinations(sorted(g),c0):
          W=[S[x] for x in dirs]
          if len(model([t[1] for t in W],True))<c0-2:continue
          if len(model([t[0] for t in W]))!=c0-2:continue
          if c0==4:
            for z in product(*(a[2] for a in W)):ret.add(tuple(sorted(z)))
          else:
            for q,v in enumerate(W):
              G=[t[2] for j,t in enumerate(W) if j!=q]
              for x,y,z in product(combinations(v[2],2),*G):ret.add(tuple(sorted(x+(y,z))))
    return ret

def abrank(B):
    K=model(B)
    return len(B)-len(K),K

def coeff2(u,v,w):
    i=next(i for i,v0 in enumerate(u) if v0)
    j=next(j for j in range(len(u)) if u[i]*v[j]!=u[j]*v[i])
    D=u[i]*v[j]-u[j]*v[i]
    a=(w[i]*v[j]-w[j]*v[i])/D
    b=(u[i]*w[j]-u[j]*w[i])/D
    assert add(u,v,a,b)==w
    return (a,b)

def ij_basis(B):
   for i,j in combinations(range(len(B)),2):
      if not model([B[i],B[j]],False,False):return B[i],B[j]
   raise RuntimeError('No two-dimensional basis')

def fact(z,nb,nc):
    j=min(z);r,s=divmod(j,nc)
    a=tuple(z.get(x*nc+s,F(0)) for x in range(nb))
    b=tuple(z.get(r*nc+y,F(0))/a[r] for y in range(nc))
    return (a,b) if tensor(a,b)==z else None

def rank1_point(B,C,g):
    z={}
    for x,u,v in zip(g,B,C):
       for j,w in tensor(u,v).items():z[j]=z.get(j,0)+x*w
    return fact({i:x for i,x in z.items() if x},len(B[0]),len(C[0]))

def all_coeffs(B,C):
    rb,X=abrank(B);rc,Y=abrank(C)
    assert rb in (2,3) and rc in (2,3) and rb+rc<=5
    T0=list(map(F,[0,1,-1,2,-2,3,-3]))+[F(1,2),F(-1,2)]
    if rb==rc==2:
       a,b=ij_basis(B);c,d=ij_basis(C)
       E=[tuple(z*y for z in coeff2(a,b,x) for y in coeff2(c,d,v)) for x,v in zip(B,C)]
       for u,v in product(T0,T0):
          M=(F(1),u,v,u*v)
          R=model(E+[sc(M,-1)]);assert len(R)==1
          r=R[0];assert r[-1]; g=tuple(x/r[-1] for x in r[:-1])
          if all(g):yield g
    else:
       if rc==2:B,C=C,B;X,Y=Y,X
       assert len(Y)==1
       r=Y[0];a,b=ij_basis(B);h=[coeff2(a,b,v) for v in B]
       for u in [(F(0),F(1)),*[(F(1),v) for v in T0],*[(-q,p) for p,q in h]]:
          w=[ip(u,x) for x in h]
          if any(bool(x)!=bool(y) for x,y in zip(w,r)):continue
          zero=[i for i,x in enumerate(w) if not x]
          for free in product([F(1),F(-1),F(2),F(-2)],repeat=len(zero)):
             f=dict(zip(zero,free))
             yield tuple(x/y if y else f[i] for i,(x,y) in enumerate(zip(r,w)))

def switch(T,k,s,g,p,v0,v1):
    i,j=(k+1)%3,(k+2)%3;Z=list(T);h=T[s[p]][k]
    for x,r in enumerate(s):
       t=list(Z[r])
       if x==p:t[k],t[i],t[j]=sc(h,1/g[p]),v0,v1
       else:t[k]=add(t[k],h,b=-g[x]/g[p])
       Z[r]=tuple(t)
    return Z

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('output',type=Path)
  p.add_argument('--neighbors',type=Path);p.add_argument('--seconds',type=int,default=90);a=p.parse_args()
  start=time.monotonic();shape,T=data(a.input);D=[four_support(T,i) for i in range(3)];R=[];output=[]
  for k in range(3):
    i,j=(k+1)%3,(k+2)%3
    Af=[[tuple(map(calc_mod,t[v])) for t in T] for v in (i,j)]
    C=Counter(supports_on_either_line=len(D[i]|D[j]))
    for s in sorted(D[i]|D[j]):
      if time.monotonic()-start>a.seconds:raise TimeoutError
      r2,r3=(4-len(model([F0[z] for z in s],True)) for F0 in Af)
      if r2+r3>5:continue
      B=[T[r][i] for r in s];J=[T[r][j] for r in s]
      rb,_=abrank(B);rc,_=abrank(J)
      if not (rb>=2 and rc>=2 and rb+rc<=5):continue
      C[f'exact_support_ranks_{rb}_{rc}']+=1
      gg=sorted(set(all_coeffs(B,J)))
      if not gg:continue
      info=dict(mode=k,ids=s,ranks=[rb,rc],samples=len(gg));R.append(info)
      for g in gg:
        F0=rank1_point(B,J,g)
        assert F0,'invalid constructed rank one'
        for t in range(4):
          Z=switch(T,k,s,g,t,*F0)
          if any(not any(v) for r in Z for v in r):
            V=[r for r in Z if all(any(v) for v in r)]
            return save(shape,V,T,a.output,dict(**info,pivot=t,coordinates=[str(x) for x in g]),dict(C))
          H=facts(Z,s)
          if H:return save(shape,H,T,a.output,dict(**info,pivot=t,coordinates=[str(x) for x in g]),dict(C))
          output.append((Z,info,[str(x) for x in g],t))
          C['tested_replacements']+=1
    print(k,C,flush=True)
  den=[]
  if a.neighbors:
    a.neighbors.mkdir(exist_ok=True)
    S=set()
    for Z,I,g,t in output:
       h=key(Z)
       if h in S:continue
       S.add(h)
       if len(S)>256:break
       dest=a.neighbors/f'neighbor-{len(S):03}.json'
       render(shape,Z,dest)
       den.append(dict(file=dest.name,**I,coordinates=g,pivot=t))
  rep=dict(format=shape,old_rank=len(T),new_rank=None,supports=R,neighbors=den,
    coverage='All four-term supports with both projective dimensions >=2 and sum <=5; explicit but finite rational samples; no completeness claim about parameters.')
  with a.output.open('x') as q:json.dump(rep,q,indent=2);q.write('\n')
  print('supports with generic or special sampled configurations',len(R),'candidate neighbors',len(den),flush=True)
if __name__=='__main__':main()

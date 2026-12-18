"""Rebase disjoint rank-t fixed-factor groups to Smith decompositions over Z[1/3]."""
from fmm_a25_prime_integrality import *
from fmm_a03_targeted_flips import render

def eye(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def smith(S):
    A=[list(x) for x in S];m,n=len(A),len(A[0])
    L,R=eye(m),eye(n)
    def swaprow(i,j):
      A[i],A[j]=A[j],A[i]
      for r in range(m):L[r][i],L[r][j]=L[r][j],L[r][i]
    def swapcol(i,j):
      for r in range(m):A[r][i],A[r][j]=A[r][j],A[r][i]
      R[i],R[j]=R[j],R[i]
    def row(i,j,x): # E=I+x e_i e_j^T, so update L by E^-1.
      A[i]=[u+x*v for u,v in zip(A[i],A[j])]
      for r in range(m):L[r][j]-=x*L[r][i]
    def col(i,j,x):
      for r in range(m):A[r][i]+=x*A[r][j]
      R[j]=[u-x*v for u,v in zip(R[j],R[i])]
    d=[]
    q=0
    while q<m and q<n:
      choices=[(abs(A[i][j]),i,j) for i in range(q,m) for j in range(q,n) if A[i][j]]
      if not choices:break
      _,a,b=min(choices);swaprow(a,q);swapcol(b,q)
      misses=0
      while True:
        misses+=1
        assert misses<=500
        p=A[q][q];assert p
        while any(A[i][q] for i in range(q+1,m)) or any(A[q][j] for j in range(q+1,n)):
          p=A[q][q]
          for i in range(q+1,m):
             if A[i][q]:
               row(i,q,-(A[i][q]//p))
               if A[i][q]:swaprow(i,q);break
          else:
             for j in range(q+1,n):
                if A[q][j]:
                  col(j,q,-(A[q][j]//p))
                  if A[q][j]:swapcol(j,q);break
          misses+=1
          assert misses<=500
        p=A[q][q]
        C=next(((i,j) for i in range(q+1,m) for j in range(q+1,n) if A[i][j]%p),None)
        if C is None:break
        row(q,C[0],1)
      if p<0:
        A[q]=[-x for x in A[q]]
        for r in range(m):L[r][q]=-L[r][q]
      d.append(abs(p));q+=1
    assert all(A[i][j]==(d[i] if i==j and i<len(d) else 0) for i in range(m) for j in range(n))
    assert all(d[i+1]%d[i]==0 for i in range(len(d)-1))
    u=[tuple(L[i][h] for i in range(m)) for h in range(len(d))]
    v=[tuple(R[h]) for h in range(len(d))]
    for i in range(m):
       for j in range(n):assert sum(d[h]*u[h][i]*v[h][j] for h in range(len(d)))==S[i][j]
    return d,u,v

def apply(T,k,ids):
    i,j=(k+1)%3,(k+2)%3
    K=[primitive(T[u][k]) for u in ids]
    face=K[0][0]; assert all(z==face for z,y in K)
    n,m=len(T[ids[0]][i]),len(T[ids[0]][j])
    S=[[F(0)]*m for _ in range(n)]
    for u,(_,q) in zip(ids,K):
      B,C=T[u][i],T[u][j]
      for x,b in enumerate(B):
        if not b:continue
        for y,c in enumerate(C):
          if c:S[x][y]+=q*b*c
    d=lcm(*(x.denominator for v in S for x in v))
    P=[[int(x*d) for x in w] for w in S]
    g,B,C=smith(P); assert len(g)==len(ids)
    V=list(T);W=[]
    for w,x,y in zip(g,B,C):
       r=[None]*3;r[i]=tuple(map(F,x));r[j]=sc(tuple(map(F,y)),F(w,d));r[k]=tuple(map(F,face));W.append(tuple(r))
    for u,w in zip(ids,W):V[u]=w
    return V,dict(denominator=d,integer_smith=g)

def count(T):
    r=Counter()
    for t in T:
      z=list(map(primitive,t));q=z[0][1]*z[1][1]*z[2][1];r[q.denominator]+=1
    return r
def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('out',type=Path);p.add_argument('mode',type=int);p.add_argument('ids',type=int,nargs='+')
  a=p.parse_args()
  s,T=data(a.input);D=count(T);V,C=apply(T,a.mode,a.ids);E=count(V)
  assert len(T)==len(V)
  fn=a.out.with_name(a.out.stem+'-scheme.json');render(s,V,fn)
  ans=dict(format=s,rank=len(T),mode=a.mode,ids=a.ids,before=D,after=E,smith=C,
           max_abs=float(max(abs(x) for t in V for row in t for x in row)),scheme=str(fn))
  with a.out.open('x') as q:json.dump(ans,q,indent=2);q.write('\n')
  print(ans)
if __name__=='__main__':main()

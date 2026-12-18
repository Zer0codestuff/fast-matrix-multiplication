"""Small certified syndrome decoder for the minimum number of even-position edits."""
from fmm_a122_min_even_support import *

def retain(J,caps=(800,400)):
    R={};H=[[],[]];memo=[set(),set()];raw=[0,0]
    for e in range(J.eq_count()):
        a,b=J.components(e)
        if not (a|b):continue
        x=1<<e
        while a>1:
           z=a&~1;w=z&-z;i=w.bit_length()-1
           if i not in R:R[i]=(a,b,x);break
           q,r,p=R[i];a^=q;b^=r;x^=p
        else:
           if not b:
               assert not a
               continue
           raw[a]+=1;n=b.bit_count()
           if b in memo[a]:continue
           if len(H[a])>=caps[a] and -H[a][0][0]<n:continue
           if len(H[a])>=caps[a]:
              *_,old,_=heapq.heappop(H[a]);memo[a].remove(old)
           heapq.heappush(H[a],(-n,raw[a],b,x));memo[a].add(b)
    return R,raw,sorted((-n,a,b,x) for a,U in enumerate(H) for n,i,b,x in U)

def decode(Q,deadline,maxw=7):
    f={};target=0
    for i,(n,r,M,x) in enumerate(Q):
        if r:target|=1<<i
        for j in unpack(M):f[j]=f.get(j,0)|(1<<i)
    assert target
    H={}
    for i,w in f.items():H.setdefault(w,i)
    assert 0 not in H
    W=[[] for _ in Q]
    for h in H:
       for j in unpack(h):W[j].append(h)
    F0={};calls=0
    def dfs(r,w):
       nonlocal calls
       calls+=1
       if calls%127==0 and time.monotonic()>=deadline:raise TimeoutError
       if not r:return ()
       if not w:return None
       if r in H:return (r,)
       if w==1:return None
       k=(r,w)
       if k in F0:return F0[k]
       if w==2:
           for i in H:
              if (r^i) in H:F0[k]=(i,r^i);return F0[k]
       else:
          j=min(unpack(r),key=lambda j:len(W[j]))
          for p in W[j]:
             q=dfs(r^p,w-1)
             if q is not None:F0[k]=(p,*q);return F0[k]
       F0[k]=None;return None
    lo=1;answer=None;checked=[];stopped=False
    for w in range(1,maxw+1):
       before=calls
       try:R=dfs(target,w)
       except TimeoutError:stopped=True;break
       checked.append(dict(weight=w,calls=calls-before,satisfiable=R is not None))
       if R is not None:
          t=0
          for h in R:t^=h
          assert t==target
          answer=sorted(H[h] for h in set(R) if R.count(h)%2);assert len(answer)==w
          break
       lo=w+1
    return dict(row_fingerprints=len(Q),nonzero_variable_fingerprints=len(H),checked=checked,
                proof_minimum_even_positions=lo,relaxed_minimum_witness=answer,timed_out=stopped,calls=calls)

def main():
  import sys
  src,out=map(Path,sys.argv[1:]);sh,T=data(src);E=JData(T,sh)
  J,raw,Q=retain(E);stat=decode(Q,time.monotonic()+34)
  assert Q
  rows=[]
  for n,a,b,x in Q:
      r=0;s=0;z=list(unpack(x))
      for j in z:
         u,v=E.components(j);r^=u;s^=v
      assert r==a and s==b
      rows.append(dict(parity=a,even_support=list(unpack(b)),brent_rows=z))
  data0=dict(format=sh,rank=len(T),odd_pivot_rank=len(J),projected_rows=raw,statistics=stat,certificates=rows,
     scope='Every allowed integral mod4 lift gives a binary correction on old-zero variables satisfying all retained constraints. Exact decoding proves a lower bound, even though its witness need not solve all original Brent equations.')
  with out.open('x') as q:json.dump(data0,q,indent=2);q.write('\n')
  print(stat,flush=True)
if __name__=='__main__':main()

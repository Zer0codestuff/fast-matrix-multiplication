"""Exact binary quotient <=2 search for the width10 core (7x7x7)."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,collections as co,json
from fmm_a1241_u5_one_external_direction import bitrank,reduce
def main():
    H=next(Z for Z in json.loads(Path('FMM-A1320-one-plus-core-flattten-bounds.json').read_text())if Z['index']==59)
    R=[]
    for h in range(3):
      a,b=(h+1)%3,(h+2)%3
      S=[sum((Q(c).numerator%2)<<(7*p[a]+p[b])for p,c in H['compact_tensor']if p[h]==i)for i in range(7)]
      P=bitrank(S);assert len(P)==7
      G=co.defaultdict(list);N=[]
      for a0,b0 in it.product(range(1,128),repeat=2):
          x=sum(b0<<(7*j)for j in range(7)if a0>>j&1);z=reduce(x,P)
          if z:G[z].append(x)
          else:N.append(x)
      nr=len(bitrank(N));need=9-nr
      rank={k:len(bitrank(V+N))-nr for k,V in G.items()}
      C=sorted(G,key=lambda k:(rank[k],k),reverse=True)
      stat=co.Counter();result=[];seen=set()
      singles=[k for k in C if rank[k]>=need]
      for i,x in enumerate(C):
          if 3*rank[x]<need:break
          for y in C[i+1:]:
              if rank[x]+2*rank[y]<need:break
              z=x^y
              if rank.get(z,0)>rank[y]:continue
              if rank[x]+rank[y]+rank.get(z,0)<need:continue
              T=tuple(sorted((x,y,z)))
              if T in seen:continue
              seen.add(T);D=[*N,*G[x],*G[y],*G.get(z,())];d=len(bitrank(D));stat[d]+=1
              if d>=9:result.append((T,D))
      print(h,'native',len(N),nr,'fibers',len(G),'fiber gains',dict(co.Counter(rank.values())),'tested triples',sum(stat.values()),'hist',dict(stat),'successful',len(singles)+len(result),flush=True)
      R.append(dict(h=h,native=N,native_rank=nr,fiber_gain=dict(co.Counter(rank.values())),hist=dict(stat),successful=result,singles=singles))
    with Path('FMM-A1323-rank9-width10-binary-quotient2-result.json').open('x')as file:json.dump(R,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()

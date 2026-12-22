"""Binary pair-span fibers in the largest dimension of the remaining cores."""
import itertools as it,json,collections as co
from pathlib import Path
from fractions import Fraction as Q
from fmm_a1241_u5_one_external_direction import bitrank,reduce

def data(idx):
 A=next(A for A in json.loads(Path('FMM-A1320-one-plus-core-flattten-bounds.json').read_text())if A['index']==idx)
 D=A['shape'];h=D.index(max(D)); a,b=(h+1)%3,(h+2)%3
 L=[sum((Q(c).numerator%2)<<(D[b]*p[a]+p[b])for p,c in A['compact_tensor']if p[h]==i)for i in range(D[h])]
 P=bitrank(L);assert len(P)==D[h]
 G=co.defaultdict(list);N=[]
 for u,v in it.product(range(1,1<<D[a]),range(1,1<<D[b])):
    z=sum(v<<(D[b]*j)for j in range(D[a])if u>>j&1);q=reduce(z,P)
    if q:G[q].append(z)
    else:N.append(z)
 nr=len(bitrank(N));gain={z:len(bitrank(W+N))-nr for z,W in G.items()}
 return A,h,a,b,L,G,N,gain,nr

def main():
 R=[]
 for idx in (3,12,18):
    A,h,a,b,L,G,N,gain,nr=data(idx)
    print(idx,A['shape'],nr,len(G),co.Counter(gain.values()),'required',A['old']-1-nr,flush=True)
    V=co.Counter();F=[]
    for rank in [1,2]:
        if rank==1:
            candidates=[(z,)for z,u in gain.items()if u>=len(L)+1-nr]
        else:
            Y=list(G);mg=max(gain.values());q=len(L)+2-nr; candidates=[];Z=sorted((z for z in G if gain[z]>=q-2*mg),key=lambda z:(gain[z],z),reverse=True)
            for i,z in enumerate(Z):
                if 3*gain[z]<q:break
                for y in Z[i+1:]:
                    if gain[z]+2*gain[y]<q:break
                    x=y^z
                    if gain.get(x,0)>gain[y] or gain[z]+gain[y]+gain.get(x,0)<q:continue
                    candidates.append(tuple(sorted((x,y,z))))
            candidates=sorted(set(candidates))
        for C in candidates:
            W=bitrank([*N,*(v for z in C for v in G.get(z,()))])
            V[rank,len(W)]+=1
            if all(not reduce(x,W)for x in L):F.append((rank,C,len(W)))
    print('q≤2',V,'full',F[:12],flush=True)
    R.append(dict(idx=idx,h=h,native=N,native_rank=nr,fibers=len(G),gains=dict(co.Counter(gain.values())),q_small_hist=[[list(k),v]for k,v in V.items()],full=F))
 with Path('FMM-A1354-large-core-binary-pair-fibers-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()

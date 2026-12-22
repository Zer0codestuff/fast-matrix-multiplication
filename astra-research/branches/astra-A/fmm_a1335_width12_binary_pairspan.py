"""Complete binary quotient≤2 on the 9-slice mode of width12, with exact prime-two pair fibers."""
from pathlib import Path
import collections as co,itertools as it,json
from fractions import Fraction as Q
from fmm_a1241_u5_one_external_direction import bitrank,reduce

def main():
 H=next(Z for Z in json.loads(Path('FMM-A1320-one-plus-core-flattten-bounds.json').read_text())if Z['index']==51)
 C=H['compact_tensor']; H0=0;a,b=1,2
 D=H['shape']
 S=[sum((Q(c).numerator%2)<<(D[b]*p[a]+p[b])for p,c in C if p[H0]==i)for i in range(D[H0])]
 P=bitrank(S);assert len(P)==9
 G=co.defaultdict(list);N=[]
 for a0,b0 in it.product(range(1,1<<D[a]),range(1,1<<D[b])):
    x=sum(b0<<(D[b]*j)for j in range(D[a])if a0>>j&1);z=reduce(x,P)
    if z:G[z].append(x)
    else:N.append(x)
 nr=len(bitrank(N));need=11-nr
 gain={z:len(bitrank(W+N))-nr for z,W in G.items()}
 R={};seen=set();count=co.Counter()
 E=sorted(G,key=lambda z:(gain[z],z),reverse=True)
 for i,x in enumerate(E):
    if 3*gain[x]<need:break
    for y in E[i+1:]:
        if gain[x]+2*gain[y]<need:break
        z=x^y
        if gain.get(z,0)>gain[y] or gain[x]+gain[y]+gain.get(z,0)<need:continue
        K=tuple(sorted((x,y,z)))
        if K in seen:continue
        seen.add(K)
        V=[*N,*G[x],*G[y],*G.get(z,())];W=bitrank(V);d=len(W);count[d]+=1
        if all(not reduce(s,W)for s in S):R[str(K)]=(d,V)
 assert not any(g>=need for g in gain.values())
 out=dict(native=N,native_rank=nr,fibers=len(G),gains=dict(co.Counter(gain.values())),test_hist=count,success=R)
 print(dict(out,success=len(R)),flush=True)
 with Path('FMM-A1335-width12-binary-pairspan-result.json').open('x')as file:json.dump(out,file)
if __name__=='__main__':main()

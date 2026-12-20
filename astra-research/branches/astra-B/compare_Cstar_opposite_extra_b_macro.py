"""Price identical three-mask tensors by exact sparse macro-cell covers."""
from itertools import product
from functools import lru_cache
from pathlib import Path
import json,time,sys
from regroup_E35_band_matched import leaves
from E35_odd_Cstar_ferrers_price import r1
L=leaves()

@lru_cache(None)
def family(bmode):
    C=(3,3,3)if bmode==1 else (3,3,2)if bmode==2 else (3,4,3)
    def good(i,j,k):
        if i==0 and j!=C[1]-1:return False
        if i==1 and k!=C[2]-1:return False
        if j==0 and ((k==0 if bmode==1 else k!=C[2]-1)):return False
        if bmode==3 and j==1 and k==0:return False
        return True
    X=tuple(q for q in product(*map(range,C))if good(*q));P={q:i for i,q in enumerate(X)};R=[[]for q in X]
    N=0
    for A in product(*(range(1,1<<n)for n in C)):
        Q=tuple(tuple(i for i in range(n)if a>>i&1)for n,a in zip(C,A,strict=True));Y=tuple(product(*Q))
        if not all(q in P for q in Y):continue
        I=[P[q]for q in Y];u=sum(1<<j for j in I);N+=1
        for j in I:R[j].append((u,Q))
    return X,N,R

def plan(d,m,bmode):
    S=(2*d,2*d+1,2*d+1);I=(m,m,2*d-2*m);J=(m,m,S[1]-2*m)if bmode!=3 else (m,m-1,1,S[1]-2*m);K=(m,m,S[2]-2*m)if bmode!=2 else (2*m,S[2]-2*m);W=(I,J,K)
    X,N,R=family(bmode);U=[]
    for A in R:
        H=[]
        for u,Q in A:
            Q0=tuple(sum(W[k][j]for j in V)for k,V in enumerate(Q));r=L[tuple(sorted(Q0))];H.append((u,r,Q,Q0))
        U.append(tuple(H))
    @lru_cache(None)
    def dp(v):
        if not v:return 0
        j=(v&-v).bit_length()-1
        return min(r+dp(v^u)for u,r,Q,S in U[j]if not u&~v)
    def walk(v):
        if not v:return []
        j=(v&-v).bit_length()-1
        for u,r,Q,S in U[j]:
            if not u&~v and r+dp(v^u)==dp(v):return [(Q,S,r),*walk(v^u)]
        assert False
    a=(1<<len(X))-1
    return dp(a),walk(a),len(X),N,dp.cache_info().currsize
def run(cap,bmode):
    checked=[];t0=time.monotonic()
    for d in range(6,(cap+1)//2):
        for m in range(3,d-1):
            R=r1(d)-16*m*(m-1)*(m-2)//6-6*m*m+3*m+6-(2 if bmode==1 else 3 if bmode==2 else 6)*m*(m-1)
            s,T,x,n,st=plan(d,m,bmode);o=L[2*d,2*d+1,2*d+1];checked.append(dict(shape=(2*d,2*d+1,2*d+1),d=d,m=m,r=R,s=s,ordinary=o,gain=min(s,o)-R,macro_gain=s-R,macro=T,cells=x,rectangles=n,states=st))
    Q=sorted(checked,key=lambda q:-q['gain']);R=dict(mode=bmode,tested=len(Q),wins_vs_macro_and_ordinary=sum(u['gain']>0 for u in Q),wins_vs_macro=sum(u['macro_gain']>0 for u in Q),largest=Q[:20],mid=[q for q in Q if 12<=q['d']<=17][:20],seconds=time.monotonic()-t0,scope='same literal three masks against cheapest within pinned macro boxes and full ordinary price before its optional mask reprojection; precompression rank bound and no full frontier claim')
    Path(f'B-E35-OPPOSITE-B{bmode}-MATCHED-MACRO-cap{cap}.json').write_text(json.dumps(R,indent=2)+'\n');print({k:v if k not in ('largest','mid')else v[:4]for k,v in R.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))

"""Compare a 2D one-slice tail with two 3D slices in the rank-48 outer template."""
from collections import Counter
from itertools import product,combinations_with_replacement
from pathlib import Path
from time import perf_counter
import json,sys,subprocess
from scout_E34_rank48_two_direction_tail import HERE,D,seeds,NEW,rank,RREF,planes,witnesses


def data(U,X):
    R=[]
    for a,b in zip(U,X):R.append((RREF(a.T.tolist()),RREF(b.tolist())))
    L=sorted({T for X in R for T in X if len(T)==1});W={}
    for i,rec in enumerate(L):
        H=0
        for k,Q in enumerate(R):
            if rec in Q or () in Q:H|=1<<k
        W.setdefault(H,rec)
    W.setdefault(0,());Z={(a,0):[P] for a,P in planes(U,X)[0] if len(P)==2}
    for a,b in combinations_with_replacement(W,2):Z.setdefault((a|b,a&b),[W[a],W[b]])
    R=[]
    for a,b in sorted(Z,key=lambda t:-(t[0].bit_count()+t[1].bit_count())):
        if any(a&~x==0 and b&~y==0 for x,y,_ in R):continue
        R.append((a,b,Z[a,b]))
    return R,dict(rank1_kernels=len(L),distinct_tail_patterns=len(Z),undominated_patterns=len(R))


def run(n):
    start=perf_counter();D.tables[NEW]=seeds(64)
    for d in range(13,64):D.put('E32-Q-closed',(2*d-6,2*d-1,2*d),rank(d)-60*d-7)
    for d in (33,47,49):D.put('E34-exact-odd-guard-extension',(d,d,d),(2*d**3+21*d*d+28*d-33)//6)
    Sh=sorted({tuple(sorted(n-h for h in xyz)) for xyz in product(range(3),repeat=3)});R=D.run(n,'Q/Z',True,True,Sh)['result'];S={k:v['rank'] for k,v in R.items()};print('leaf ranks',S,flush=True)
    A,B,C=witnesses();P=[];W=[]
    for U,X in ((A,C),(B,A),(C,B)):
        E,h=data(U,X);P.append(E);W.append(h);print(h,flush=True)
    txt=' '.join(str(S['x'.join(map(str,sorted(n-h for h in xyz)))]) for xyz in product(range(3),repeat=3))+'\n'
    for E in P:txt+=str(len(E))+'\n'+'\n'.join(f'{a} {b}' for a,b,_ in E)+'\n'
    out=json.loads(subprocess.run([str(HERE/'E34_rank48_two_slices_close.run')],input=txt,text=True,capture_output=True,check=True).stdout)
    args=[E[i] for E,i in zip(P,out['arg'])];counts=Counter(tuple(sorted(n-((a>>j)&1)-((b>>j)&1) for a,b,C0 in args)) for j in range(48));assert sum(c*S['x'.join(map(str,x))] for x,c in counts.items())==out['upper']
    out=dict(**out,square_shape=4*n-2,uncropped_shape=4*n,uncropped_rank=48*S[f'{n}x{n}x{n}'],axes=W,counts=[(h,c) for h,c in sorted(counts.items())],
      restrictions=[[[list(map(str,k)) for k in p] for p in V] for a,b,V in args],leaf_proofs=R,elapsed=perf_counter()-start)
    (HERE/f'E34-rank48-two-slices-tail-n{n}.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v for k,v in out.items() if k!='leaf_proofs'},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))

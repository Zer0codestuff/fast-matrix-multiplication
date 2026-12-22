"""One-quotient-pairspan finite-field searches for pole packet u5^1 (constructive screen)."""
import math,json,itertools as it,collections as co
from pathlib import Path
from fractions import Fraction as Q
import fmm_a1240_pole_packet_ranks as r
def bitrank(X):
    D={}
    for x in X:
        while x:
            t=x.bit_length()-1
            if t not in D:D[t]=x;break
            x^=D[t]
    return D
def reduce(x,B):
    for i in sorted(B,reverse=True):
        if (x>>i)&1:x^=B[i]
    return x
def matrix_slices():
    A=json.loads(r.Z.read_text())['axes']; R=next(G[0]for t,G in A if t=='u5^1')
    W={tuple(A[:3]):Q(A[-1])for A in R['exact_t']}
    X,d=r.compact(W);assert d==(9,6,8);return X,d
def binary(X,d):
    S=[sum((int(c)%2)<<(8*j+k)for (a,j,k),c in X.items()if a==i)for i in range(9)]
    B=bitrank(S);assert len(B)==9
    K=co.defaultdict(list); D=[]
    for a,b in it.product(range(1,64),range(1,256)):
        z=sum((b if a>>j&1 else 0)<<(8*j)for j in range(6))
        v=reduce(z,B)
        if v: K[v].append(z)
        else:D.append(z)
    d0=len(bitrank(D));OO=[];hist=co.Counter()
    for c,L in K.items():
        t=len(bitrank(D+L));hist[(len(L),t)]+=1
        if t>=10:
            K0=D+L;I=[]; bb={}
            for z in K0:
                u=reduce(z,bb)
                if u:bb[u.bit_length()-1]=u;I.append(z)
            assert len(I)==10 and all(not reduce(x,bb)for x in S)
            OO.append([c,len(L),I])
    return dict(native_count=len(D),native_span=d0,cosets=len(K),hist=[[list(k),v]for k,v in sorted(hist.items())],
                successes=OO)
def main():
    X,d=matrix_slices();R=binary(X,d);print({k:v if k!='successes' else len(v)for k,v in R.items()},flush=True)
    with Path('FMM-A1241-u5-packet-one-quotient-binary-result.json').open('x')as file:json.dump(R,file);file.write('\n')
if __name__=='__main__':main()

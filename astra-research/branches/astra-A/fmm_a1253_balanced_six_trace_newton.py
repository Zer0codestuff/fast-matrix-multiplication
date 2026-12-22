"""Balanced physical GL-invariant trace words on distinct portal12 terms."""
from pathlib import Path
import itertools as it,json,collections as co,random,math,sys
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
BASE=64
N=12
PR=1000003
MODS=[BASE**i for i in range(N)]
def encode(v):
    assert max(map(abs,v))<32
    return sum(c*k for c,k in zip(v,MODS))
def decode(x):
    Y=[]
    for j in range(N):
        a=(x+32)%BASE-32;Y.append(a);x=(x-a)//BASE
    assert not x
    return tuple(Y)
def pn(C,p):
    return {encode(ex):(m.pm(c,p) if p else c)for ex,c in C if (m.pm(c,p) if p else c)}
def at_center(T,ctr):
    if ctr is None:return T
    R=[[{}for _ in range(3)]for _ in range(153)]
    for i,W in enumerate(T):
        for h,U in enumerate(W):
            for k,L in U.items():
                D=co.defaultdict(Q)
                for e,v in L:
                    if ctr:
                        for p in range(e[6]+1):
                            ee=(*e[:6],p,*e[7:])
                            D[ee]+=v*math.comb(e[6],p)*ctr**(e[6]-p)
                    elif not e[6]:D[e]+=v
                if any(D.values()):R[i][h][k]=[(e,v)for e,v in D.items()if v]
    return R
def muladd(A,B,Z,p):
    for i,v in A.items():
        for j,w in B.items():
            k=i+j;t=Z.get(k,0)+v*w
            if p:t%=p
            if t:Z[k]=t
            else:Z.pop(k,None)
def mm(X,Y,p):
    D={}
    for k,W in X.items():
        for j,Z in Y[k%6]:
            i=k//6*6+j
            V=D.setdefault(i,{})
            muladd(W,Z,V,p)
    return {k:v for k,v in D.items()if v}
def rows(U):
    Q=[[]for i in range(6)]
    for k,V in U.items():Q[k//6].append((k%6,V))
    return Q
class Eval:
    def __init__(self,p=PR,ctr=None,tape=None):
        self.p=p
        P=at_center(m.TAPE if tape is None else tape,ctr)
        self.D=[[{i:pn(L,p)for i,L in U.items()}for U in W]for W in P]
        self.R=[[rows(U)for U in W]for W in self.D]
        self.memo={}
    def head(self,i,j,k):
        if i==j==k:
            if i not in self.memo:self.memo[i]=self._head(i,j,k)
            return self.memo[i]
        return self._head(i,j,k)
    def _head(self,i,j,k):
        return mm(mm(self.D[i][0],self.R[j][1],self.p),self.R[k][2],self.p)
    def trace(self,i,j,v):
        A=self.head(*[j if v>>h&1 else i for h in range(3)])
        B=self.head(*[i if v>>h&1 else j for h in range(3)])
        D={}
        for k,U in A.items():
            V=B.get((k%6)*6+k//6)
            if V:muladd(U,V,D,self.p)
        return D
def main():
    H=[]
    pairs=list(it.combinations(range(153),2))
    random.Random(1253).shuffle(pairs)
    for ctr in (None,-1,1,0):
        C=Eval(ctr=ctr);D={};seen=0
        for i,j in pairs:
            for v in range(4):
                U=C.trace(i,j,v)
                seen+=1
                for x,c in U.items():D.setdefault(x,(i,j,v,c))
        H.append(dict(center=ctr,enumerated=seen,coordinates=[[decode(x),v]for x,v in sorted(D.items())]))
        print('center',ctr,'enumerated',seen,'distinct exponents',len(D),flush=True)
    with Path('FMM-A1253-balanced-six-trace-newton-exponents.json').open('x')as file:json.dump(H,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()

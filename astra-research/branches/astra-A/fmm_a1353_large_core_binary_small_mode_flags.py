"""Binary subspace-quotient Koszul constraints for tuple of independent factors."""
import itertools as it,json,math,collections as co
from pathlib import Path
from fractions import Fraction as Q
from fmm_a1241_u5_one_external_direction import bitrank
from fmm_a1337_width12_residual_atom_admissible_binary import projection,binary_koszul
def rref_subspaces(n,k):
    for piv in it.combinations(range(n),k):
        idx=[(i,j)for i,u in enumerate(piv)for j in range(u+1,n)if j not in piv]
        for a in range(1<<len(idx)):
            R=[1<<i for i in piv]
            for i,(r,c)in enumerate(idx):
                if a>>i&1:R[r]|=1<<c
            yield R
def quotients(X,d,h,I):
    Y=X; e=d.copy()
    for x in I:
        Y=projection(Y,e,h,x);e[h]-=1
        j=(x&-x).bit_length()-1
        for k,y in enumerate(I):
            if (y&-y).bit_length()<=j+1:continue
            I[k]=(y&((1<<j)-1))|((y>>(j+1))<<j)
    return Y,e
def kernel(X,d,h,I):
    Q={};R=list(I)
    for x in R:
        fn=lambda y:y^x if y&(x&-x)else y
        Q[x&-x]=fn
    P=[i for i in range(d[h])if 1<<i not in Q]; J={j:i for i,j in enumerate(P)}
    M=[]
    for i in range(d[h]):
        y=1<<i
        for f in Q.values():y=f(y)
        M.append([J[j]for j in P if (y>>j)&1])
    S=set()
    for t in X:
        for i in M[t[h]]:
            q=(*t[:h],i,*t[h+1:])
            if q in S:S.remove(q)
            else:S.add(q)
    e=list(d);e[h]-=len(I)
    return S,e
def main():
 H=json.loads(Path('FMM-A1320-one-plus-core-flattten-bounds.json').read_text());R=[]
 for A in [r for r in H if r['index']in (3,12)]:
    d=A['shape'];h=d.index(6); X={tuple(t)for t,c in A['compact_tensor']if Q(c).numerator%2}
    for k in (2,3,4):
        N=A['old']-1-k;e=list(d);e[h]-=k
        seq=[(b,p)for b in range(3)for p in range(1,min(5,e[b]-1)) if math.comb(e[b],p)*e[(b+1)%3]<=1800]
        seq.sort(key=lambda t: -binary_koszul(X,d,*t)/(math.comb(d[t[0]]-1,t[1])))
        yes=[];hist=co.Counter();cert={}
        for I in rref_subspaces(6,k):
            Y,f=kernel(X,d,h,I);assert f==e
            r0=0
            for b,p in seq:
                r=binary_koszul(Y,e,b,p);n=math.comb(e[b]-1,p);r0=max(r0,(r+n-1)//n)
                if r>N*n:
                    cert[str(I)]=[b,p,r];break
            else:yes.append(I)
            hist[r0]+=1
        print(A['index'],k,N,'allowed',len(yes),'hist',hist,flush=True)
        R.append(dict(index=A['index'],h=h,k=k,n=N,yes=yes,cert=cert,hist=hist))
 with Path('FMM-A1353-large-core-binary-small-mode-flags-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()

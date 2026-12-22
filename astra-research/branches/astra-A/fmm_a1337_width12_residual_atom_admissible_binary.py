"""Binary necessary conditions for each factor of a length-ten decomposition, via every projection."""
import itertools as it,json,collections as co,math
from fractions import Fraction as Q
from pathlib import Path
from fmm_a1241_u5_one_external_direction import bitrank
def binary_koszul(X,d,h,p):
 b,c=(h+1)%3,(h+2)%3
 W=list(it.combinations(range(d[h]),p));Z={t:i for i,t in enumerate(it.combinations(range(d[h]),p+1))}
 D=co.defaultdict(list)
 for t in X:D[t[b]].append((t[h],t[c]))
 Y=[]
 for w,B in it.product(W,range(d[b])):
    a=0
    for i,k in D[B]:
        if i not in w:a^=1<<(Z[tuple(sorted((*w,i)))]*d[c]+k)
    Y.append(a)
 return len(bitrank(Y))
def projection(X,d,h,a):
 j=(a&-a).bit_length()-1;J=[i for i in range(d[h])if i!=j];L=[]
 for i in range(d[h]):
    if i==j:L.append([j0 for j0,k in enumerate(J)if a>>k&1])
    else:L.append([J.index(i)])
 Y=set()
 for t in X:
    for k in L[t[h]]:
        u=(*t[:h],k,*t[h+1:])
        if u in Y:Y.remove(u)
        else:Y.add(u)
 return Y
def main():
 H=json.loads(Path('FMM-A1336-common-line-substitution-result.json').read_text())['51'][0]
 d=H['residual_shape']; X={tuple(t)for t,c in H['residual']if Q(c).numerator%2}
 R=[]
 for h in range(3):
    A=[];count=co.Counter();e=list(d);e[h]-=1
    seq=[(b,p)for b in range(3)for p in range(1,e[b]-1)]
    seq.sort(key=lambda t: -binary_koszul(X,d,*t)/(math.comb(d[t[0]]-1,t[1])))
    best={}
    for x in range(1,1<<d[h]):
        Y=projection(X,d,h,x)
        for b,p in seq:
            r=binary_koszul(Y,e,b,p)
            if r>9*math.comb(e[b]-1,p):
                count[str((b,p))]+=1;best[str(x)]=[b,p,r];break
        else:A.append(x)
    print(h,len(A),'span',len(bitrank(A)),'rejections',count,flush=True)
    R.append(dict(mode=h,allowed=A,span=len(bitrank(A)),rejections=count,certificates=best))
 with Path('FMM-A1337-width12-residual-atom-admissible-binary-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()

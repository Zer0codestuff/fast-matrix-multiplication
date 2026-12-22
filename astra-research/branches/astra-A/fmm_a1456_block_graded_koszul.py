"""GL(9) x GL(4)-invariant block restrictions of Koszul flattenings for the 14+7 glue."""
from pathlib import Path
import itertools as it,json,collections as co,math,time,random
import sympy as sp
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1454_cyclic_seven_surgery import lift_basis
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project

def split_tensor():
 H=json.loads(Path('FMM-A1454-cyclic-seven-surgery-result.json').read_text())
 X={tuple(t):Q(v)for t,v in H['core_physical']}
 U=[[{i:Q(v)for i,v in W}for W in F]for F in H['formula']]
 T=X.copy();m.add(T,tensor(U),1)
 Y={t:sp.Rational(v)for t,v in T.items()}
 for h in range(3):
    A=lift_basis(X,h);B=[F[h]for F in U[3:]]
    M=sp.Matrix([[sp.Rational(F.get(i,0))for F in A+B]for i in range(36)])
    P=list(M.T.rref()[1]);assert len(P)==13
    N=M[P,:].inv()
    L=[sp.zeros(36,1)for _ in range(13)]
    for i in range(13):
        for j,k in enumerate(P):L[i][k]=N[i,j]
    Y=project(Y,h,L)
 assert all(sum(x>=9 for x in t)!=1 for t in Y)
 return Y
def binom(n,k):return math.comb(n,k)if 0<=k<=n else 0
def den(p,I,J):
    # Core dimension 9 and exterior dimension 4, each providing one occupied basis vector in a generic rank-one input.
    count=0
    for b in range(4):
        a=p-b;k=binom(8,a)*binom(3,b)
        if k and (I>>(2*b))&3 and (J>>(2*b))&15:count+=k
        a=p-1-b;k=binom(8,a)*binom(3,b)
        if k and (J>>(2*(b+1)))&3 and (I>>(2*b))&15:count+=k
    return count
def build(Y,p,h):
    a,b=(h+1)%3,(h+2)%3;n=13
    D=co.defaultdict(list)
    for t,v in Y.items():
        z=Q(v)
        if z.denominator%2: v=z.numerator%2
        else:raise ValueError('2-bad coordinate')
        if v:D[t[a]].append((t[h],t[b]))
    I={sum(1<<j for j in w):i for i,w in enumerate(it.combinations(range(n),p+1))}
    R=co.defaultdict(list);O=co.defaultdict(int);Os=co.Counter()
    for w,l in I.items():
        b0=(w>>9).bit_count()
        for j in range(13):
            b1=2*b0+int(j>=9);O[b1]|=1<<(l*13+j);Os[b1]+=1
    for w in it.combinations(range(n),p):
        z=sum(1<<j for j in w);b0=(z>>9).bit_count()
        for q in range(13):
            v=0
            for i,j in D[q]:
                k=1<<i
                if k&z==0: v^=1<<(I[k|z]*13+j)
            if v:R[2*b0+int(q>=9)].append(v)
    return R,O,Os
def rank(R,O,I,J,lim=None):
    M=0
    for b,z in O.items():
        if J>>b&1:M|=z
    P={}
    for b,F in R.items():
        if not I>>b&1:continue
        for z in F:
            v=z&M
            while v:
                i=v.bit_length()-1
                if i not in P:P[i]=v;break
                v^=P[i]
            if lim is not None and len(P)>lim:return len(P)
    return len(P)
def listmask(A):
    return [sum(1<<b for b in q)for n in range(1,len(A)+1)for q in it.combinations(A,n)]
def main():
 t0=time.monotonic();rec=[];Y=split_tensor()
 with Path('FMM-A1456-graded-core-exterior-tensor.json').open('x')as file:json.dump([[t,str(v)]for t,v in Y.items()],file)
 rr=random.Random(1456);best=(Q(0),None)
 for p,h in it.product((4,5,6,3,7,2,8,1,9),(0,)):
    if time.monotonic()-t0>125:break
    R,O,Os=build(Y,p,h);A=list(R);B=list(O)
    a0=sum(1<<b for b in A);b0=sum(1<<b for b in B);seen=set();F=[]
    def test(I,J):
        nonlocal best
        if not I or not J or (I,J)in seen:return (-1000,Q(0))
        seen.add((I,J));d=den(p,I,J)
        if not d:return (-1000,Q(0))
        ub=min(sum(len(R[b])for b in A if I>>b&1),sum(Os[c]for c in B if J>>c&1))
        if ub<best[0]*d:return (-1000,Q(0))
        r=rank(R,O,I,J,20*d)
        # Compare actual ratio; score also neighborhood's unnormalized excess.
        q=Q(r,d)
        if q>best[0]:
            best=(q,dict(p=p,h=h,source=I,target=J,matrix_rank=r,atom_max=d,lb=math.ceil(q)))
            print('best',q,best[1],flush=True);rec.append(best[1])
        return (q,r-20*d)
    S=[(a0,b0)]
    for n in range(2,7):
        S.append((sum(1<<b for b in rr.sample(A,min(n,len(A)))),sum(1<<b for b in rr.sample(B,min(n,len(B))))))
    for j in range(7):
        N=[]
        for I,J in S:
            c=[(I,J),*((I^(1<<b),J)for b in A),*((I,J^(1<<b))for b in B)]
            for a,b in c:
                q,r=test(a,b)
                if q>=0:N.append((q,r,a,b))
                if best[0]>20 or time.monotonic()-t0>125:break
            if best[0]>20 or time.monotonic()-t0>125:break
        N.sort(reverse=True);S=[(a,b)for q,r,a,b in N[:8]]
        if not S or best[0]>20 or time.monotonic()-t0>125:break
    print('degree',p,'tests',len(seen),'elapsed',round(time.monotonic()-t0,1),flush=True)
    if best[0]>20:break
 with Path('FMM-A1456-block-graded-koszul-result.json').open('x')as file:json.dump(dict(best=best[1],records=rec),file,indent=2)
if __name__=='__main__':main()

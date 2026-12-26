#!/usr/bin/env python3
from collections import defaultdict
import itertools, random, json

def mat(A,B,p):
    BT=list(zip(*B));return [[sum(x*y for x,y in zip(a,b))%p for b in BT]for a in A]
def tr(A):return list(map(list,zip(*A)))
def sub(A,B,p):return [[(a-b)%p for a,b in zip(x,y)]for x,y in zip(A,B)]
def rank(A,p):
    A=[list(a)for a in A];r=0
    for j in range(len(A[0])):
        k=next((k for k in range(r,len(A))if A[k][j]%p),None)
        if k is None:continue
        A[r],A[k]=A[k],A[r]
        d=pow(A[r][j]%p,-1,p);A[r]=[x*d%p for x in A[r]]
        for k in range(r+1,len(A)):
            d=A[k][j]%p
            if d:A[k]=[(a-d*b)%p for a,b in zip(A[k],A[r])]
        r+=1
        if r==len(A):break
    return r

def expand(p,l,blocks,rng):
    q=l+2*blocks;h=q+1;ans=defaultdict(int);tar=defaultdict(int)
    def add_atom(d,coef,F):
        for entries in itertools.product(*F):
            xyz=tuple(x[0]for x in entries);e=d+sum(x[1]for x in entries);c=coef
            for x in entries:c=c*x[2]%p
            ans[e,xyz]=(ans[e,xyz]+c)%p
    z=[(0,0,1)]
    for i in range(1,l+1):
        a=rng.randrange(1,p);b=a;c=pow(a,-1,p)
        add_atom(-2,1,(z+[(i,1,a)],z+[(i,1,b)],z+[(i,1,c)]))
        tar[(0,i,i)]=tar[(i,0,i)]=1;tar[(i,i,0)]=a*b%p
    R=[[0]*q for _ in range(q)]
    for i in range(1,l+1):R[i-1][i-1]=tar[i,i,0]
    for a in range(blocks):
        i=l+2*a+1;j=i+1
        rho=rng.randrange(p);sig=next(v for v in range(p)if v!=rho)
        add_atom(-3,1,(z+[(i,2,1)],z+[(i,2,1)],z+[(i,1,1)]))
        add_atom(-3,1,(z+[(i,2,rho)],z+[(j,1,1)],z+[(j,2,1)]))
        add_atom(-3,1,(z+[(j,1,1)],z+[(i,2,sig)],z+[(j,2,1)]))
        # C basis swapped back in actual data, hence first c_i / second c_j
        tar[(0,i,i)]=tar[(i,0,i)]=tar[(0,j,j)]=tar[(j,0,j)]=1
        tar[(i,j,0)]=rho;tar[(j,i,0)]=sig
        R[i-1][j-1]=rho;R[j-1][i-1]=sig
    L=[z.copy()for _ in range(3)];scalar=[]
    for (d,xyz),coef in list(ans.items()):
        if d>=0 or not coef:continue
        nonzero=[j for j,v in enumerate(xyz)if v]
        if not nonzero:scalar.append((d,coef))
        else:
            assert len(nonzero)==1;f=nonzero[0];L[f].append((xyz[f],5+d,-coef%p))
    for f in range(3):L[f].append((h,5,1))
    add_atom(-5,1,L)
    for d,coef in scalar+[(-5,1)]:add_atom(d,-coef,(z,z,z))
    tar[(0,0,h)]=tar[(0,h,0)]=tar[(h,0,0)]=1
    assert not any(v for (d,k),v in ans.items()if d<0)
    assert {k:v for (d,k),v in ans.items()if d==0 and v}=={k:v for k,v in tar.items()if v}
    k=rank(sub(R,tr(R),p),p);assert k==2*blocks
    slices=[]
    for i in range(1,q+1):
        X=[[0]*(q+2)for _ in range(q+2)];X[h][i]=1
        for j in range(1,q+1):X[j][0]=R[i-1][j-1]
        slices.append(X)
    S=[[(sum(X[h][i]*Y[i][0]-Y[h][i]*X[i][0]for i in range(q+2)))%p for Y in slices]for X in slices]
    assert S==sub(tr(R),R,p)
    return len(ans),q*q, q+2+k//2

def main():
    rng=random.Random(17091);C={'fixtures':0,'laurent_slots':0,'commutator_entries':0,'max_count':0}
    for p in (2,3,5,7,101):
        for l in (0,1,3,5,10):
            for b in (0,1,2,3,5,10):
                if l+b==0:continue
                a,n,r=expand(p,l,b,rng)
                C['fixtures']+=1;C['laurent_slots']+=a;C['commutator_entries']+=n;C['max_count']=max(C['max_count'],r)
    # permutation P-P^T rank, every char including divides cycle length
    C['permutation_cases']=0
    for p in (2,3,5,7,101):
        for q in range(1,33):
            for _ in range(15):
                a=list(range(q));rng.shuffle(a);P=[[int(j==a[i])for j in range(q)]for i in range(q)]
                seen=set();c=0
                for i in range(q):
                    if i in seen:continue
                    n=0;j=i
                    while j not in seen:seen.add(j);j=a[j];n+=1
                    c+=n-__import__('math').gcd(n,2)
                assert rank(sub(P,tr(P),p),p)==c;C['permutation_cases']+=1
    print(json.dumps(C,indent=2,sort_keys=True))
if __name__=='__main__':main()

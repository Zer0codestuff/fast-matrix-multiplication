"""Global-gauge invariant obstructions to 3-integrality of Wells 313 terms."""
import itertools,math,json
from pathlib import Path
from fractions import Fraction as F
import numpy as np
from verify_tensor import read

def val3(x):
    p=x.numerator;q=x.denominator
    if not p:return 10000
    j=0
    while p%3==0:p//=3;j+=1
    while q%3==0:q//=3;j-=1
    return j
def norm(f,w):
    out=[]
    for a in f:
        d=math.gcd(*(x for i,x in a))
        a=[(i,x//d) for i,x in a];out.append(a);w*=d
    return w,out

def main():
    d,terms,r,l,h=read('../../../.local/ref/matmul/7x7x9_m313_Q.json');m,n,p=d
    R=len(terms);norms=[norm(f,w) for w,*f in terms]
    D=[]
    for k,s in enumerate(((m,n),(n,p),(p,m))):
        V=np.zeros((R,math.prod(s)),dtype=np.int64)
        for t,(_,a) in enumerate(norms):
            for i,z in a[k]:V[t,i]=z
        D.append(V.reshape((R,*s)))
    U,V,W=D
    # Trace over a rational change of the index bases. Evaluate all traces exactly:
    # product is bounded in absolute value by 441*12^3 for this fixed input.
    A=max(int(np.max(np.abs(a))) for a in D);assert m*n*p*A**3<2**31 and m*m*(n*p*A**3)**2<2**63
    T=np.empty((R,R,R),dtype=np.int32)
    WT=W.transpose(0,2,1).reshape(R,-1).T
    for i in range(R):T[i]=(U[i]@V).reshape(R,-1)@WT
    l3=[val3(x) for x,_ in norms];D0=[i for i,x in enumerate(l3) if x<0];print('denom',len(D0))
    single={}
    for i,(l,_) in enumerate(norms):
        if l3[i]>=0:continue
        X=U[i]@V[i]@W[i]
        # charpoly coefficient at exponent m-k = (-1)^k sum of principal k-minors.
        # k=1 and k=2 are enough for this pilot. Verify identities independently below.
        q1=int(np.trace(X));q2=(q1*q1-int(np.trace(X@X)))//2
        for k,w in [(1,q1),(2,q2)]:
            v=val3(l**k*w)
            if v<0:
                single[i]=dict(value=str(l**k*w),valuation=v,degree=k);break
    print('single',len(single),sorted(single))
    edge={}
    for i,j in itertools.combinations(range(R),2):
        ll=norms[i][0]*norms[j][0]
        if val3(ll)>=0:continue
        for z,(u,v) in enumerate([(T[i,i,j],T[j,j,i]),(T[i,j,i],T[j,i,j]),(T[j,i,i],T[i,j,j])]):
            x=ll*int(u)*int(v);q=val3(x)
            if q<0:edge[i,j]=dict(value=str(x),valuation=q,orientation=z);break
    print('pairs',len(edge),'outstands',sum(i not in single and j not in single for i,j in edge))
    complement=set(range(R))-set(single)
    pairmatch=[];blocked=set(single)
    for (i,j),q in sorted(edge.items(),key=lambda x:(-x[1]['valuation'],x[0])):
        if i not in blocked and j not in blocked:pairmatch.append([i,j,q]);blocked.update([i,j])
    # Search triangles of pair-disjoint bad index sets whose invariant has negative valuation.
    # Start with those touching some remaining negative-weight vertex; others cannot be obstructions.
    tri=[]
    for i in D0:
        if i in blocked:continue
        for j,k in itertools.combinations(sorted(complement-blocked-{i}),2):
            l,k1,k2=norms[i][0],norms[j][0],norms[k][0]
            ll=l*k1*k2
            if val3(ll)>=0:continue
            val=ll*int(T[i,j,k])*int(T[j,k,i])*int(T[k,i,j])
            if val3(val)<0:
                tri.append([i,j,k,str(val),val3(val)]);blocked.update([i,j,k]);break
    allq=dict(input_sha=h,singles=single,primitive_dirty_terms=len(D0),paired_edges_count=len(edge),disjoint_pairs=pairmatch,
              disjoint_triples=tri,combined_guarantee=len(single)+len(pairmatch)+len(tri))
    with Path('invariant_gauge_result.json').open('x') as q:json.dump(allq,q,indent=2);q.write('\n')
    print(json.dumps({k:v for k,v in allq.items() if k!='singles'}))
if __name__=='__main__':main()

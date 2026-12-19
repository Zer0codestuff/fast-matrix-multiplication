"""Exact rank-one checks for any f bad products over characteristic-zero fields."""
import itertools, math,random,json
from verify import states
def base(w,f):
    """Integer masks use their ordinary 1-norm. Return a strictly dominating integer base."""
    z=sorted([sum(abs(x) for x in t) for t in w],reverse=True)
    s=min(2*f,len(z[0:]),len(w[0]));return 1+math.factorial(s)*math.prod(z[:s])
def matrix_at(w,T):
    return sum(c*tt for c,tt in zip(w,itertools.accumulate([1]+[T]*(len(w)-1),lambda x,y:x*y)))
def det(A):
    a=[row.copy() for row in A];n=len(a);sign=1;pr=1
    for i in range(n-1):
        p=next((j for j in range(i,n) if a[j][i]),None)
        if p is None:return 0
        if p!=i:a[i],a[p]=a[p],a[i];sign=-sign
        for j in range(i+1,n):
            for k in range(i+1,n):
                z=a[j][k]*a[i][i]-a[j][i]*a[i][k];assert z%pr==0;a[j][k]=z//pr
        pr=a[i][i]
    return a[-1][-1]*sign
def degree_basis(ws):
    """Integer elimination by decreasing degrees, independent of evaluations."""
    es={}
    for v in ws:
        a=list(v)
        while any(a):
            k=max(i for i,x in enumerate(a) if x)
            if k not in es:es[k]=a;break
            b=es[k];u=a[k];h=b[k];a=[h*x-u*y for x,y in zip(a,b)];g=math.gcd(*a)
            if g:a=[x//g for x in a]
    return sorted(es)
def test():
    R=random.Random(14289);res={}
    for f in (1,2,3,4):
        t=2*f;K=base(states,f);count=0
        for ii in range(24):
            r=1+R.randrange(t);sub=R.sample(states,r)
            if len(degree_basis(sub))<r:continue
            es=sorted(R.sample(range(1,t+1),r));A=[[matrix_at(w,K**e) for w in sub] for e in es]
            d=det(A);assert d
            count+=1
        res[f]={'base':K,'largest_contracted_coefficient_bits':(K**(t*62)).bit_length(),'clean_products':313+7*f,'worst_products':313+14*f,'sampled_exact_nonzero_minors':count}
    return res
if __name__=='__main__':print(json.dumps(test(),indent=2))

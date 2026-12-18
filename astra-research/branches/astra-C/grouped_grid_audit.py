"""Small exact-prime-field audit of C05 separator; exact rational audit of C06."""
from fractions import Fraction
from itertools import product, combinations
from math import comb, prod, log
from pathlib import Path
import random, json
p=65521

def lagrange(x, nodes):
    if x in nodes:
        return tuple(int(x==u) for u in nodes)
    return tuple(prod((x-y)*pow((u-y)%p,-1,p) for y in nodes if y!=u)%p for u in nodes)

def grideval(x,axes):
    return tuple(prod(t)%p for t in product(*(lagrange(a,b) for a,b in zip(x,axes))))

def vec_eval(weights,values):
    return tuple(sum(w*u for w,u in zip(weights,col))%p for col in zip(*values))

def F(i,a,b):
    return ((a[0]*b[0]+(i+3)*a[1]*b[1])%p, (a[1]*b[0]+(i+7)*a[0]*b[1])%p)

def Z(labels,a,bs,eta):
    # Model actual shared-left premise with deliberately cross-slot error.
    zs=[]
    for h,(i,b) in enumerate(zip(labels,bs)):
        k,l=F(i,a,b); t=bs[(h+1)%len(bs)];s=bs[(h+3)%len(bs)]
        zs.append(((k+eta*a[0]*(t[1]+b[0])+eta*eta*a[1]*s[0])%p,
                   (l+eta*a[1]*(s[0]+b[1])+eta*eta*a[0]*t[1])%p))
    return zs

def pilot(M,L,qs,seed):
    rn=random.Random(seed)
    axes=[tuple(range(q)) for q in qs];grid=list(product(*axes));Q=len(grid)
    axes2=[tuple(range(2*q-1)) for q in qs];grid2=list(product(*axes2));beta=len(grid2)
    assert Q>=M
    m=sum(q-1 for q in qs);D=4*m+2
    labels=[i for i in range(M) for l in range(L)]
    A=[tuple(rn.randrange(p) for _ in range(2)) for _ in range(M)]+[(0,0)]*(Q-M)
    B=[[tuple(rn.randrange(p) for _ in range(2)) for _ in range(Q)] for i in labels]
    left=[vec_eval(grideval(x,axes),A) for x in grid2]
    expected=[F(i,A[i],b) for i,rs in zip(labels,B) for b in rs]
    es=tuple(range(1,D+2)); coeff=lagrange(0,es)
    out=[(0,0)]*len(expected)
    for e,sc in zip(es,coeff):
        s=pow(e,-1,p);eta=pow(e,m+1,p);spl=[]
        for x,a in zip(grid2,left):
            weights=[grideval(tuple((t-v)*s%p for t,v in zip(x,i)),axes) for i in grid[:M]]
            bs=[vec_eval(weights[i],col) for i,col in zip(labels,B)]
            spl.append(Z(labels,a,bs,eta))
        weights=[[grideval(tuple((t+e*v)%p for t,v in zip(grid[i],v0)),axes2) for v0 in grid] for i in range(M)]
        dec=[vec_eval(w,row) for i,row in zip(labels,zip(*spl)) for w in weights[i]]
        out=[tuple((a+sc*b)%p for a,b in zip(r,t)) for r,t in zip(out,dec)]
    assert out==expected
    return len(expected),beta,D+1

def audit_stacked():
    tests=0
    for a,b,c,d in product([1,2,4],[1,2,5],[1,2,5],range(1,5)):
        n=2*d;q=Fraction(a+b-1,b); f=c+1
        types=set(map(frozenset,combinations(range(n),d)))
        mult={J:f**(2*(d-sum(i<d for i in J))) for J in types}
        bound={K:sum(w*q**(-len(K-J)) for J,w in mult.items()) for K in types}
        canon=frozenset(range(d,n))
        exact=sum(comb(d,h)**2*f**(2*(d-h))*q**(-h) for h in range(d+1))
        assert bound[canon]==max(bound.values())==exact
        tests+=len(bound)
    return tests

def iroot(x,e):
    if e==1 or x<=1:return x
    u=1<<((x.bit_length()+e-1)//e)
    while True:
        v=((e-1)*u+x//u**(e-1))//e
        if v>=u:break
        u=v
    assert u**e<=x<(u+1)**e
    return u+(u**e<x)

def scale(c,d):
    h=(d+1)//(c+2);M=comb(d,h)**2;L=(c+1)**(2*(d-h));u=c**(2*d)
    ans=[]
    for name,q,j,T,l in [('ordinary',M*L,1,M*L,1),('grouped',M,1,M,L),('grid',iroot(M,c),c,M,L)]:
        Q=q**j;w=l*Q;m=j*(q-1);K=3*(2*d+1)*(m+1)-2
        beta=(2*q-1)**j;R=(w//u)**2;Ce=((beta**3+T**3-1)//T**3)**2
        tau=(log(Ce)+6*d*log(1+3/(c-1)))/log(R) if R>1 else None
        ans.append(dict(kind=name,source_calls_bits=beta.bit_length(),base_width_bits=w.bit_length(),scale_bits=K.bit_length(),log2_K=log(K,2),log2_R=log(R,2),upper_exponent=tau))
    return dict(c=c,d=d,h=h,recipes=ans)

if __name__=='__main__':
    D={'modulus':p,'separator':[], 'stacked_cases':audit_stacked(),'bounds':[scale(c,d) for c,d in [(2,8),(4,64),(8,512),(16,4096),(24,13824)]]}
    for M,L,qs in [(4,9,(4,)),(4,9,(2,2)),(4,9,(2,3)),(3,3,(2,2)),(1,9,())]:
        for s in range(4):
            ez,beta,n=pilot(M,L,qs,s)
            D['separator'].append(dict(M=M,L=L,axes=qs,seed=s,verified_blocks=ez,calls_at_each_specialization=beta,interpolation_points=n))
    f=Path(__file__).parent/'C-FMM-05-06-audit.json'
    with f.open('x') as out:json.dump(D,out,indent=2);out.write('\n')
    print(D['stacked_cases'],sum(t['verified_blocks'] for t in D['separator']))
    for g in D['bounds']:
        print(g['c'], [(t['kind'],round(t['log2_K'],2),round(t['upper_exponent'],6)) for t in g['recipes']])

"""Audit field, addition convention, and independent noncommuting block evaluation."""
import json, random, math
from fractions import Fraction as Q
from pathlib import Path
from verify_tensor import read,check
P=Path(__file__).parent
BASE=P/'../../../fmm'
sources={
 'wells313Q':BASE/'.local/ref/matmul/7x7x9_m313_Q.json',
 'wells313F2':BASE/'.local/ref/matmul/7x7x9_m313_Z2.json',
 'witteveen314Z':BASE/'.local/ref/FastMatrixMultiplication/schemes/known/MerlijnW70_fmm_schemes/7x7x9_m314_ZT.json',
 'binary482':BASE/'.local/flywheel/9x9x9_m482_Z2.json',
 'integer486':BASE/'.local/ref/FastMatrixMultiplication/schemes/results/ZT/9x9x9_m486_ZT.json',
}
def blockmul(A,B):
    a,b,c,d=A;e,f,g,h=B
    return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
def blockplus(a,b,s=1):return tuple(x+s*y for x,y in zip(a,b,strict=True))
def choose(rows,f):
    acc=(0,)*4
    for i,c in f:acc=blockplus(acc,rows[i],c)
    return acc
def trials(dims,terms,ring):
    m,n,p=dims
    test=0
    for seed in range(3):
        rand=random.Random(920087+seed)
        A=[tuple(rand.randrange(-11,12) for _ in range(4)) for i in range(m*n)]
        B=[tuple(rand.randrange(-11,12) for _ in range(4)) for i in range(n*p)]
        A[0]=(0,1,0,0);B[0]=(0,0,1,0)
        assert blockmul(A[0],B[0])!=blockmul(B[0],A[0])
        F=[(0,)*4 for _ in range(m*p)]
        G=F.copy()
        for w,a,b,c in terms:
            z=blockmul(choose(A,a),choose(B,b))
            for u,v in c:
                k,i=divmod(u,m);F[i*p+k]=blockplus(F[i*p+k],z,w*v)
        for i in range(m):
            for k in range(p):
                for j in range(n):
                    G[i*p+k]=blockplus(G[i*p+k],blockmul(A[i*n+j],B[j*p+k]))
        if ring=='Q':assert F==G
        else:assert all((x-y)%int(ring)==0 for a,b in zip(F,G,strict=True) for x,y in zip(a,b,strict=True))
        test+=1
    return test
out={}
for name,f in sources.items():
    d,t,r,l,h=read(f)
    data=json.loads(f.read_text());a,b,c=(data[k] for k in ('u','v','w'))
    raw=[Q(z) for arr in (a,b,c) for v in arr for z in v if Q(z)]
    dirty_terms=sum(any(Q(z).denominator!=1 for v in row for z in v) for row in zip(a,b,c,strict=True))
    unprimitive=[]
    for j,(w,*fs) in enumerate(t):
        prem=w*math.prod(math.gcd(*(a for _,a in f)) for f in fs)
        if prem.denominator!=1:unprimitive.append(j)
    # Compatible modulo two after reduction of Q, and reject characteristic three for nonunit denominators.
    if name=='wells313Q':
        assert check(d,t,'2')['violations']==0
        try:check(d,t,'3')
        except ValueError as e:assert 'not a unit' in str(e)
        else:raise AssertionError('characteristic-three check accepted')
        assert len(raw)==9923 and sum(x.denominator!=1 for x in raw)==852
        assert dirty_terms==41 and len(unprimitive)==38
    elif name in ('witteveen314Z','integer486'):
        assert set(raw)=={-1,1}
    out[name]=dict(shape=d,inputs_ring=r,raw_denom_values=sorted({x.denominator for x in raw}),
         term_count=len(t),block_trials=trials(d,t,r),raw_coefficients_nonzero=len(raw),
         raw_noninteger_count=sum(x.denominator!=1 for x in raw),terms_with_noninteger_coef=dirty_terms,
         max_coeff=str(max(map(abs,raw))),ungaugeable_term_indices=unprimitive,
         declared_naive_addition_count=data['complexity'],hash=h)
with (P/'baseline_scope_result.json').open('x') as q:json.dump(out,q,indent=2);q.write('\n')
print(json.dumps({k:[o['block_trials'],o['raw_denom_values'],o['declared_naive_addition_count']] for k,o in out.items()}))

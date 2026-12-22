#!/usr/bin/env python3
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
import contextlib,io,json
from collections import defaultdict
with contextlib.redirect_stdout(io.StringIO()):
 from F593_materialize_stride2_masks import make,rows,D
p=Path(__file__).parent
config=json.loads((p/'F594_STRIDE3_Q0_MODE2.json').read_text())
P=config['perms']
def paths(node,d):
    if node is None:return
    t=node[0]
    for i,term in enumerate(make(t)):
        if d==1:yield (term,)
        else:
            for suff in paths(node[i+1],d-1):
                yield (term,)+suff
def allowed(a,b,mask):
    old=False
    for bit in (2,1,0):
        now=bool((mask>>(2*(a>>bit&1)+(b>>bit&1)))&1)
        if old and now:return False
        old=now
    return True
def factor(leg,chain):
    m={}
    for i,j in product(range(8),repeat=2):
        a,b=P[leg][i],P[(leg+1)%3][j]
        if not allowed(a,b,D[leg]):continue
        c=1
        for level,k in enumerate((2,1,0)):
            c*=chain[level][leg][2*(i>>k&1)+(j>>k&1)]
        if c:m[8*a+b]=c
    return m
terms=[]
for chain in paths(config['tree'],3):
    term=tuple(factor(g,chain) for g in range(3))
    if all(term):terms.append(term)
actual=defaultdict(Q)
raw_entries=0
for A,B,C in terms:
    for (a,x),(b,y),(c,z) in product(A.items(),B.items(),C.items()):
        actual[a,b,c]+=x*y*z;raw_entries+=1
actual={k:x for k,x in actual.items() if x}
expected={}
for i,k,j in product(range(8),repeat=3):
    if allowed(i,k,D[0]) and allowed(k,j,D[1]) and allowed(j,i,D[2]):
        expected[(8*i+k,8*k+j,8*j+i)]=Q(1)
assert actual==expected
hist=[0]*8
for A in terms:
    f=0
    for g,m in enumerate(A):
        if all(D[g]>>(2*(i//8&1)+(i%8&1))&1 for i in m):f|=1<<(2-g)
    hist[f]+=1

# Strict weight comparison against the exact F595 stride-2 optimum rho.
disc=1345
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def mul(x,y):return (x[0]*y[0]+disc*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def sub(x,y):return (x[0]-y[0],x[1]-y[1])
def nonnegative(x):
    a,b=x
    if a>=0 and b>=0:return True
    if a<0 and b<=0:return False
    if a>=0:return a*a>=disc*b*b
    return disc*b*b>=a*a
rho=(Q(45,2),Q(1,2))
four=[(3060,0),(-595,85),(-950,74),(750,6)]
w=[tuple(Q(t,3060) for t in four[f.bit_count()]) for f in range(8)]
score=(Q(0),Q(0))
for i,n in enumerate(hist):score=add(score,mul((Q(n),Q(0)),w[i]))
strict=sub(mul(mul(rho,rho),rho),mul(score,score))
assert strict!=(0,0) and nonnegative(strict)

tar=[sum(hist[f] for f in range(8) if f.bit_count()==k) for k in range(4)]
r={'q0_terms':len(terms),'q0_transition_counts':hist,'flags_by_cardinality':tar,
   'input_config':config,'expanded_coefficient_rows':raw_entries,'all_Brent_rows_verified':8**6,
   'target_nonzero_monomials':len(expected),'stride3_weight_in_qsqrt1345':[str(x) for x in score],
   'rho_cube_minus_score_square_in_qsqrt1345':[str(x) for x in strict],
   'remaining_phases_stride2_matrix':[r['M'] for r in rows]}
(p/'F596_STRIDE3_ROOT_EXACT.json').write_text(json.dumps(r,indent=1)+'\n')
(p/'F596_STRIDE3_ROOT_FMMQ.json').write_text(json.dumps([[[[i,str(x)] for i,x in u.items()] for u in t] for t in terms],separators=(',',':'))+'\n')
# Display numerical root of the conservative algebraic recurrence for easy comparison.
def root_side(x):
    a=18/(x*x-19);b=(12+14*a)/(x*x);c=(8+6*a)/(x*x)
    return sum(k*v for k,v in zip(tar,(1,a,b,c)))
lo,hi=5.0,7.0
for _ in range(90):
    m=(lo+hi)/2
    if m**3>root_side(m):hi=m
    else:lo=m
from math import log2
print(json.dumps({'terms':len(terms),'counts':hist,'physical_perm':P,'Brent_eq':8**6,
                  'root':(lo+hi)/2,'exponent':log2((lo+hi)/2),'stride2_exponent':.5*log2((45+disc**.5)/2)},indent=2))

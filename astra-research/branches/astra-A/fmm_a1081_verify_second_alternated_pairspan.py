"""Fresh physical expansion and exact projective/weighted comparison of six-helper seeds."""
from collections import Counter
import itertools,json
from pathlib import Path
from fractions import Fraction as Q
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
I=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
L=json.load(open('FMM-A1077-alternating-rational-pairspan-offset1.json'))
truth={(7*i+k,9*k+j,7*j+i):1 for i,k,j in itertools.product(range(7),range(7),range(9))}
def terms(A):
    return [tuple(tuple(Q(x)for x in A[k][j])for k in 'uvw')for j in range(len(A['u']))]
def weighted(T):
    v=[];c=Q(1)
    for t in T:
        s=next((x for x in t if x),None)
        if s is None:return None
        v.append(tuple(x/s for x in t));c*=s
    return tuple(v)+(c,)
def verify(T):
    C=Counter()
    for t in T:
        E=[[(i,x)for i,x in enumerate(v)if x]for v in t]
        for (i,u),(j,v),(k,w)in itertools.product(*E):C[i,j,k]+=u*v*w
    return len(C),sum(C[k]!=v for k,v in truth.items())+sum(bool(v)for k,v in C.items()if k not in truth)
U=terms(F);out=[]
for d in L:
    if not d['seed']:continue
    V=terms(json.load(open(d['seed'])))
    assert len(U)==len(V)==313
    S=I+d['helpers'];P=set(S)
    base=[U[i]for i in range(313)if i not in P]
    assert V[:293]==base
    W=Counter(weighted(U[i])for i in S);R=Counter(weighted(t)for t in V[293:])
    X=Counter(t[:3]for t in W.elements());Y=Counter(t[:3]for t in R.elements())
    last=weighted(U[S[-1]])
    raw,err=verify(V);assert err==0
    record=dict(seed=d['seed'],helper=d['helpers'][-1],helpers=d['helpers'],support_rows=raw,errors=err,
                changed_weighted=sum((W-R).values()),changed_projective=sum((X-Y).values()),
                sixth_weight_changed=last not in R,sixth_direction_changed=last[:3] not in Y)
    old=json.load(open(next(z['seed']for z in json.load(open('FMM-A993-widthsix-affine-deformations-offset0.json'))['results']if z['helpers']==d['helpers'])))
    P0=Counter(weighted(t)[:3]for t in terms(old)[293:]);record['changed_projective_since_A993']=sum((P0-Y).values())
    print(record,flush=True);out.append(record)
with Path('FMM-A1081-crossed-rational-second-seed-independent-physical.json').open('x')as file:
    json.dump(out,file,indent=2);file.write('\n')
print('TOTAL',len(out),flush=True)

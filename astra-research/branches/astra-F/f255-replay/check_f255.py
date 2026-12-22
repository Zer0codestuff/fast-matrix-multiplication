#!/usr/bin/env python3
from pathlib import Path
src=Path(__file__).parent.parent/'f247-replay'/'check_f247.py'
exec(compile(src.read_text().split('J=[3,5,7]',1)[0],str(src),'exec'))
def rankE(A):
    A=[list(a) for a in A];l=0
    for j in range(len(A[0])):
        i=next((i for i in range(l,len(A)) if A[i][j]),None)
        if i is None:continue
        A[l],A[i]=A[i],A[l];u=ginv(A[l][j]);A[l]=[gmul(u,x) for x in A[l]]
        for i in range(l+1,len(A)):
            u=A[i][j]
            if u:A[i]=[x^gmul(u,y) for x,y in zip(A[i],A[l])]
        l+=1
    return l
def sqs(a):return [a,gmul(a,a),gmul(gmul(a,a),gmul(a,a))]
def nu(a,b):
    return [gmul(aa,bb) for i,aa in enumerate(sqs(a)) for j,bb in enumerate(sqs(b)) if i!=j]
one=[]
for x,y,c in prod_tape():
    b=next(b for b in range(1,8) if tuple(trace(gmul(b,1<<i)) for i in range(3))==tuple(y))
    one.append((c,b))
K=[nu(a,b) for a,b in one]
assert rankE(K)==3
allowed={}
for a in range(1,8):
    allowed[a]=[b for b in range(8) if rankE(K+[nu(a,b)])==3]
    assert allowed[a]==[0]+[z for i,z in one if i==a]
T={}
for a in range(1,8):
    for b in range(1,8):
        s=0
        for u in range(1,8):
            if trace(gmul(a,u)) and trace(gmul(b,u)):s^=ginv(u)
        assert s==gmul(sqs(a)[2],sqs(b)[2])
print(json.dumps(dict(status='PASS',listed_pairs=one,nuisance_dimension=3,finite_row_options_tested=56,allowed=allowed,summed_defect_field_pair_identities=49),indent=2))

#!/usr/bin/env python3
from core import *
from compare import prior
from witness import emit
def kronecker(A,B):
    C=[]
    for a,b in zip(A,B,strict=True):
        m,n=a.shape[1:];p,q=b.shape[1:]
        x=np.einsum('tij,ukl->tuikjl',a,b).reshape(len(a)*len(b),m*p,n*q)
        C.append(x)
    return C
D0=load()
S0=next(x for x in D0 if x['file']=='known/section5/4x4x5-r61-perminov_cr233_fv93_cn452_ZT_reduced-efdf6db.json')
S1=next(x for x in D0 if x['file']=='known/section4/4x4x4-r49-perminov_cr159_fv100_cn474_ZT_reduced-2c050f4.json')
Z0,Z1=parse(S0),parse(S1)
assert len(Z0[0])==61 and len(Z1[0])==49
s=(16,16,20)
A=expanded((4,4,5),Z0);B=kronecker(Z1,Z0)
C,K=prior(20,D0,[((8,8,8),336,'D1047'),((8,12,12),720,'D1071'),((8,16,16),1248,'local'),((12,16,16),1824,'local')])
print('baseline',C[s],K[s],flush=True)
files=[]
for t,X in ((2928,A),(2989,B)):
    assert len(X[0])==t
    p=emit(X,s,f'{"certificate" if t==2928 else "control"}-mm16x16x20-rank{t}',
        dict(outer=SH if t==2928 else S1['file'],inner=S0['file'],catalogue_sha256=sh(CAT),styles=[0]*3))
    files.append(p)
o=HERE/'replay-receipt-cap20.json';o.write_text(json.dumps(files,indent=2)+'\n');print(o,sh(o))

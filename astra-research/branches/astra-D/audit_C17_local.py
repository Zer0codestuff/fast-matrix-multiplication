"""Independent exact replay of precisely the terms changed by each triangle bridge."""
from verify_tensor import read
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter,defaultdict
import math,csv,gzip,json,sys
D=Path(__file__).resolve().parent
F=D.parents[2]
C=D.parent/'astra-C'
S=json.load(gzip.open(F/'baselines.json.gz','rt'))
L={r['format']:r for r in csv.DictReader(open(F/'results.csv'))}
def counts(terms):
    C=Counter()
    for w,*fs in terms:
        nfs=[]
        for f in fs:
            h=math.gcd(*(a for _,a in f))
            if f[0][1]<0:h=-h
            nfs.append(tuple((i,c//h) for i,c in f));w*=h
        C[(w,*nfs)]+=1
    return C
results=[]
for q in sorted(C.glob('*triangle_bridge_Q.txt.gz')):
    shape,rank,*_=q.name.split('_'); orig=L[shape]
    x=F/'schemes'/(shape+'_m'+orig['products']+'_Q.txt.gz')
    sha1,a,sha2,b=None,None,None,None
    d,a,r,g,sha1=read(x);d2,b,r2,g2,sha2=read(q)
    assert d==d2 and len(a)==int(orig['products']) and len(b)==int(rank[1:]) and r==r2=='Q' and g==g2=='trace'
    assert sha1==orig['sha256_uncompressed']
    ca,cb=counts(a),counts(b)
    old,new=list((ca-cb).elements()),list((cb-ca).elements())
    den=math.lcm(*(w.denominator for w,*t in old+new))
    T=defaultdict(int)
    for sign,ts in ((-1,old),(1,new)):
        for w,A,B,Ca in ts:
            w=sign*int(w*den)
            for i,p in A:
                for j,q0 in B:
                    u=w*p*q0
                    for k,v in Ca:T[i,j,k]+=u*v
    nnz=sum(map(bool,T.values()));assert not nnz
    vals={source:r[3] for source,arr in S['ranks'].items() for r in arr if tuple(r[:3])==d}
    u=int(orig['reference']); local=int(orig['products'])
    row=dict(file=q.name,shape=list(d),source_hash=sha1,new_hash=sha2,prior_local=local,prior_snapshot_reference=u,
        new=len(b),prior_snapshot_direct=vals,changed_old_terms=len(old),changed_new_terms=len(new),sparse_entries_touched=len(T),
        changed_tensor_bad_entries=nnz,local_improvement=local-len(b),snapshot_improvement=u-len(b),distinct_old=len(ca)==len(a),distinct_new=len(cb)==len(b))
    results.append(row)
(D/'audit_C17_local_result.json').write_text(json.dumps(results,indent=2)+'\n')
for x in results: print(x)

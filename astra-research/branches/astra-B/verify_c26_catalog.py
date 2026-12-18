"""Cross-check compiled C26/C27 tensors with the independently pinned catalog."""
import random,gzip,sys,json,hashlib
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
from c26_circuit import compile

catalog={
 (14,'c26'):('22x28x28_m9116_C22_axis0_joint3-CthenA_Q.txt.gz','a8839d5df3c29addbc56187303b58aef2a746572c60455157a087d0f261c9cae',0),
 (20,'c26'):('34x40x40_m25360_C22_symbolic_gauges2_Q.txt.gz','bf002412c82d243432d7e3db6e2386768a2be70eef1e9ddcfbf749fdd2ebe091',0),
 (19,'homogeneous'):('31x38x38_m21750_C22_seventh-0-16-row_Q.txt.gz','30a53904fe5a8176a1fe2b8e804e18d842051835f6d87d334cbe65d6888e48d3',0),
 (20,'mixed'):('39x40x34_m25207_C22_seventh-1-22-row_Q.txt.gz','78574c2db34c9c5dba37311bc950a2bd8aa4656f1423781f274d2fea4b413eef',1),
}
def run(d,variant):
 shape,T,out,W,syn,front=compile(d,variant)
 file,sha,p0=catalog[d,variant];path=Path('../astra-C')/file
 with gzip.open(path,'rb') as f:assert hashlib.file_digest(f,'sha256').hexdigest()==sha
 r=len(W);rng=random.Random(63126+d);result=[]
 for n in range(2):
    v=[[F(rng.randint(-6,7),rng.randint(1,8)) for _ in range(c.n)] for c in T]
    Y=[c.evaluate(x,o) for c,x,o in zip(T,v,out,strict=True)]
    A=Counter(w*a*b*c for w,a,b,c in zip(W,*Y,strict=True));B=Counter()
    perm=[(j+p0)%3 for j in range(3)]
    with gzip.open(path,'rt') as f:
        assert f.readline().strip()=='FMMQ1 '+' '.join(str(shape[i]) for i in perm)+f' {r}'
        for line in f:
            a=list(map(int,line.split()));w=F(*a[:2]);j=2
            for p in perm:
                end=j+1+2*a[j];w*=sum(v[p][i]*x for i,x in zip(a[j+1:end:2],a[j+2:end:2],strict=True));j=end
            assert j==len(a);B[w]+=1
    assert sum(B.values())==r
    agree=sum((A&B).values());assert sum(x*n for x,n in A.items())==sum(x*n for x,n in B.items())
    # Pencil eigenbases need not be identical. Non-pencil raw products are exact line-for-line
    # after weighting, so at most the fixed pencil support can differ after multiset alignment.
    cap=11 if variant=='mixed' else 12
    assert agree>=r-cap,(d,variant,r,agree)
    result.append(agree);print(d,variant,'paired products',agree,'of',r,flush=True)
 x=dict(d=d,variant=variant,shape=shape,products=r,paired_multiset_counts=result,source=file,sha256_uncompressed=sha)
 Path(f'C26-CATALOG-AUDIT-d{d}-{variant}.json').write_text(json.dumps(x,indent=2)+'\n');print(x,flush=True)
if __name__=='__main__':run(int(sys.argv[1]),sys.argv[2])

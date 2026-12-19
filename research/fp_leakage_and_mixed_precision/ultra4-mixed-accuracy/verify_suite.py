"""Independent exact leaf-by-leaf replay of all universal precision-isolating pairs."""
from pathlib import Path
from fractions import Fraction as Q
import hashlib,json,gzip,itertools,runpy,sys
P=Path(__file__).resolve().parent
load=runpy.run_path(str(P.parent/'ultra4-leakage'/'replay.py'))['load']
rnd0=runpy.run_path(str(P.parent/'ultra4-deterministic-zero'/'check.py'))['round_normal']
def verify():
    N=2**20
    D=json.loads(gzip.decompress((P/'universal_suite.json.gz').read_bytes()))
    A={name:(t,n)for name,t,n in load()if name in D}
    assert D.keys()==A.keys() and len(D)==2
    count=0;products=0
    for name,o in D.items():
        (U,V,W),(m,n,p)=A[name];K={}
        assert not o['failures'] and len(o['pairs'])==2*m*p
        for key,d in o['pairs'].items():
            mode,g=map(int,key.split('/'));k,i=divmod(g,m);z=d['support'];norm0=tuple(d['target'])
            assert 0<=g<m*p and mode in (0,1) and (z//n!=i if not mode else z%p!=k)
            L,R=(U,V)if not mode else(V,U)
            sigs=[]
            for l,r,w in zip(L,R,W):
                if not l[z]or not w[g]:continue
                first=next(v for v in r if v)
                sigs.append((l[z],tuple(r),w[g],first if tuple(q*first for q in r)==norm0 else 0))
            assert sum(a*w*c for a,_,w,c in sigs)==d['unrounded_group_sum']!=0
            assert set(d['case_by_precision'])==set(map(str,range(2,12)))
            lo=[]
            for key2,q in d['case_by_precision'].items():
                pr=int(key2);ii=q['pivot'];Z=q['mid']
                assert len(norm0)==len(Z) and len(norm0)==len(R[0]) and abs(norm0[ii])==1
                A0=[Q(x-int(j==ii)*norm0[ii],N)for j,x in enumerate(Z)]
                A1=[Q(x+int(j==ii)*norm0[ii],N)for j,x in enumerate(Z)]
                # All input words and all partial integer encoder sums fit exactly in FP64.
                assert all(Q(float(x))==x and abs(x)<2 for x in A0+A1)
                maxnorm=max(map(abs,A0+A1));assert maxnorm==Q(q['max_norm'],N)
                gap=Q(q['gap'],N)
                for a,r,w,c in sigs:
                    x=a*sum(d*x for d,x in zip(r,A0)if d)
                    y=a*sum(d*x for d,x in zip(r,A1)if d)
                    assert all(not x or Q(1,16384)<=abs(x)<=65504 for x in (x,y))
                    for pp in range(2,12):
                        delta=rnd0(y,pp)-rnd0(x,pp)
                        assert delta==(a*c*gap if pp==pr else 0)
                        products+=2
                lo.append(gap/(2*maxnorm));count+=1
            L0=Q(*d['gap_floor']);assert L0==min(lo)
            K.setdefault(mode,[]).append(L0)
        print(name, [(len(K[k]),float(min(K[k])))for k in (0,1)])
    assert count==2520
    print(count,'independent witness-pair checks;',products,'exact scalar rounds')
if __name__=='__main__':verify()

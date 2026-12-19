"""Exact deterministic amplitude certificates for ternary fixed kernels."""
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter
import json,itertools,runpy,sys,math
P=Path(__file__).resolve().parent
load=runpy.run_path(str(P.parent/'ultra4-leakage'/'replay.py'))['load']
from exposures import LOG_LO,qr
def canon(v):
    assert all(x in (-1,0,1)for x in v)
    u=next(x for x in v if x)
    return tuple(u*x for x in v),u
def output(T,n):
    m,s,p=n;U,V,W=T;out=[];partials_all=[]
    for mode in (0,1):
        # If B is the sparse side, group right (previous left) factors.
        left,right=(U,V)if not mode else (V,U)
        grouped=[canon(v)for v in right];outs=[]
        for i,k in itertools.product(range(m),range(p)):
            g=k*m+i
            trials=[];sum_squares=0
            for z in range(len(left[0])):
                wrong=(z//s!=i)if not mode else(z%p!=k)
                if not wrong:continue
                D=Counter()
                for u,(v,sign),w in zip(left,grouped,W):
                    if u[z] and w[g]:D[v]+=u[z]*sign*w[g]
                for v,a in D.items():
                    if a:
                        b=sum(map(abs,v));trials.append((b,b*abs(a),z,a))
            if trials:
                worst=max((b,z,a,q)for b,q,z,a in trials)
                worst_uniform=max((q,z,a,b)for b,q,z,a in trials)
                outs.append([g,list(worst),list(worst_uniform)])
        out.append(outs)
    r=len(U);bound=m*p-r//s
    assert min(map(len,out))>=bound
    # General K for an arbitrary (possibly nonternary) decomposition
    # uses an off-row support Frobenius estimate before the Cauchy sum.
    for mode in (0,1):
        summed=0
        for u,v,w in zip(U,V,W):
            A=Counter()
            for q,c in enumerate(u if mode==0 else v):
                if c:A[q//s if mode==0 else q%p]+=1
            X=Counter()
            for q,c in enumerate(w):
                if c:X[q%m if mode==0 else q//m]+=1
            c=sum(a*b for i,a in A.items()for j,b in X.items()if i!=j)
            root=math.isqrt(c);summed+=root+(root*root<c)
        partials_all.append(summed)
    return {'products':r,'outputs':m*p,'universal_min_dirty':bound,
            'nonzero_row_column_outputs':list(map(len,out)),
            'all_bad_outputs_min_union_norm':[
                min(x[1][0]for x in q) for q in out
            ],'all_bad_outputs_min_uniform_norm':[
                min(x[2][0]for x in q) for q in out
            ],'worst_normalized_min_union_norm':[max(x[1][0]for x in q)for q in out],
            'worst_normalized_min_uniform_norm':[max(x[2][0]for x in q)for q in out],
            'exact_per_output':out,'support_frobenius_ceil_sum':partials_all}
def main():
    A={name:output(T,n)for name,T,n in load()if not name.startswith('Wells')}
    for name,e in A.items():
        print(name,e['nonzero_row_column_outputs'],e['all_bad_outputs_min_union_norm'],e['all_bad_outputs_min_uniform_norm'],
              e['worst_normalized_min_union_norm'],e['worst_normalized_min_uniform_norm'],e['support_frobenius_ceil_sum'])
    f=P/'amplitude.json'
    if '--verify' in sys.argv:assert json.loads(f.read_text())==A
    else:f.write_text(json.dumps(A,indent=2)+'\n')
if __name__=='__main__':main()

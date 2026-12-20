"""Check an exact global native pair relation with weights recovered on a masked witness."""
from pathlib import Path
from collections import Counter,defaultdict
from itertools import product
from fractions import Fraction as F
import sys,json,time
from compile_E35_odd_steiner import build_map,rebase,explicit_completion,raw_module,trace
from complete_fmm_crop import rows
from install_E51_column_aggregate import normalize
from E35_masked_pair_gram_probe import apply
from E35_masked_pair_dense_lift import verify_pair
from E35_odd_triangle_star_potential_materialize import verify

def coeff(tag,d):
    k,V,b=tag;t=d-2
    if k=='cube':return 1
    if k=='tri':return -1
    if k=='edge':return -int(b in (3,10))
    if k=='vert':return t*int(b in (1,4))
    if k=='boundary':
        if b in (0,1,23):return 1
        if b in (2,3,8,9,10,11,27):return -1
        if b in (4,5,6,7,12,13,20):return t
        if b==16:return -t
    if k=='center':return {2:-1,5:1}.get(b,0)
    return 0
def run(d,cuts=(0,1),export=False):
    n=2*d+1;t0=time.monotonic();P,Q=rebase(n);Fill,S=explicit_completion(n,cuts);S=tuple(S);K=raw_module(n,False);tags=tuple(t for _,A in trace(K,d)for t in A)
    D0=[];raw=[];T={};src=[];nonactive=[];gdiff=[]
    for k in range(3):
        U,V=build_map(n,k,S,Fill,P,Q,True,True,set(),tuned=True,fused=False,free_gamma=k==1);R=rows(U)
        if k==1:
            Q0=[R(x)for x in V];h=S[1]*S[2];gdiff=[W.get(h,F(0))for W in Q0]
            raw.append([{i:v for i,v in W.items()if i!=h}for W in Q0])
        else:raw.append([R(x)for x in V])
    mismatch=[]
    for tag,W,z in zip(tags,zip(*raw,strict=True),gdiff,strict=True):
        if z!=coeff(tag,d):mismatch.append((tag,str(z),coeff(tag,d)))
        if not W[0]or not W[2]:continue
        L=[normalize(H)for H in W];A,C=L[0][0],L[2][0]
        if W[1]:
            if coeff(tag,d):T[len(src)]=F(coeff(tag,d))*A*C
            src.append((A*C*L[1][0],tuple(tuple(X)for _,X in L)))
        elif coeff(tag,d):
            nonactive.append(tag)
    yes,r,h=verify_pair(src,1,T);J=dict(shape=S,d=d,cuts=cuts,original=len(src),support=len(T),terms_checked=h,coefficient_pairs=r,pair_identity=yes,free_already_zero=nonactive,derivative_mismatches=len(mismatch),derivative_sample=mismatch[:15],seconds=time.monotonic()-t0);print(J,flush=True)
    if yes and export:
        j=min(T);M=tuple(tuple()for _ in range(3));V=apply(src,1,[(j,[(i,-v/T[j])for i,v in T.items()if i!=j])])
        name='x'.join(map(str,S))+f'_m{len(V)}_Q_B-E35-ODD-TWO-DEFECT-GLOBAL-PAIR'
        ext=verify(S,V,name,M);J.update(physical=ext,rank=len(V),A_holes=[],B_holes=[],C_holes=[],raw_coefficients='coeff in E35_odd_two_defect_global_pair.py',pivot=j,exact_normalized_relation=[(i,str(c))for i,c in sorted(T.items())])
        Path(name+'-certificate.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v for k,v in J.items()if k!='exact_normalized_relation'},flush=True)
    return J
if __name__=='__main__':run(int(sys.argv[1]),tuple(map(int,sys.argv[2]))if len(sys.argv)>2 and not sys.argv[2].startswith('--')else (0,1),'--export'in sys.argv)

"""Rebuild eigenvalue/local certificates for the disjoint r=3 block, and test the old 9125."""
from collections import Counter
from fractions import Fraction as F
from math import comb
import gzip,hashlib,json,sys
from pathlib import Path
from C22_pair_optimize import wire_read,normalize,dense,add
from C22_pencil_fallback import run_pencil,regular,spM,asF
from lita_pencil4 import chart_mat
from lita_exact_block_rank import read,write,BASE,OLD
from lita_triangle_bridge import tensor
import sympy as sp

def stage_ids(rawids,opts):
    ids=list(rawids)
    for key in opts:
        Z=json.load(open(BASE/key));gone=set(Z['terms_removed']);ids=[v for j,v in enumerate(ids) if j not in gone]
    return ids

def old_final_ids(rawids):
    rf=BASE/'22x28x28_m9131_raw_C22_Q.txt.gz';_,D=wire_read(rf);old=json.load(open(BASE/'C-FMM-23-C22-old-relations.json'))
    for r in old:
        a,i,v=r['factor'],r['pivot'],dict(r['relation']);src=D[i];z=dense(src[1+a]);w=src[0]/v[i]
        for k,g in v.items():
            X=list(D[k]);Y={i:x*X[0] for i,x in dense(X[1+a]).items()};add(Y,z,-w*g);X[1+a],X[0]=normalize(Y);D[k]=tuple(X)
    return [v for i,v in enumerate(rawids) if D[i][0]]

def check(file,ids,site,tag=""):
    dims,D=read(file);assert len(D)==len(ids)
    n=dims[1];d=n//2;off=16*comb(d+1,3)+12*d*(d-1)-6+26*site
    I=[off+i for i in [14,16,15,23,0]];lookup={k:i for i,k in enumerate(ids)}
    if not all(i in lookup for i in I):return dict(input=file.name,site=site,missing=[i for i in I if i not in lookup])
    J=[lookup[i] for i in I];V=[(D[i][0],D[i][3],D[i][1],D[i][2]) for i in J]
    T,B=chart_mat(None,V);l=tuple(map(len,B)); ans,status='n/a','n/a';M,N=map(spM,T)
    if l[0]==2 and l[1]==l[2]:
        x=sp.Symbol('x');ans=sp.factor((M+x*N).det());
        for a in range(M.cols+1):
            A=M+a*N
            if A.det():break
        else:a=None
        Q=(A.inv()*N).eigenvals() if a is not None else {}
    else:Q={};a=None
    Z,_,status=run_pencil(V)
    out=dict(input=file.name,site=site,offsets=I,positions=J,local_dims=l,det_M_plus_xN=str(ans),nonsingular_slice_parameter=a,eigenvalues={str(k):v for k,v in Q.items()},status=status)
    if Z:
        assert tensor(V)==tensor(Z);O=[t for i,t in enumerate(D) if i not in J]+[(w,b,c,a) for w,a,b,c in Z];
        pth=BASE/f'{dims[0]}x{dims[1]}x{dims[2]}_m{len(O)}_C22_target_r{site}_from{len(D)}{tag}.txt.gz'
        if 'full_from' not in file.name and not pth.exists():write(pth,dims,O)
        out.update(rank=len(O),file=pth.name,raw_terms=V,replacement=Z)
    return out

if __name__=='__main__':
    raw=json.load(open(BASE/'C-FMM-23-C22-raw-ids.json'));patch=json.load(open(BASE/'C-FMM-23-C22-patched-ids.json'))
    opts=('C-FMM-23-optimize-from9130-axis2.json','C-FMM-23-optimize-CthenA-axis0.json')
    post=stage_ids(patch,opts);old=old_final_ids(raw)
    tasks=[(BASE/'22x28x28_m9130_patched_C22_Q.txt.gz',patch,3),(BASE/'22x28x28_m9125_C22_axis0_CthenA_Q.txt.gz',post,3),(OLD/'schemes/22x28x28_m9125_Q.txt.gz',old,2),(OLD/'schemes/22x28x28_m9125_Q.txt.gz',old,3)]
    out=[]
    for task in tasks:
        z=check(*task);out.append(z);print({k:v for k,v in z.items() if k not in ('raw_terms','replacement')},flush=True)
    with (BASE/'C-FMM-23-targeted-pencils.json').open('x') as q:json.dump(out,q,default=str,indent=2);q.write('\n')

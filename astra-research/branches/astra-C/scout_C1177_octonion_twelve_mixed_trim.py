#!/usr/bin/env python3
"""Numerical only: 12 mixed subpackets remain after C1175/76; try an 11-product replacement."""
import argparse,json
from pathlib import Path
import numpy as np
import scout_C1165_six_tangent_sites_rank11 as f
from scout_C1162_octonion_unlinked_tangent_compression import start
from scout_C1175_octonion_mixed_packet_atlas import atoms

def startcase(A,V,L,slots,cnt,delete,tt):
 J=[i for i in slots if i<7];l=[i-7 for i in slots if i>=7];
 assert len(J)==5 and len(l)==2
 X=A[:,:,J];U=V[:,:,J];L0=L[:,:,l];rng=np.random.default_rng(1177+sum(slots))
 if cnt==5:R=np.delete(L0,delete%2,axis=2);return (*X,*U,*R)
 T=J[delete%5:]+J[:delete%5];keep=T[:cnt];cut=T[cnt:];s=tt;kk=(2*s)**(-1/3)
 P=kk*(A[:,:,cut]+s*V[:,:,cut]);M=kk*(A[:,:,cut]-s*V[:,:,cut]);M[0]*=-1
 RR=np.concatenate([P,M,L0],axis=2);j=(delete//5)%RR.shape[-1]
 return (*A[:,:,keep],*V[:,:,keep],*np.delete(RR,j,axis=2))

if __name__=='__main__':
 pa=argparse.ArgumentParser();pa.add_argument('--loops',type=int,default=3);a=pa.parse_args()
 at=atoms();rg=np.random.default_rng(1177);R=json.loads(Path('C-FMM-1176-MIXED-PACKET-COMMON-IMAGES-12.json').read_text());W,V,L=start()
 f.N=8;f.E=np.eye(8);f.I=np.eye(512); RR=[]
 for z in R:
    if z['certificate']:continue
    c=z['case'];slots=c['atoms']; T=(at[slots].sum(axis=0)/16).reshape(512);Best=None
    for nt in (5,4,2,0):
        for trial in range(a.loops):
            X=startcase(W,V,L,slots,nt,trial, (.14,.32,.61)[trial%3]);assert 2*X[0].shape[1]+X[6].shape[1]==11
            if trial>1:X=tuple(q+.015*trial*rg.standard_normal(q.shape) for q in X)
            if nt==5:assert np.linalg.norm(f.val(X)-T)>1e-6
            er,X,ng,sg=f.fit(X,T,560)
            if Best is None or er<Best:
                Best=er;np.savez(f'C-FMM-1177-WIP-MIXED-{c["mask"]}.npz',W=np.array(X[:3]),V=np.array(X[3:6]),L=np.array(X[6:]),residual=er,nt=nt)
            RR.append(dict(mask=c['mask'],budget=c['budget'],nt=nt,trial=trial,residual=er,accepted=ng,smin=sg,max_entry=max(float(abs(z).max(initial=0)) for z in X)))
            if er<1e-10:print(RR[-1],flush=True);break
        if er<1e-10:break
    print(c['mask'],Best,flush=True)
    Path('C-FMM-1177-WIP-MIXED11-TRIM.json').write_text(json.dumps(RR,indent=2)+'\n')
    if er<1e-10:break

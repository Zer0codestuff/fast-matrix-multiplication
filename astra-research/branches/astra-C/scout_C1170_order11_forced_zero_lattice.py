#!/usr/bin/env python3
"""Exact integer phase lattice and real logarithmic magnitude lattice diagnostics."""
from itertools import product
import json
from pathlib import Path
from scout_C1169_order11_support_and_phase import phvec,rat_zero_forces

def hermite(L,b):
    M=[list(r)+[v] for r,v in zip(L,b)]; cols=len(M[0])-1;k=0;inds=[]
    for j in range(cols):
        i=next((i for i in range(k,len(M)) if M[i][j]),None)
        if i is None:continue
        M[i],M[k]=M[k],M[i]
        for i in range(k+1,len(M)):
            while M[i][j]:
                assert M[k][j]
                q=M[i][j]//M[k][j]
                M[i]=[x-q*y for x,y in zip(M[i],M[k])]
                if M[i][j]:M[k],M[i]=M[i],M[k]
        if M[k][j]<0:M[k]=[-x for x in M[k]]
        inds.append(j); k+=1
    consistent=all(not (v[-1]&1) for v in M[k:])
    return M[:k],inds,consistent

def entail(M,J,r):
    r=list(r);b=0
    for a,j in zip(M,J):
        q,s=divmod(r[j],a[j]);
        if s:return None
        b+=q*a[-1];r=[x-q*y for x,y in zip(r,a)]
    if any(r):return None
    return b%2

if __name__=='__main__':
 from scout_C1167_octonion_torus_signatures import split,signatures
 T,_,_,mat=split();_,sig=signatures(11,mat);out=[]
 for key,ww in sorted(sig.items()):
    tr=[q for q in product(range(8),repeat=3) if q<tuple(t^1 for t in q) and sum(ww[i][q[i]] for i in range(3))%11==0];ZR=[phvec(q)[:12] for q in tr if not T[q]]
    FH,pp,ok=hermite(ZR,[1]*len(ZR));ma=[[abs(a) for a in v] for v in ZR];res=[]
    for q in tr:
        if not T[q]:continue
        r=phvec(q)[:12];abs_entail=rat_zero_forces(ma,[abs(a) for a in r]);parity=entail(FH,pp,r);
        if abs_entail and parity==1:res.append(q)
    out.append(dict(key=key,witnesses=res,zero_system_consistent=ok,phase_rank=len(FH),zeros=len(ZR)))
    print(out[-1])
 Path('C-FMM-1170-ORDER11-FORCED-ZERO.json').write_text(json.dumps(out,indent=2)+'\n')

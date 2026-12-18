#!/usr/bin/env python3
'''Exact degree-two contraction fingerprints vs audited standards in the locally pinned public catalog.'''
from audit_integrality import read_sms,transpose,counts,target,bz2,re
from residual_public_rank16_ambient_axis_emit import sig
from fractions import Fraction as F
from pathlib import Path
import json,sys
D=Path(__file__).resolve().parent

def main():
    n='4x4x4_48_201';Q=target();B0=json.loads((D/'rank48_isotopy_certificates.json').read_text());F0=[]
    for t in B0:
        N=t['variant']
        if not t['standard_brent_verified']:continue
        if N=='Lille reference tensor':
            x=bz2.decompress((D/'lille_4x4x4_tensor.mpl.bz2').read_bytes()).decode().split('Tensor:=TriadSet([',1)[1]
            M=[[F(v) for v in re.findall(r'-?\d+(?:/\d+)?',r)] for r in re.findall(r'Matrix\(4,\s*4,\s*\[\[([\s0-9,\[\]/-]+)\]\]\)',x)[:144]]
            assert len(M)==144 and all(len(a)==16 for a in M);T=[M[i:i+3] for i in range(0,144,3)]
        else:
            L,R,P=[read_sms(D/(N+f'_{k}.sms')) for k in ('L','R','P')];T=[[L[i],R[i],transpose([P[j][i] for j in range(16)])] for i in range(48)]
        if counts(T)!=Q:T=[[a,b,transpose(c)] for a,b,c in T]
        assert counts(T)==Q
        F0.append((N,sig([(F(1),t) for t in T])))
    out=[];new=[]
    for i,z in enumerate(json.loads((D/(n+'_public_rank16_ambient_axis_specializations.json')).read_text())):
        S=sig([(F(a),T) for a,T in z['factor_weights']]);same=[k for k,T in F0 if S==T];eq_new=[j for j,T in enumerate(new) if S==T];new.append(S)
        witness={}
        for k,T in F0:
            if k not in same:
                x=min(x for x in set(S)|set(T) if S[x]!=T[x]);witness[k]=[x,T[x],S[x]]
        out.append({'sample':i,'axis':z['axis'],'parameter':z['parameter'],'not_distinguished':same,'signature_difference':witness,'same_new_fingerprint':eq_new})
        print('sample',i,'separated from',len(witness),'of',len(F0),'pinned public entries','same public',same,'same new fingerprint',eq_new,flush=True)
    (D/(n+'_public_rank16_ambient_catalog_comparison.json')).write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main()

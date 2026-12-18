#!/usr/bin/env python3
'''Replay all dyadic-optimal points and compare termwise to audited catalog data.'''
from pathlib import Path
from fractions import Fraction as F
from math import gcd,lcm
import gzip,json,re,bz2,sys
from residual_public_rank16_ambient_axis_emit import verify,sig
from audit_integrality import read_sms,transpose,counts,target
from verify_residual_rational_curve import fmmrow
D=Path(__file__).resolve().parent

def termsig(T):
    X=[]
    for q,U in T:
        f=[]
        for w in U:
            a=lcm(*(x.denominator for x in map(F,w)));v=[int(F(x)*a) for x in w];b=gcd(*v);assert b
            if next(c for c in v if c)<0:b=-b
            q*=F(b,a);f.append(tuple(c//b for c in v))
        X.append((q,tuple(f)))
    return sorted(X)

def main():
    n='4x4x4_48_201';R=json.loads((D/(n+'_residual_8cube.json')).read_text());A=json.loads((D/(n+'_public_rank16_dyadic_only_specializations.json')).read_text());Q=target();B0=json.loads((D/'rank48_isotopy_certificates.json').read_text());B={}
    for t in B0:
        label=t['variant']
        if not t['standard_brent_verified']:continue
        if label=='Lille reference tensor':
            x=bz2.decompress((D/'lille_4x4x4_tensor.mpl.bz2').read_bytes()).decode().split('Tensor:=TriadSet([',1)[1]
            M=[[F(v) for v in re.findall(r'-?\d+(?:/\d+)?',r)] for r in re.findall(r'Matrix\(4,\s*4,\s*\[\[([\s0-9,\[\]/-]+)\]\]\)',x)[:144]]
            assert len(M)==144;T=[M[i:i+3] for i in range(0,144,3)]
        else:
            L,R0,P=[read_sms(D/(label+f'_{k}.sms')) for k in ('L','R','P')];T=[[L[i],R0[i],transpose([P[j][i] for j in range(16)])] for i in range(48)]
        if counts(T)!=Q:T=[[a,b,transpose(c)] for a,b,c in T]
        assert counts(T)==Q
        B[label]=termsig([(F(1),u) for u in T])
    N=[];NEW=[]
    for i,w in enumerate(A):
        for x,V in w['dyadic_specializations']:
            if x=='0':continue
            T=[None]*48
            for j,u in zip(R['frozen_ids'],R['frozen_tensor_factorization']):T[j]=(F(1),[[int(v) for v in z] for z in u])
            for j,(q,f) in zip(R['residual_ids'],V):T[j]=(F(q),[[sum(a*b for a,b in zip(row,v)) for row in E] for E,v in zip(R['ambient_integer_embeddings'],f)])
            verify(T);P=termsig(T);T=[(q,[list(v) for v in f]) for q,f in P]
            same=[k for k,u in B.items() if u==P];meq=[j for j,u in enumerate(NEW) if u==P]
            NEW.append(P)
            print('axis',i,'parameter',x,'exact full match vs pinned entries',same,'same new terms',meq,flush=True)
            f=D/(n+'_verified_dyadic_axis_rank48_'+str(i)+'_FMMQ1.txt.gz')
            with gzip.open(f,'wt') as f0:
                f0.write('FMMQ1 4 4 4 48\n')
                for q,U in T:f0.write(fmmrow([[F(x) for x in v] for v in U],q)+'\n')
            N.append({'axis':i,'parameter':x,'matches_catalog_exactly':same,'same_new_terms':meq,'factor_weights':[(str(q),u) for q,u in T]})
    (D/(n+'_public_rank16_dyadic_only_ambient_export.json')).write_text(json.dumps(N,separators=(',',':'))+'\n')
if __name__=='__main__':main()

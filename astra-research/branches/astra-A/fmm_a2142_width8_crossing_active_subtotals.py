#!/usr/bin/env python3
'''Identify actual open physical subtotals after subtracting unchanged packets.'''
from pathlib import Path
from itertools import product
import argparse,json
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2017_KW25_binary_pin_frontier import enc,basis,pin
from fmm_a2018_KW25_binary_full_shell import tensor,compact,test,check
from fmm_a2126_width8_schema_helper import projected_archive


def mask(I):return sum(1<<j for j in I)

def main():
 p=argparse.ArgumentParser();p.add_argument('--tag',default='scan0');Q=p.parse_args()
 source,F=next(load());F=list(map(enc,F));E=json.load(open('FMM-A2052-KW-nonuniform-all-field-flip-certificate-result.json'));assert source==E['source'];P=E['packets'];M=[]
 for h in range(3):
    B={}
    for i,G in enumerate(P):
        H={0}
        for j in E['bases'][i][h][0]:
            x=F[G[j]][h];H|={v^x for v in H}
        for x in H-{0}:B[x]=i
    M.append(B)
 signatures=[tensor([F[i]for i in G])for G in P]
 V=[];known={}
 for name in ('FMM-A2061-KW-full-binary-native-one-plus-shell-result.json','FMM-A2115-six-crossing-actual-subtotals-result.json'):
    J=json.load(open(name))
    if 'certificates' in J:Z=[I for I,x in J['certificates']if x[-1]]
    else:Z=[I for I,q,d,r in J['rows']if q]
    for I in Z:known[mask(I)]=(name,I)
 A=json.load(open('FMM-A2128-scan1-width8-packet-escape-result.json'))['rows'];C={};exact=[]
 for z in A:
    if z['width']<=153:continue
    C0,T,X,Y,E0=projected_archive(Path(z['file']));T=[(a,b,sum((w>>(6*i+j)&1)<<(6*j+i)for i,j in product(range(6),repeat=2)))for a,b,w in T if all((a,b,w))]
    B=[[]for G in P];cross=[]
    for t in T:
        I=[N.get(v,-1)for N,v in zip(M,t)]
        if I[0]>=0 and len(set(I))==1:B[I[0]].append(t)
        else:cross.append(t)
    S=[p for p,G in enumerate(P)if tensor(B[p])!=signatures[p]]
    m=mask(S);A0=[F[i]for p in S for i in P[p]];B0=cross+[t for p in S for t in B[p]]
    assert tensor(A0)==tensor(B0)
    if m not in C:
        r0=len(A0);s0=next((x for x in known if x&m==m),0)
        if s0:proof=['certified superset',known[s0]];D0=[];rest=[]
        else:
            pins,rest=pin(A0);T0,D0=compact(tensor([A0[j]for j in rest]));proof=check(T0,D0,len(rest)) if rest else ['all pins'];
            # Keep the largest new constructive maps uncompressed here:
            # a cost gap is a task, never interpreted as an improvement.
        C[m]=dict(active=S,old=r0,proof=proof,residual_dims=D0,residual_n=len(rest));
    x=dict(input=z,active=S,new_width=len(B0),old_width=len(A0),proof_done=bool(C[m]['proof']));V.append(x)
    if not C[m]['proof']:exact.append((x,A0,B0))
 O=sorted(C.values(),key=lambda z:(bool(z['proof']),z['residual_n'],z['old']))
 print('distinct active supports',len(C),'unclosed',len([x for x in O if not x['proof']]),'actual chart counts',len(V),flush=True)
 for x in O[:12]:print(x,flush=True)
 R=sorted(exact,key=lambda x:(len(x[1]),len(x[2]),-x[0]['input']['cross']))
 for i,(x,A0,B0) in enumerate(R[:20]):
    Path(f'FMM-A2142-{Q.tag}-open-subtotal-{i}.json').write_text(json.dumps(dict(metadata=x,A=A0,B=B0),separators=(',',':'))+'\n')
 Path(f'FMM-A2142-{Q.tag}-active-subtotals-result.json').write_text(json.dumps(dict(source=source,closures=O,charts=V),separators=(',',':'))+'\n')
if __name__=='__main__':main()

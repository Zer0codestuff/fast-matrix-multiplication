#!/usr/bin/env python3
'''Actual alternate projected chart seeds for the two native compact timed cores.'''
from pathlib import Path
from itertools import product
import argparse,json,subprocess,sys,hashlib,time
from fractions import Fraction as Q
from fmm_a2143_open_subtotal_compact_witnesses import coord,soft
from fmm_a2018_KW25_binary_full_shell import tensor


def main():
 p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=65);Q0=p.parse_args();u=time.monotonic()
 R=json.load(open('FMM-A2150-actual-rational-compact-cores-result.json'));A=json.load(open('FMM-A2143-open-subtotal-compact-jobs.json'))['jobs'];B=json.load(open('FMM-A2146-open-direct-components-jobs.json'));O=[];L=[]
 for T,J in zip(R,B):
    n=T['k'];d=T['dims'];F=[[list(map(int,r))for r in t]for t in T['terms']];ref=dict(n=d,m=n,**{h:[t[i]for t in F]for i,h in enumerate('uvw')});P=A[J['source_job']];S=tuple(P['active']);I=J['old_idx'];G=P['terms'];D0=[i for i in range(len(G))if i not in I];m=[coord([G[i][h]for i in list(I)+D0]) for h in range(3)]
    def narrow(A0):
        U=[[m[h][0](p[h])&((1<<d[h])-1) for h in range(3)]for p in A0]
        return [v for v in U if all(v)]
    BG=narrow(G);assert tensor(BG)==tensor(J['terms'])
    out=Path(f'FMM-A2156-core{n}-rational-brent-target.json');out.write_text(json.dumps(ref,separators=(',',':'))+'\n')
    seeds=[dict(n=n,d=d,old_idx=I,terms=BG,width=n,field='F2',proof='native')];key0=set()
    for i,Z in enumerate(A):
        if tuple(Z['active'])!=S or i==J['source_job']:continue
        t=narrow(Z['terms']);assert tensor(t)==tensor(BG)
        for h in range(3):t=soft(t,h,d)
        assert tensor(t)==tensor(BG)
        r=len(t);key=frozenset(map(tuple,t))
        if key in key0:continue
        key0.add(key);x=dict(n=n,source=i,d=d,terms=t,width=r,order='local oriented tensor')
        L.append(x);print('new binary local alternate',n,r,flush=True)
        if r<=n or time.monotonic()-u>Q0.seconds:continue
        z=Path(f'FMM-A2156-core{n}-alt{i}-binary.json');z.write_text(json.dumps(dict(n=d,m=r,**{h:[[v[j]>>k&1 for k in range(d[j])]for v in t]for j,h in enumerate('uvw')}),separators=(',',':'))+'\n')
        w=Path(f'FMM-A2156-core{n}-alt{i}-lift-result.json')
        R0=subprocess.run([sys.executable,'-Bu','fmm_a302_fixed_binary_support_ternary_sign_lift.py',str(z),str(out),str(w),'--seconds','6'],capture_output=True,text=True,timeout=12)
        if R0.returncode:
            print('not a certified lift',R0.stderr[-180:],flush=True);continue
        H=json.load(w.open());q=dict(n=n,source=i,width=r,status=H['status'],exact=H.get('ternary_exact',[]));
        if q['exact']:
            a=Path(q['exact'][0]);q['sha']=hashlib.sha256(a.read_bytes()).hexdigest()
        O.append(q);print(q,flush=True)
    Path('FMM-A2156-alternate-compact-rational-lifts-result.json').write_text(json.dumps(dict(alternates=L,lifts=O),separators=(',',':'))+'\n')
if __name__=='__main__':main()

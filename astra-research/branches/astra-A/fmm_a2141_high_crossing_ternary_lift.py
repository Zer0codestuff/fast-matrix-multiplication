#!/usr/bin/env python3
'''Lift the widest physical crossings independently of the 153 notebook.'''
from pathlib import Path
from itertools import product
import argparse,json,subprocess,sys,time,hashlib
from fmm_a2126_width8_schema_helper import projected_archive
from fmm_a2130_independent_lifted_width8_exact import replay

def main():
 p=argparse.ArgumentParser();p.add_argument('--per-width',type=int,default=5);p.add_argument('--seconds',type=int,default=90);Q=p.parse_args();t0=time.monotonic()
 H=json.load(open('FMM-A2128-scan1-width8-packet-escape-result.json'))['rows'];W=[]
 P=[]
 for n in range(154,158):P.extend(sorted([z for z in H if z['width']==n],key=lambda z:(-z['cross'],-max(z['dims']),-z['bridge']))[:Q.per_width])
 for i,z in enumerate(P):
    if time.monotonic()-t0>Q.seconds:break
    C,T,X,Y,E=projected_archive(Path(z['file']));T=[(a,b,sum((w>>(6*r+j)&1)<<(6*j+r)for r,j in product(range(6),repeat=2)))for a,b,w in T if all((a,b,w))]
    h=Path(f'FMM-A2141-crossing-ternary-input{i}.json');out=Path(f'FMM-A2141-crossing-ternary-result{i}.json')
    with h.open('x')as file:json.dump(dict(n=[6,6,6],m=len(T),**{c:[[t[k]>>j&1 for j in range(36)]for t in T]for k,c in enumerate('uvw')}),file,separators=(',',':'))
    U=subprocess.run([sys.executable,'-Bu','fmm_a302_fixed_binary_support_ternary_sign_lift.py',str(h),'FMM-A1993-KW-ternary-lift-target.json',str(out),'--seconds','6'],capture_output=True,text=True,timeout=12,check=True)
    G=json.load(out.open());rec=dict(seed=z,status=G['status'],proof=out.name,exact=None);W.append(rec)
    if G.get('ternary_exact'):
        f=Path(G['ternary_exact'][0]);A=json.load(f.open());k=replay(list(zip(*(A[x]for x in 'uvw'))));assert k==46656
        rec.update(exact=f.name,sha=hashlib.sha256(f.read_bytes()).hexdigest());
    print(i,z['width'],z['cross'],G['status'],rec.get('sha'),flush=True)
 Path('FMM-A2141-high-crossing-ternary-lift-suite-result.json').write_text(json.dumps(W,indent=2)+'\n')
if __name__=='__main__':main()

#!/usr/bin/env python3
"""Verify complete mod4 lift consistency and retain every survivor, no timeouts treated as proof."""
from split_incident_flip import *
import argparse
from collections import Counter
def main(args):
    p=Path(args.input).resolve()
    assert p.parent==H
    Z=json.loads(p.read_text())
    X=Z['candidates']; Y=[];q=time.monotonic();R=Counter()
    for i,T0 in enumerate(X[:args.limit]):
        T=T0.get('terms_mod2') if isinstance(T0,dict) else T0
        R[len(T)]+=1
        if member(system_cols(jacobian(T,shape)),residual(T,shape,goal)):
            print('MOD4 COMPATIBLE',i,len(T),flush=True);Y.append({'candidate_index':i,'terms_mod2':T})
        if (i+1)%100==0 or i+1==min(len(X),args.limit):
            print('tested',i+1,'compatible',len(Y),'seconds',round(time.monotonic()-q,1),flush=True)
            out={'tested':i+1,'input':p.name,'rank_distribution':R,'candidates':Y}
            p.with_name(p.stem+'_checked_mod4.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('input');p.add_argument('--limit',type=int,default=2000);main(p.parse_args())

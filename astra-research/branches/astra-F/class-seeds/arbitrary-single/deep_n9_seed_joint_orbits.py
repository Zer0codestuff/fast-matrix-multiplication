#!/usr/bin/env python3
"""The exact simultaneous one-exterior filter, with seed-specific certified isotropies."""
from pair49_shrink import *
from local_outer_joint_mod4 import test as joint_test
import argparse

def main(args):
    F=json.loads((H/'n9_seed_stabilizers.json').read_text())
    for name in args.names:
        prefix=f'deep_removals_{name}_n9_postcodim1_masks_local_outer_mod4_0_201_verified_orbits'
        keys=H/(prefix+'.json')
        if not keys.exists():continue
        X=set(json.loads(keys.read_text())['not_blocked'])
        group=F[name]['unique_permutations'];remaining=set(X);orbits=[]
        for j in sorted(X):
            if j not in remaining:continue
            u=list(bits(j));O={sum(1<<p[k] for k in u) for p in group}
            assert j in O and remaining>=O
            orbits.append((j,tuple(sorted(O))));remaining-=O
        assert not remaining
        B=prefix+f'_joint{args.cap}';orb=H/(B+'.journal.jsonl')
        done={}
        if orb.exists():
            for line in orb.read_text().splitlines():
                try:u,z=json.loads(line)
                except json.JSONDecodeError:continue
                if u in done:assert done[u]==z
                done[u]=z
        print(name,'outer survivors',len(X),'orbits',len(orbits),'journal',len(done),flush=True)
        S=read(name);R=residual(S,shape,goal);t0=time.monotonic();ct=Counter();Y=[]
        with orb.open('a') as f:
          for k,(j,U) in enumerate(orbits):
            if j in done:z=done[j]
            else:z=joint_test(S,R,j,args.cap,10)
            assert z['blocked']!='exterior-two'
            if j not in done:print(json.dumps((j,z),separators=(',',':')),file=f,flush=True)
            reason=z['blocked'] or 'not_blocked'
            ct[reason]+=len(U)
            if args.cap:
                ct['conditional_cap_orbit']+=any(len(r)>6 and r[6] is None for r in z['prior'])
            if not z['blocked']:Y.extend(U)
            if k%20==19:print(name,k+1,dict(ct),round(time.monotonic()-t0,1),flush=True)
        (H/(B+'.json')).write_text(json.dumps({'counts':ct,'not_blocked':Y},separators=(',',':'))+chr(10))
        print('COMPLETE',name,len(orbits),dict(ct),round(time.monotonic()-t0,2),flush=True)
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('names',nargs='*',default=['C3','C4','C5','KM47']);a.add_argument('--cap',type=int,default=80000);main(a.parse_args())

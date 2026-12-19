#!/usr/bin/env python3
"""Double-exterior mod4 filter using verified symmetries of each seed."""
from local_outer_mod4_obstruction import one as filter_one
from pair49_shrink import *
import argparse

def main(args):
    F=json.loads((H/'n9_seed_stabilizers.json').read_text())
    for name in args.names:
        keys=H/f'deep_removals_{name}_n9_postcodim1_masks.txt'
        if not keys.exists():continue
        X={int(l.split()[0]) for l in keys.read_text().splitlines()}
        group=F[name]['unique_permutations'];remaining=set(X);orbits=[]
        for j in sorted(X):
            if j not in remaining:continue
            u=list(bits(j));O={sum(1<<p[k] for k in u) for p in group}
            assert j in O and remaining>=O
            orbits.append((j,tuple(sorted(O))));remaining-=O
        assert not remaining
        B=keys.stem+'_local_outer_mod4_0_201'
        direct=H/(B+'.journal.jsonl');orb=H/(B+'_verified_orbits.journal.jsonl')
        done={}
        for q in (direct,orb):
            if not q.exists():continue
            for line in q.read_text().splitlines():
                try:u,z=json.loads(line)
                except json.JSONDecodeError:continue
                if u in done:assert done[u]==z
                done[u]=z
        print(name,'masks',len(X),'orbits',len(orbits),'direct prefill',len(done),flush=True)
        S=read(name);R=residual(S,shape,goal);t0=time.monotonic();ct=Counter();Y=[]
        with orb.open('a') as f:
          for k,(j,U) in enumerate(orbits):
            E={done[u] for u in U if u in done}
            assert len(E)<=1
            if E:z=E.pop()
            else:z,_,_=filter_one(S,R,j,{})
            if j not in done:print(json.dumps((j,z),separators=(',',':')),file=f,flush=True)
            ct['not_blocked' if z else 'blocked']+=len(U)
            if z:Y.extend(U)
            if k%100==99:print(name,k+1,dict(ct),round(time.monotonic()-t0,1),flush=True)
        (H/(B+'_verified_orbits.json')).write_text(json.dumps({'counts':ct,'not_blocked':Y},separators=(',',':'))+chr(10))
        print('COMPLETE',name,len(orbits),dict(ct),round(time.monotonic()-t0,2),flush=True)
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('names',nargs='*',default=['C3','C4','C5','KM47']);main(a.parse_args())

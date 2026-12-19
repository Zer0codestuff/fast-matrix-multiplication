"""Exact gate lift of all relaxed-compatible arbitrary one-slot replacement stripes."""
from binary425_D109_single_axis_tangent import *
import sys
S=json.loads(Path('binary425-D158-near-states-input.json').read_text())['pool']
seen={}
for l in Path('binary425-D158-near-one-full-replacement.log').read_text().splitlines():
    z=l.split()
    if z[0]=='candidate':
        seed,pos,a,b,c=map(int,z[1:6])
        assert (seed,pos,a,b) not in seen
        seen[seed,pos,a,b]=c
L=sorted(seen,key=lambda k:(S[k[0]]['weight'],k[0],k[1],(k[2]|k[3]).bit_count()))
lo,hi=map(int,sys.argv[1:3])
print('candidates',len(L),'by_weight',Counter(S[k[0]]['weight'] for k in L),'interval',lo,hi,flush=True)
prefix=f'binary425-D159-replacement-stripe-{lo}-{hi}'
R=Counter();t0=time.time()
with Path(prefix+'.jsonl').open('w') as f:
    for m,(s,p,a,b) in enumerate(L[lo:hi],lo):
        c=seen[s,p,a,b];T=list(map(tuple,S[s]['terms']))
        assert (calc(T)^target).bit_count()==S[s]['weight']
        z=sat_for(T,None,prefix+'.current',5,lock=p,replacement=(a,b,c),free_lock_axis=2)
        assert z['linear_span_solvable']
        z.update({'seed':s,'pos':p,'stripe':[a,b],'representative':c,'order':m})
        print(json.dumps(z),file=f,flush=True)
        R[z.get('status')]+=1
        if 'terms' in z:
            Path('binary425-D159-BINARY-RANK32-FULL-REPLACEMENT-EXACT.json').write_text(json.dumps(z,indent=2)+'\n')
            print('EXACT RANK',z['rank'],z['seed'],z['pos'],z['order'],flush=True)
            break
        if m%100==99:print('tested',m+1,R,round(time.time()-t0,3),flush=True)
print('done',R,round(time.time()-t0,3),flush=True)

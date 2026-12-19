#!/usr/bin/env python3
"""Certify difficult low-marginal DPS201 n13 gadgets as they enter the census."""
from local_koszul_bounds import *
from pair49_n12_split_drop import witness
from deep_removals_types_match import profile,relation_iso
from seed_removal_types import span_basis,coord
import argparse

def main(args):
    F=(P/'full_binary_rank49_population_flips.in').read_text().splitlines();S=[tuple(map(int,l.split())) for l in F[1:50]]
    nt=args.radius;target=nt-1;rows=[]
    with (H/f'pair49_deep_removals_0_n{nt}.txt').open() as f:
        for l in f:
            if not l.endswith(chr(10)):break
            j,*r=map(int,l.split())
            if max(r)<nt-4:rows.append((j,tuple(r)))
    cand={};byprof=defaultdict(list);D0=[];peeled=[];t0=time.monotonic()
    for u,r in rows:
        L=list(bits(u));assert len(L)==nt
        G=[S[i] for i in L]
        w=witness(G)
        if w is not None:peeled.append(u);continue
        C=tuple(sorted(span_basis(g[m] for g in G) for m in range(3)))
        if C in cand:D0[cand[C]]['masks'].append(u);continue
        f=profile(C,nt)
        for j in byprof[f[0]]:
            d=D0[j]
            if relation_iso(d['relations'],C,nt,d['profile'],f) is not None:
                d['masks'].append(u);cand[C]=j;break
        else:
            cand[C]=len(D0);byprof[f[0]].append(len(D0))
            D0.append({'relations':C,'rank_type':[nt-(len(z).bit_length()-1) for z in C],
                'terms':coord(C,nt),'masks':[u],'profile':f})
    print('snapshot masks lower marg',len(rows),'unpeeled',sum(len(x['masks']) for x in D0),'types',len(D0),'time',round(time.monotonic()-t0,2),flush=True)
    stats=Counter()
    for j,d in enumerate(D0):
        T=d['terms'];R=d['rank_type']
        B=rank_bounds(T,R);closed=(B[0][0]>target)
        rec={'lower':B[0][0],'best':B[:6],'substitution':[],'distinct_cuts':[]}
        if not closed:
            for m in range(3):
                # If any direction leaves possible a target−2 rank, this
                # mode cannot yet force distinct factors. A second mode
                # may still do so.
                possible=[];V={};repeat=True
                for v in range(1,1<<R[m]):
                    U,R0=projected(T,R,m,[v]);b=threshold_bound(U,R0,target,m);V[v]=b
                    if b[0]<target:possible.append(v)
                    if b[0]<target-1:
                        repeat=False
                        break # one eligible direction now known, distinctness not forced in this mode
                rec['substitution'].append((m,len(possible),repeat,V))
                if repeat and len(possible)<target:
                    closed=True;break
                if repeat:
                    W=set(possible)
                    count=0
                    for a,b in combinations(possible,2):
                        if a not in W and b not in W and (a^b) not in W:continue
                        count+=1
                        if count>args.maxpairs:break
                        U,R0=projected(T,R,m,[a,b]);v=threshold_bound(U,R0,target,m)
                        if v[0]>=target:
                            W-={a,b,a^b}
                            rec['distinct_cuts'].append((m,a,b,v))
                            if len(W)<target:
                                closed=True;break
                if closed:break
        d.pop('profile')
        d['certificate']=rec;d['proved_no_binary']=closed
        stats['excluded' if closed else 'remaining']+=len(d['masks'])
        print(j,R,len(d['masks']),B[0],[(i,a,r) for i,a,r,_ in rec['substitution']],dict(stats),'time',round(time.monotonic()-t0,2),flush=True)
        dst=H/f'pair49_n{nt}_deep_prepass{args.tag}.json';tmp=dst.with_suffix('.tmp')
        if 'certificate' in d and args.journal:
            with (H/f'pair49_n{nt}_deep_prepass{args.tag}.jsonl').open('a') as f:print(json.dumps((j,d),separators=(',',':')),file=f,flush=True)
        tmp.write_text(json.dumps({'snapshot_masks':len(rows),'peeled':peeled,'types':[x for x in D0 if 'certificate'in x]},separators=(',',':'))+chr(10));tmp.replace(dst)
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--radius',type=int,default=13);a.add_argument('--tag',default='');a.add_argument('--maxpairs',type=int,default=128);a.add_argument('--journal',action='store_true');main(a.parse_args())

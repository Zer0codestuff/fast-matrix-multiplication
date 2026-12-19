#!/usr/bin/env python3
"""Degree peeling on provably distinct directions of a low-marginal DPS201 gadget."""
from local_koszul_bounds import *
from itertools import product,combinations

def examine(d,args):
    T=d['terms'];R=d['rank_type']
    cert=d['certificate'];r=args.rank
    if cert['lower']!=r or d['proved_no_binary']:
        return {'closed':bool(d['proved_no_binary']),'mode':'prepass'}
    A={};cap={}
    for m,c,distinct,W in cert['substitution']:
        if not distinct and not args.multiplicity:continue
        if len(W)!=(1<<R[m])-1:
            assert not distinct
            continue
        if distinct:assert all(b[0]>=r-1 for b in W.values())
        A[m]={int(u) for u,b in W.items() if b[0]<r}
        cap[m]={int(u):r-b[0] for u,b in W.items() if b[0]<r}
    for m,u,v,q in cert['distinct_cuts']:
        assert q[0]>=r
        if m in A:A[m]-={u,v,u^v}
    initial={m:sorted(x) for m,x in A.items()}
    edge=defaultdict(set);bad=defaultdict(set);removed=[];rank_data=[];counts=Counter()
    def peel():
      while True:
        Q=[]
        for m in sorted(A):
          for u in sorted(A[m]):
            for b in sorted(A):
              if b==m:continue
              V=edge[m,u,b]&A[b];W=bad[m,u,b]&A[b]
              assert not V&W
              left=sum(cap[b][v] for v in A[b]-(V|W))+bool(V)
              if left<r:
                Q.append((m,u,b,sorted(V),sorted(W),len(A[b])));break
        if not Q:return False
        for m,u,b,*_ in Q:A[m].remove(u)
        removed.append(Q)
        if any(sum(cap[m][u] for u in x)<r or len(system_cols(x))<R[m] for m,x in A.items()):return True
    pairs=set(combinations(sorted(A),2));t0=time.monotonic();done=False
    def compute(U,R0,b,v,a):
        V,R1=projected(U,R0,b,[v])
        if not args.quick:return threshold_bound(V,R1,r-1,a)
        val=[]
        for m in [a,b,3-a-b]:
            n=R1[m]
            for p in sorted({(n-1)//2,n//2}):
                dd=comb(n-1,p);rank=full_map(V,R1,m,p)
                z=((rank+dd-1)//dd,m,p,rank,dd);val.append(z)
                if z[0]>=r-1:return z
        return max(val)
    while pairs and not done:
        a,b=min(pairs,key=lambda q:(len(A[q[0]])*len(A[q[1]]),q));pairs.remove((a,b))
        if len(A[a])>len(A[b]):a,b=b,a
        for u in sorted(A[a]):
            if u not in A[a]:continue
            U,R0=projected(T,R,a,[u])
            for v in sorted(A[b]):
                h=compute(U,R0,b,v,a);counts[h[0]]+=1
                if h[0]<r-1:continue
                M=bad if h[0]>=r else edge
                M[a,u,b].add(v);M[b,v,a].add(u)
                rank_data.append((a,b,u,v,h))
            if peel():done=True;break
            if time.monotonic()-t0>args.timeout:break
        if time.monotonic()-t0>args.timeout:break
    return {'closed':done,'mode':'degree-peel','initial':initial,'remaining':{m:sorted(x) for m,x in A.items()},'capacities':cap,'rankdata':rank_data,'removed':removed,'counts':counts}

def main(args):
    F=H/args.bounds;W=H/f'pair49_n{args.radius}_deep_eligible_peeling{args.tag}.jsonl'
    done={}
    if W.exists():
        for l in W.read_text().splitlines():
            try:u=json.loads(l)
            except json.JSONDecodeError:continue
            done[u['type']]=u
    while True:
        A=json.loads(F.read_text())['types']
        K=[(x.get('type',i),x) for i,x in enumerate(A)]
        V=set()
        if args.skip_checkpoint:
            V=set(json.loads((H/args.skip_checkpoint).read_text())['proved_masks'])
        I=[(i,x) for i,x in K if i not in done and (not args.ids or i in args.ids) and not set(x['masks'])<=V]
        I.sort(key=lambda t:(-len(t[1]['masks']),t[0]))
        if not I:
            if not args.follow or (args.expected and len(A)>=args.expected):break
            time.sleep(5);continue
        for i,d in I:
            t=time.monotonic();D=examine(d,args)
            D.update(type=i,masks=d['masks'],shape=d['rank_type'])
            print(i,d['rank_type'],len(d['masks']),D['closed'],[len(x) for x in D.get('initial',{}).values()],[len(x) for x in D.get('remaining',{}).values()],len(D.get('rankdata',[])),round(time.monotonic()-t,2),flush=True)
            with W.open('a') as f:print(json.dumps(D,separators=(',',':')),file=f,flush=True)
            done[i]=D
        if not args.follow:break
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--radius',type=int,default=13);a.add_argument('--rank',type=int,default=12);a.add_argument('--expected',type=int,default=236);a.add_argument('--bounds',default='pair49_n13_deep_prepass_lineonly.json')
    a.add_argument('--timeout',type=int,default=90);a.add_argument('--quick',action='store_true');a.add_argument('--tag',default='')
    a.add_argument('--multiplicity',action='store_true');a.add_argument('--skip-checkpoint');a.add_argument('--ids',type=int,nargs='*');a.add_argument('--follow',action='store_true');main(a.parse_args())

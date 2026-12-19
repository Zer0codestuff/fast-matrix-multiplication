#!/usr/bin/env python3
"""Rank<=10 and native uniqueness for the AT47 n10 types with a rank-eight mode."""
from global_pairspan_plane_rank3 import *
import subprocess,argparse

def run(args):
    F=H/f'deep_removals_types_{args.name}_n10_orbits.json'
    C=json.loads(F.read_text())
    choices=sorted(range(len(C)),key=lambda k:(-len(C[k]['masks']),k))
    choices=[i for i in choices if max(C[i]['rank_type'])==8]
    if args.ids:choices=[i for i in choices if i in args.ids]
    P=H/('deep_n10_fast_min'+('' if args.name=='AT47' else '_'+args.name)+'.journal.jsonl')
    seen={}
    if P.exists():
        for l in P.read_text().splitlines():
            try:u=json.loads(l)
            except json.JSONDecodeError:continue
            seen[u['type']]=u
    if args.blocked_first:
        Q=H/f'deep_removals_{args.name}_n10_postcodim1_masks_local_outer_mod4_0_201_isotopes.json'
        live=set(json.loads(Q.read_text())['not_blocked'])
        active={i:sum(j not in live for j in C[i]['masks']) for i in choices if i not in seen}
        choices=sorted((i for i in active if active[i]),key=lambda i:(-active[i],i))
    if args.skip_transfer and args.name=='AT47':
        x=H/'deep_n10_AT47_cross_exact.json'
        if x.exists():
            K=set(map(int,json.loads(x.read_text())['known_unique']))
            choices=[i for i in choices if i not in K]
    choices=[i for i in choices if i not in seen]
    if args.top:choices=choices[:args.top]
    with P.open('a') as f:
      for i in choices:
        if i in seen:continue
        V=C[i]['terms'];R=C[i]['rank_type'];M=max(R);w=M+2
        t0=time.monotonic();filters=None;allranks=[]
        if args.restrict_koszul:
            filters=[]
            for q in range(3):
                a,b=(q+1)%3,(q+2)%3
                inp0=' '.join(map(str,[len(V)]+[row[k] for row in V for k in (q,a,b)]))+chr(10)
                Z=subprocess.run([str(H/'local_koszul_line_scan.run'),*map(str,(R[q],R[a],R[b],w-1,1024))],input=inp0,encoding='utf-8',capture_output=True,check=True)
                lines=Z.stdout.splitlines();word,D,cap,k=lines[-1].split()
                assert word=='complete' and int(cap)==(w-1)*int(D)
                rows=[tuple(map(int,L.split())) for L in lines[:-1]]
                assert [z for z,r in rows]==list(range(1,1<<R[q]))
                L=[z for z,r in rows if r<=int(cap)]
                assert len(L)==int(k) and {t[q] for t in V}<=set(L)
                filters.append(L)
                allranks.append({'mode':q,'per_term':int(D),'cut':int(cap),'ranks':rows})
        def score(j):
            a,b=(j+1)%3,(j+2)%3
            return len(filters[a])*len(filters[b]) if filters is not None else R[a]+R[b]
        m=min((j for j in range(3) if R[j]==M),key=score)
        w=M+2
        exe='deep_local_min64_filtered.run' if filters is not None else 'deep_local_min64.run'
        cmd=[str(H/exe),str(m),str(R[(m+1)%3]),str(R[(m+2)%3]),str(M),str(w),str(len(V)),'1']
        extra=[]
        if filters is not None:
            extra=[x for q in ((m+1)%3,(m+2)%3,m) for x in [len(filters[q]),*filters[q]]]
            cmd.append('filters')
        inp=' '.join(map(str,[x for r in V for x in r]+extra))+chr(10)
        P0=subprocess.run(cmd,input=inp,encoding='utf-8',capture_output=True,check=True)
        L=P0.stdout.splitlines();Z=[]
        for l in L:
            if not l.startswith('NEW '):continue
            k,*X=map(int,l.split()[1:]);S=tuple(tuple(X[j:j+3]) for j in range(0,3*k,3));assert all(all(x) for x in S) and len(S)==k
            assert xor_words(rank1(*x,R) for x in S)==xor_words(rank1(*x,R) for x in V)
            Z.append(S)
        assert tuple(sorted(map(tuple,V))) in Z
        u={'type':i,'mode':m,'summary':L[-1],'weight':len(C[i]['masks']),'decompositions':Z}
        if filters is not None:u.update(eligible=list(map(len,filters)),direction_certificate=allranks)
        print(json.dumps(u,separators=(',',':')),file=f,flush=True)
        seen[i]=u
        print(i,m,L[-1],'counts',dict(Counter(map(len,Z))),'weight',u['weight'],'seconds',round(time.monotonic()-t0,2),flush=True)
    ct=Counter();weight=Counter()
    for i,x in seen.items():
        f=tuple(sorted(map(len,x['decompositions'])))
        ct[f]+=1;weight[f]+=x['weight']
    print('types',dict(ct),'weighted masks',dict(weight),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--restrict-koszul',action='store_true');p.add_argument('--name',default='AT47');p.add_argument('--top',type=int,default=0);p.add_argument('--ids',nargs='*',type=int);p.add_argument('--blocked-first',action='store_true');p.add_argument('--skip-transfer',action='store_true')
    run(p.parse_args())

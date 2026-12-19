#!/usr/bin/env python3
"""Replay hard local q3 types via exact novelty of quotient bucket differences."""
from pair49_shrink import *
from deep_n9_candidate_ambient import relative,apply_routes
import argparse

def main(args):
    F=json.loads((H/f'deep_removals_types_{args.name}_n9.json').read_text())
    source=H/f'deep_removals_{args.name}_n9_postcodim1_masks_local_outer_mod4_0_201_verified_orbits_joint80000.json'
    if args.name=='AT47':source=H/'deep_removals_AT47_n9_postcodim1_masks_local_outer_mod4_0_201_joint_out_0_201_isotopes.json'
    elif not source.exists():source=H/f'deep_removals_{args.name}_n9_postcodim1_masks_local_outer_mod4_0_201_verified_orbits.json'
    live=set(json.loads(source.read_text())['not_blocked'])
    S=list(map(tuple,read(args.name)))
    for i in args.types:
        d=F[i];R=d['rank_type'];T=d['terms'];M=max(R);assert M==7
        def score(m):
            a,b=(m+1)%3,(m+2)%3
            if not args.lowslice:return R[a]+R[b],m
            F=[xor_words(sum(t[b]<<(j*R[b]) for j in bits(t[a])) for t in T if t[m]>>q&1) for q in range(R[m])]
            cnt=Counter()
            for u in range(1,1<<R[m]):
                x=xor_words(F[j] for j in bits(u))
                cnt[len(system_cols((x>>(R[b]*j))&((1<<R[b])-1) for j in range(R[a])))]+=1
            con=len({t[a] for t in T})+len({t[b] for t in T})
            return R[a]+R[b],cnt[2],cnt[1],con,m
        m=min((k for k in range(3) if R[k]==7),key=score);a,b=(m+1)%3,(m+2)%3
        if args.mode is not None:m=args.mode;a,b=(m+1)%3,(m+2)%3;assert R[m]==7
        inp=' '.join(map(str,[x for w in T for x in w]))+chr(10)
        t0=time.monotonic();print('begin',i,R,m,flush=True)
        try:
            U=subprocess.run([str(H/args.engine),*map(str,(m,R[a],R[b],M,10,9,0))],input=inp,encoding='utf-8',capture_output=True,check=True,timeout=args.seconds)
        except subprocess.TimeoutExpired:
            print('TIMEOUT',i,round(time.monotonic()-t0,2),flush=True);continue
        L=U.stdout.splitlines();assert L[-1].startswith('summary ')
        C=[]
        for l in L:
            if not l.startswith('NEW '):continue
            X=list(map(int,l.split()[1:]));V=tuple(tuple(X[j:j+3]) for j in range(0,len(X),3));assert len(V)==10
            assert not ({tuple(x) for x in T}&set(V))
            assert xor_words(rank1(*x,R) for x in V)==xor_words(rank1(*x,R) for x in T)
            C.append(V)
        F0=H/f'deep_n9_novel_{args.name}_{i}'
        F0.with_suffix('.log').write_text(U.stdout+U.stderr)
        V=[]
        for z in sorted(set(d['masks'])&live) if C else ():
            J=set(bits(z));I=relative(S,z,d);A=[t for j,t in enumerate(S) if j not in J]
            assert {apply_routes(t,I) for t in T}=={S[j] for j in J}
            for p in C:
                X=A+[apply_routes(t,I) for t in p];assert len(X)==48
                assert xor_words(rank1(*x,shape) for x in X)==goal
                q=member(system_cols(jacobian(X,shape)),residual(X,shape,goal))
                if q:print('MOD4 COMPATIBLE',i,z,flush=True)
                V.append({'mask':z,'terms_mod2':X,'mod4':q})
        with (H/f'deep_n9_cross_seed_fano_novel_{args.name}{args.tag}.jsonl').open('a') as f:
            s={'type':i,'relations':d['relations'],'mode':m,'summary':L[-1],'novel':U.stderr,'candidates':C,'ambient':V}
            print(json.dumps(s,separators=(',',':')),file=f,flush=True)
        print('finish',i,L[-1],len(C),'t',round(time.monotonic()-t0,2),flush=True)
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('types',type=int,nargs='+')
    a.add_argument('--lowslice',action='store_true');a.add_argument('--mode',type=int);a.add_argument('--tag',default='');a.add_argument('--engine',default='deep_local_fano_novel.run');a.add_argument('--name',default='C3');a.add_argument('--seconds',type=int,default=300)
    main(a.parse_args())

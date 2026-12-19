#!/usr/bin/env python3
"""Verify local minima and uniqueness for radius-9 rank47 gadgets across seeds."""
from pair49_shrink import *
import argparse

def main(args):
    F=json.loads((H/'deep_removals_types_AT47_n9.json').read_text())
    key=lambda d:tuple(tuple(v) for v in d['relations'])
    transfer={key(d):j for j,d in enumerate(F)}
    alltypes={}
    rowmaps={}
    for name in args.names:
        f=H/f'deep_removals_types_{name}_n9.json'
        if not f.exists():continue
        X=json.loads(f.read_text());rowmaps[name]=X
        for j,d in enumerate(X):
            t=key(d)
            if t not in alltypes:alltypes[t]={**d,'uses':{}}
            alltypes[t]['uses'][name]=(j,len(d['masks']))
    A=H/'deep_n9_cross_seed_min.jsonl';done={}
    if A.exists():
        for l in A.read_text().splitlines():
            try:u=json.loads(l)
            except json.JSONDecodeError:continue
            done[key(u)]=u
    def initial(W):
        R=W['rank_type'];T=W['terms'];M=max(R)
        def select(m):
            a,b=(m+1)%3,(m+2)%3
            E=[xor_words(sum(t[b]<<(j*R[b]) for j in bits(t[a])) for t in T if t[m]>>i&1) for i in range(R[m])]
            B=[xor_words(E[j] for j in bits(x)) for x in range(1,1<<len(E))]
            G=[len({(w>>(R[b]*j))&((1<<R[b])-1) for j in range(R[a])}-{0})==1 for w in B]
            return ((1<<R[a])-1)*((1<<R[b])-1),sum(G)
        m=min((j for j in range(3) if R[j]==M),key=select)
        return R,T,M,m,select(m)[1]
    with A.open('a') as f:
      for t,d in sorted(alltypes.items(),key=lambda x:-sum(v[1] for v in x[1]['uses'].values())):
        if t in transfer or t in done:continue
        R,T,M,m,z=initial(d);a,b=(m+1)%3,(m+2)%3
        assert M in (6,7)
        timer=time.monotonic();Z=[];summ=[]
        def run(exe,w,return_length,disable=False):
            argv=[str(H/exe),str(m),str(R[a]),str(R[b]),str(M),str(w),str(len(T)),'1']
            inp=' '.join(str(u) for term in T for u in term)+chr(10)
            P0=subprocess.run(argv,input=inp,encoding='utf-8',capture_output=True,check=True)
            L=P0.stdout.splitlines();assert L[-1].startswith('summary ')
            summ.append(L[-1])
            for l in L:
                if not l.startswith('NEW '):continue
                vals=list(map(int,l.split()[1:]));n=vals.pop(0) if return_length else w
                S=tuple(tuple(vals[i:i+3]) for i in range(0,len(vals),3))
                assert len(S)==n and all(all(x) for x in S)
                assert xor_words(rank1(*x,R) for x in S)==xor_words(rank1(*x,R) for x in T)
                Z.append(S)
        run('deep_local_min64.run',M+2,True)
        if M==6:
            if z+4>=9:
                print('UNKNOWN heavy unavailability',d['uses'],R,z,flush=True)
                continue
            run('deep_local_fano_lowrank.run',9,False)
        nat=tuple(sorted(map(tuple,T)));assert nat in Z
        res={'uses':d['uses'],'rank_type':R,'relations':d['relations'],'mode':m,'summary':summ,'decompositions':Z,'unique_min9':Z==[nat]}
        done[t]=res
        print(json.dumps(res,separators=(',',':')),file=f,flush=True)
        print(d['uses'],R,'rank counts',dict(Counter(map(len,Z))),'unique min9',res['unique_min9'],'sec',round(time.monotonic()-timer,3),flush=True)
    for name,X in rowmaps.items():
        C=Counter()
        for d in X:
            t=key(d)
            if t in transfer:C['via_AT47']+=len(d['masks'])
            elif t in done and done[t]['unique_min9']:C['verified_unique']+=len(d['masks'])
            else:C['unresolved_or_not_unique']+=len(d['masks'])
        print('min tally',name,len(X),dict(C),flush=True)

if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('names',nargs='*',default=['C3','C4','C5','KM47']);main(a.parse_args())

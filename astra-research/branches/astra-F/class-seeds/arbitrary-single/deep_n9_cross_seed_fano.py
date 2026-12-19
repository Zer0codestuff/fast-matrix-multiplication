#!/usr/bin/env python3
"""Disjoint ten-term local replacements in non-AT47 seeds at radius nine."""
from pair49_shrink import *
from deep_n9_candidate_ambient import relative,apply_routes
from itertools import product
import argparse

def data(args):
    F=json.loads((H/'deep_removals_types_AT47_n9.json').read_text())
    key=lambda d:tuple(tuple(v) for v in d['relations'])
    transfer={key(d):j for j,d in enumerate(F)}
    at_results={}
    for file in sorted(H.glob('deep_n9_fano_fast_*.json')):
        try:j=json.loads(file.read_text())
        except json.JSONDecodeError:continue
        if not isinstance(j,list):continue
        for e in j:
            if 'type' in e and 'candidates' in e:
                at_results[e['type']]=e['candidates']
    unique=set(transfer)
    p=H/'deep_n9_cross_seed_min.jsonl'
    if p.exists():
        for l in p.read_text().splitlines():
            try:u=json.loads(l)
            except json.JSONDecodeError:continue
            if u['unique_min9']:unique.add(key(u))
    rowmaps={};bad={};alltypes={}
    for name in args.names:
        f=H/f'deep_removals_types_{name}_n9.json'
        if not f.exists():continue
        X=json.loads(f.read_text());rowmaps[name]=X
        q=H/f'deep_removals_{name}_n9_postcodim1_masks_local_outer_mod4_0_201.journal.jsonl'
        if q.exists():
            B=set()
            for l in q.read_text().splitlines():
                try:mask,can=json.loads(l)
                except json.JSONDecodeError:continue
                if can is False:B.add(mask)
            bad[name]=B
        qs=H/f'deep_removals_{name}_n9_postcodim1_masks_local_outer_mod4_0_201_verified_orbits.json'
        if qs.exists():
            keep=set(json.loads(qs.read_text())['not_blocked'])
            bad[name]={j for d in X for j in d['masks']}-keep
            qj=qs.with_name(qs.stem+'_joint80000.json')
            if getattr(args,'use_joint',False) and qj.exists():
                keep=set(json.loads(qj.read_text())['not_blocked'])
                bad[name]={j for d in X for j in d['masks']}-keep
        for j,d in enumerate(X):
            t=key(d)
            if t not in alltypes:alltypes[t]={**d,'uses':{}}
            alltypes[t]['uses'][name]=(j,d['masks'])
    return key,transfer,at_results,unique,rowmaps,bad,alltypes

def main(args):
    key,transfer,at_results,unique,rowmaps,bad,alltypes=data(args)
    A=H/f'deep_n9_cross_seed_fano{args.journal_tag}.jsonl';done={}
    for b in [A,*[H/x for x in args.reuse]]:
        if not b.exists():continue
        for l in b.read_text().splitlines():
            try:u=json.loads(l)
            except json.JSONDecodeError:continue
            if key(u) in alltypes and max(alltypes[key(u)]['rank_type'])==7:
                done[key(u)]=u
    sources={name:list(map(tuple,read(name))) for name in rowmaps}
    alt=H/f'deep_n9_cross_seed_ambient{args.journal_tag}.jsonl';ambient_done=set()
    if alt.exists():
        for l in alt.read_text().splitlines():
            try:u=json.loads(l)
            except json.JSONDecodeError:continue
            ambient_done.add((u['name'],u['mask']))
    with A.open('a') as f,alt.open('a') as af:
      for t,d in sorted(alltypes.items(),key=lambda x:-sum(len(set(v[1])-bad.get(n,set())) for n,v in x[1]['uses'].items())):
        if t not in unique or (t in done and not done[t]['candidates']):continue
        if t in transfer and transfer[t] not in at_results and not args.force_at:continue
        R=d['rank_type'];T=d['terms'];M=max(R)
        if M!=7:continue
        live={n:set(v[1])-bad.get(n,set()) for n,v in d['uses'].items()}
        if not any(live.values()):continue
        t0=time.monotonic();Z=[];m=None;summ=''
        ready=t in done
        if ready:
            Z=done[t]['candidates'];m=done[t]['mode'];summ=done[t]['summary']
        elif t in transfer and transfer[t] in at_results:
            Z=at_results[transfer[t]];summ=f'AT47 transfer type {transfer[t]}'
        else:
            def select(m):
                a,b=(m+1)%3,(m+2)%3
                E=[xor_words(sum(t[b]<<(j*R[b]) for j in bits(t[a])) for t in T if t[m]>>i&1) for i in range(R[m])]
                Q=system_cols(E);Q0=sorted(Q,reverse=True)
                def cl(x,y):
                    w=sum(y<<(j*R[b]) for j in bits(x))
                    for s in Q0:
                        if w>>s&1:w^=Q[s]
                    return w
                ct=Counter(cl(x,y) for x,y in product(range(1,1<<R[a]),range(1,1<<R[b])))
                return ((1<<R[a])-1)*((1<<R[b])-1),ct[0],sum(v>=2 for k,v in ct.items() if k)
            m=min((k for k in range(3) if R[k]==M),key=select);asc,z,heavy=select(m)
            if z+4>=10:
                print('UNKNOWN too many native rank1',d['uses'].keys(),R,z,flush=True)
                continue
            a,b=(m+1)%3,(m+2)%3
            argv=[str(H/'deep_local_fano_lowrank.run'),str(m),str(R[a]),str(R[b]),str(M),'10','9','0']
            inp=' '.join(str(u) for term in T for u in term)+chr(10)
            try:
                uv=subprocess.run(argv,input=inp,encoding='utf-8',capture_output=True,check=True,timeout=args.seconds)
            except subprocess.TimeoutExpired:
                print('TIMEOUT',[(n,w[0]) for n,w in d['uses'].items()],R,z,heavy,flush=True)
                continue
            L=uv.stdout.splitlines();assert L[-1].startswith('summary ');summ=L[-1]
            for l in L:
                if not l.startswith('NEW '):continue
                X=list(map(int,l.split()[1:]));S=tuple(tuple(X[i:i+3]) for i in range(0,len(X),3))
                assert len(S)==10 and all(all(x) for x in S)
                assert xor_words(rank1(*x,R) for x in S)==xor_words(rank1(*x,R) for x in T)
                assert not {tuple(x) for x in T}&set(S)
                Z.append(S)
        u={'relations':d['relations'],'mode':m,'summary':summ,'candidates':Z}
        assert all(len(c)==10 and not ({tuple(x) for x in c}&{tuple(x) for x in T}) for c in Z)
        if not ready:
            print(json.dumps(u,separators=(',',':')),file=f,flush=True);done[t]=u
        print({n:[j,len(ms)] for n,(j,ms) in d['uses'].items()},sum(map(len,live.values())),R,'new',len(Z),'seconds',round(time.monotonic()-t0,2),flush=True)
        for n,M0 in live.items():
          S=sources[n]
          for q in sorted(M0) if Z else ():
            if (n,q) in ambient_done:continue
            J=set(bits(q));A0=[x for k,x in enumerate(S) if k not in J]
            I=relative(S,q,d)
            assert {apply_routes(z,I) for z in T}=={S[k] for k in J}
            Q=[]
            for c in Z:
                X=A0+[apply_routes(z,I) for z in c];assert len(X)==48
                M4=member(system_cols(jacobian(X,shape)),residual(X,shape,goal))
                if M4:print('MOD4 COMPATIBLE',n,q,d['uses'][n][0],flush=True)
                Q.append({'mod4':M4,'terms_mod2':X} if M4 else {'mod4':False})
            print(json.dumps({'name':n,'mask':q,'type':d['uses'][n][0],'candidates':Q},separators=(',',':')),file=af,flush=True)
    for n,X in rowmaps.items():
        C=Counter()
        for d in X:
            t=key(d)
            for q in d['masks']:
                outer=q in bad.get(n,set()) and t in unique
                fano=t in done and not done[t]['candidates']
                if outer:C['outer_or_joint' if args.use_joint else 'double_outer']+=1
                elif fano:C['fano']+=1
                else:C['unresolved']+=1
        print('tally',n,len(X),dict(C),flush=True)

if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('names',nargs='*',default=['C3','C4','C5','KM47']);a.add_argument('--seconds',type=int,default=120);a.add_argument('--journal-tag',default='');a.add_argument('--reuse',nargs='*',default=[]);a.add_argument('--force-at',action='store_true');a.add_argument('--use-joint',action='store_true');main(a.parse_args())

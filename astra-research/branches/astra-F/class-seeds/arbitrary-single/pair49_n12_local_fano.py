#!/usr/bin/env python3
"""DPS201 n-product neighborhood; exact at maximum dimension n−4 via F59."""
from pair49_shrink import *
from deep_removals_types_match import relation_iso
from seed_removal_types import span_basis
import argparse

def fast_relative(S,Q,d,n):
    I=list(bits(Q))
    D=tuple(span_basis(S[i][m] for i in I) for m in range(3))
    C=tuple(map(tuple,d['relations']))
    p=relation_iso(C,D,n);assert p is not None
    MP=[tuple(sorted(sum(((r>>j)&1)<<i for i,j in enumerate(p)) for r in v)) for v in D]
    native=d['terms'];dr=[0,0,0];L=[];route=list(range(3))
    for m in range(3):
        q=next(c for c in route if MP[c]==C[m]);route.remove(q);dr[m]=q
        X={}
        for i,j in enumerate(p):
            x=native[i][m];y=S[I[j]][q]
            while x:
                k=x.bit_length()-1
                if k not in X:X[k]=(x,y);break
                z,v=X[k];x^=z;y^=v
            if not x:assert not y
        assert len(X)==d['rank_type'][m]
        L.append(X)
    return dr,L

def main(args):
    n=args.n;d0=n-4;w=n-1
    assert n in (12,13,14)
    F=(P/'full_binary_rank49_population_flips.in').read_text().splitlines();S=[tuple(map(int,l.split())) for l in F[1:50]]
    Z=json.loads((H/f'pair49_deep_removals_classified_n{n}{args.class_tag}.json').read_text())
    peeled=set() if args.already_peeled else {x[0] for x in json.loads((H/f'pair49_deep_removals_0_n{n}_split_drop.json').read_text())['closed']}
    choices=[(j,d,set(d['masks'])-peeled) for j,d in enumerate(Z) if max(d['rank_type'])==d0]
    choices=sorted((x for x in choices if x[2]),key=lambda x:(-len(x[2]),x[0]))
    if args.ids:choices=[x for x in choices if x[0] in args.ids]
    journal=H/f'pair49_n{n}_local_fano{args.tag}.jsonl';done={}
    if journal.exists():
        for l in journal.read_text().splitlines():
            try:d=json.loads(l)
            except json.JSONDecodeError:continue
            if d.get('status')=='complete':done[d['type']]=d
    high=H/f'pair49_n{n}_high_koszul{args.high_tag}.jsonl';other=set();seen_size=-1
    with journal.open('a') as f:
      for j,d,mask in choices:
        if j in done:continue
        if high.is_file() and high.stat().st_size!=seen_size:
            seen_size=high.stat().st_size
            for line in high.read_text().splitlines():
                try:record=json.loads(line)
                except json.JSONDecodeError:continue
                if record['proved_no_binary']:other.add(record['type'])
        if j in other:continue
        R=d['rank_type'];T=d['terms']
        filters=None;oline=[]
        if args.restrict_koszul:
            filters=[];scans=[]
            for q in range(3):
                u,v=(q+1)%3,(q+2)%3
                inp0=' '.join(map(str,[len(T)]+[row[k] for row in T for k in (q,u,v)]))+chr(10)
                Z=subprocess.run([str(H/'local_koszul_line_scan.run'),*map(str,(R[q],R[u],R[v],w-1,1024))],input=inp0,encoding='utf-8',capture_output=True,check=True)
                lines=Z.stdout.splitlines();word,D,cap,found=lines[-1].split()
                assert word=='complete';D,cap,found=map(int,(D,cap,found))
                assert cap==(w-1)*D
                rows=[tuple(map(int,L.split())) for L in lines[:-1]]
                assert [z for z,r in rows]==list(range(1,1<<R[q]))
                L=[z for z,r in rows if r<=cap];assert len(L)==found
                distinct=all(r>(w-2)*D for z,r in rows)
                filters.append(L)
                lspan=len(system_cols(L))
                scans.append({'mode':q,'dimension':R[q],'per_term':D,'cap':cap,'distinct':distinct,'admissible_span':lspan,'ranks':rows})
                if lspan<R[q] or (distinct and len(L)<w):oline.append(q);break
            G=H/f'pair49_n{n}_fano_filter_{j}.json'
            G.write_text(json.dumps({'type':j,'shape':R,'direction_scans':scans},separators=(',',':'))+chr(10))
            if oline:
                ans={'type':j,'mode':oline[0],'rank_type':R,'status':'complete','summary':'Koszul direction exclusion','weight':len(mask),'local':[],'ambient':[],'filter_certificate':G.name}
                print(json.dumps(ans,separators=(',',':')),file=f,flush=True)
                print('KOSZUL DIRECTION',j,len(mask),R,'counts',list(map(len,filters)),flush=True)
                if args.once:return
                continue
        def score(k):
            a,b=(k+1)%3,(k+2)%3
            if not args.prefer_lowslice:
                return R[a]+R[b],k
            M=[xor_words(sum(t[b]<<(j*R[b]) for j in bits(t[a])) for t in T if t[k]>>x&1) for x in range(R[k])]
            V=[0]*(1<<R[k]);L=Counter()
            for u in range(1,len(V)):
                v=u&-u;V[u]=V[u^v]^M[v.bit_length()-1]
                row=((V[u]>>(j*R[b]))&((1<<R[b])-1) for j in range(R[a]))
                L[len(system_cols(row))]+=1
            L2=L[2]
            return (bool(L2), ((1<<R[a])-1)*((1<<R[b])-1)*L2,L[1],R[a]+R[b],k)
        def priority(k):
            a,b=(k+1)%3,(k+2)%3
            return (len(filters[a])*len(filters[b]),score(k)) if filters is not None else score(k)
        m=min((k for k in range(3) if R[k]==d0),key=priority)
        A,B=(m+1)%3,(m+2)%3
        basis=[sum(x[B]<<(R[B]*k) for k in bits(x[A])) for x in T];assert len(system_cols(basis))==len(T)==n
        cmd=[str(H/args.engine),str(m),str(R[A]),str(R[B]),str(d0),str(w),str(n),'1','ambient']
        extra=[]
        if filters is not None:
            cmd.append('filters');extra=[x for k in (A,B,m) for x in [len(filters[k]),*filters[k]]]
        inp=' '.join(map(str,[x for w in T for x in w]+[len(basis)]+basis+extra))+chr(10)
        t0=time.monotonic();parts=H/f'pair49_n{n}_fano_{j}.partial';log=H/f'pair49_n{n}_fano_{j}.log'
        print('start',j,len(mask),R,flush=True)
        try:
            with parts.open('w') as fout:
                p=subprocess.run(cmd,input=inp,encoding='utf-8',stdout=fout,stderr=subprocess.PIPE,timeout=args.timeout,check=True)
        except subprocess.TimeoutExpired:
            print('TIMEOUT',j,round(time.monotonic()-t0,1),flush=True)
            continue
        L=parts.read_text().splitlines();assert L[-1].startswith('summary ')
        C=[]
        for l in L:
            if not l.startswith('NEW '):continue
            D=list(map(int,l.split()[1:]));X=tuple(tuple(D[k:k+3]) for k in range(0,len(D),3))
            assert len(X)==w and all(all(x) for x in X)
            assert xor_words(rank1(*x,R) for x in X)==xor_words(rank1(*x,R) for x in T)
            if args.prior_closed:assert not ({tuple(x) for x in T}&set(X)), 'Would contradict prior radius'
            C.append(X)
        parts.replace(log)
        Q=[]
        for u in sorted(mask) if C else ():
            J=set(bits(u));fix=[x for k,x in enumerate(S) if k not in J]
            r=fast_relative(S,u,d,n)
            assert set(apply_fast(x,r) for x in T)=={S[k] for k in J}
            for c in C:
                X=fix+[apply_fast(x,r) for x in c]
                assert len(X)==48
                lift=member(system_cols(jacobian(X,shape)),residual(X,shape,goal))
                if lift:print('MOD4 COMPATIBLE',j,u,flush=True)
                Q.append({'mask':u,'mod4':lift,'terms_mod2':X})
        ans={'type':j,'mode':m,'rank_type':R,'status':'complete','summary':L[-1],'lowranks':p.stderr,'weight':len(mask),'local':C,'ambient':Q}
        if filters is not None:ans.update(filter_certificate=G.name,eligible_directions=list(map(len,filters)))
        print(json.dumps(ans,separators=(',',':')),file=f,flush=True)
        print('complete',j,len(mask),p.stderr.strip(),L[-1],len(C),'secs',round(time.monotonic()-t0,2),flush=True)
        if args.once:return

def apply_fast(x,iso):
    R,L=iso;A=[0]*3
    for m,v in enumerate(x):
        y=0
        while v:
            k=v.bit_length()-1;w,i=L[m][k];v^=w;y^=i
        A[R[m]]=y
    return tuple(A)

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--high-tag',default='');a.add_argument('--already-peeled',action='store_true');a.add_argument('--restrict-koszul',action='store_true');a.add_argument('--prefer-lowslice',action='store_true');a.add_argument('--n',type=int,default=12);a.add_argument('--class-tag',default='');a.add_argument('--prior-closed',action='store_true');a.add_argument('--engine',default='deep_local_fano_frontier.run');a.add_argument('--ids',type=int,nargs='*');a.add_argument('--tag',default='');a.add_argument('--timeout',type=int,default=300);a.add_argument('--once',action='store_true')
    main(a.parse_args())

#!/usr/bin/env python3
"""C5 radius-ten concise/disjoint substitutions after exact uniqueness and mod4 cuts."""
from pair49_shrink import *
from deep_n9_candidate_ambient import relative,apply_routes
from local_outer_mod4_obstruction import orbits
import argparse

def spectral_score(T,R,m,eligible):
    """Select an exact mandatory-productive quotient chart when available."""
    a,b=(m+1)%3,(m+2)%3
    Ra,Rb,Rc=R[a],R[b],R[m];w=Rc+3
    Ta=[xor_words(sum(t[b]<<(j*Rb) for j in bits(t[a])) for t in T if t[m]>>q&1) for q in range(Rc)]
    A=set(eligible[a]);B=set(eligible[b]);S=[0];rank=[0];Z=[]
    mask=(1<<Rb)-1
    for v in range(1,1<<Rc):
        j=(v&-v).bit_length()-1;x=Ta[j]^S[v^(1<<j)];S.append(x)
        rows=[(x>>(i*Rb))&mask for i in range(Ra)]
        h=len(system_cols(rows));rank.append(h)
        if h==1 and sum(1<<i for i,y in enumerate(rows) if y) in A and next(y for y in rows if y) in B: Z.append(v)
    Z=system_cols(Z);dim=len(Z)
    mandatory=dim+7<w
    if dim+7==w:
        Q={}
        for i,k in enumerate(rank):
            r=i
            for j,u in sorted(Z.items(),reverse=True):
                if r>>j&1:r^=u
            Q[r]=min(Q.get(r,100),k)
        assert len(Q)==16
        mandatory=True
        for h in range(1,1<<Rc):
            W=[q for q in Q if (q&h).bit_count()%2]
            if len(W)==8 and sum(Q[q]>3 for q in W)<=1 and all(k<=4 for q,k in Q.items() if not (q&h).bit_count()%2):
                mandatory=False;break
    return (len(eligible[a])*len(eligible[b]),not mandatory,rank.count(2),dim,m)

def main(args):
    name=args.name
    F=json.loads((H/f'deep_removals_types_{name}_n10_orbits.json').read_text())
    W=json.loads((H/f'deep_removals_{name}_n10_postcodim1_masks_local_outer_mod4_0_201_isotopes.json').read_text())
    live=set(W['not_blocked']);S=list(map(tuple,read(name)));ext=None
    if name=='AT47' and (H/'deep_n10_AT47_cross_exact.json').exists():
        ext=json.loads((H/'deep_n10_AT47_cross_exact.json').read_text())
    J=H/f'deep_n10_{name}_fano.jsonl';done=set()
    if ext:done.update(map(int,ext['no_binary_disjoint']))
    if J.exists():
        for l in J.read_text().splitlines():
            try:u=json.loads(l)
            except json.JSONDecodeError:continue
            if u['status']=='complete':done.add(u['type'])
    stopped=set();count=0
    while True:
        valid=set();seen_min=set()
        if ext:valid.update(map(int,ext['known_unique']))
        Q=H/f"deep_n10_fast_min{'_C5' if name=='C5' else ''}.journal.jsonl"
        for l in Q.read_text().splitlines():
            try:u=json.loads(l)
            except json.JSONDecodeError:continue
            i=u['type'];seen_min.add(i)
            if u['decompositions']==[[list(x) for x in sorted(map(tuple,F[i]['terms']))]]:valid.add(i)
        ready=[(i,d,set(d['masks'])&live) for i,d in enumerate(F) if i in valid and i not in done and i not in stopped and max(d['rank_type'])==8]
        ready=sorted((t for t in ready if t[2]),key=lambda t:(-len(t[2]),t[0]))
        if args.pick:ready=[t for t in ready if t[0] in args.pick]
        if not ready:
            if not args.follow or len(seen_min)>=sum(max(d['rank_type'])==8 for d in F):break
            time.sleep(8);continue
        for i,d,Z in ready:
            R=d['rank_type'];T=d['terms'];w=11;q0=list(range(3));eligible=[];cuts=[]
            timer=time.monotonic();reason=None
            if args.unfiltered:eligible=[list(range(1,1<<r)) for r in R]
            for m in q0 if not args.unfiltered else ():
                a,b=(m+1)%3,(m+2)%3
                inp=' '.join(map(str,[len(T)]+[row[k] for row in T for k in (m,a,b)]))+chr(10)
                K=subprocess.run([str(H/'local_koszul_line_scan.run'),*map(str,(R[m],R[a],R[b],w-1,1024))],input=inp,encoding='utf-8',capture_output=True,check=True)
                lines=K.stdout.splitlines();word,D,cap,k=lines[-1].split()
                assert word=='complete' and int(cap)==(w-1)*int(D)
                X={int(s.split()[0]):int(s.split()[1]) for s in lines[:-1]}
                assert len(X)==(1<<R[m])-1
                U=sorted(j for j,r in X.items() if r<=int(cap));assert len(U)==int(k)
                r=len(system_cols(U));distinct=all(h>(w-2)*int(D) for h in X.values())
                eligible.append(U);cuts.append({'mode':m,'denominator':int(D),'cut':int(cap),'ranks':X})
                if r<R[m] or (distinct and len(U)<w):
                    reason=f'Koszul mode {m} span={r} allowed={len(U)}';break
            C=[];m=None;summ=reason
            if reason is None:
                M=[k for k in range(3) if R[k]==8]
                if args.prefer_productive or args.only_mandatory:
                    scores=[spectral_score(T,R,k,eligible) for k in M]
                    if args.only_mandatory:scores=[q for q in scores if not q[1]]
                    if not scores:stopped.add(i);continue
                    m=min(scores)[-1]
                else:m=min(M,key=lambda k:len(eligible[(k+1)%3])*len(eligible[(k+2)%3]))
                a,b=(m+1)%3,(m+2)%3
                domain=len(eligible[a])*len(eligible[b])
                if args.max_domain and domain>args.max_domain:
                    stopped.add(i);continue
                args0=[str(H/args.engine),*map(str,(m,R[a],R[b],8,w,10,0)),'filters']
                P0=[z for t in T for z in t]+[z for q in (a,b,m) for z in (len(eligible[q]),*eligible[q])]
                inp=' '.join(map(str,P0))+chr(10)
                try:
                    p=subprocess.run(args0,input=inp,encoding='utf-8',capture_output=True,timeout=args.seconds)
                except subprocess.TimeoutExpired:
                    print('TIMEOUT',i,len(Z),R,flush=True);stopped.add(i);continue
                if p.returncode==4 and 'UNSUPPORTED occupancy' in p.stderr:
                    print('UNKNOWN occupancy',i,len(Z),R,flush=True);stopped.add(i);continue
                p.check_returncode()
                L=p.stdout.splitlines();assert L[-1].startswith('summary ')
                summ=L[-1]
                for l in L:
                    if not l.startswith('NEW '):continue
                    V=list(map(int,l.split()[1:]));X=tuple(tuple(V[x:x+3]) for x in range(0,len(V),3))
                    assert len(X)==11 and all(all(x) for x in X)
                    assert xor_words(rank1(*x,R) for x in X)==xor_words(rank1(*x,R) for x in T)
                    assert not ({tuple(x) for x in X}&{tuple(t) for t in T})
                    C.append(X)
                (H/f'deep_n10_{name}_fano_{i}.log').write_text(p.stdout+p.stderr)
            P=[]
            if C:
              print('BINARY MODELS',i,len(C),len(Z),flush=True)
              W0,_=orbits(Z,name)
              for q,O in W0:
                J0=set(bits(q));I=relative(S,q,d)
                assert {apply_routes(z,I) for z in T}=={S[k] for k in J0}
                A0=[z for k,z in enumerate(S) if k not in J0]
                for c in C:
                    X=A0+[apply_routes(z,I) for z in c];assert len(X)==48
                    assert xor_words(rank1(*z,shape) for z in X)==goal
                    f=member(system_cols(jacobian(X,shape)),residual(X,shape,goal))
                    if f:print('MOD4 COMPATIBLE',i,q,len(O),flush=True)
                    P.append({'mask':q,'orbit':O,'compatible_mod4':f,'terms_mod2':X})
            R0={'type':i,'mode':m,'status':'complete','summary':summ,'weight':len(Z),'local':C,'ambient':P,'cuts':cuts}
            with J.open('a') as f:print(json.dumps(R0,separators=(',',':')),file=f,flush=True)
            print('complete',i,len(Z),R,summ,list(map(len,eligible)),'binary',len(C),'t',round(time.monotonic()-timer,3),flush=True)
            done.add(i);count+=1
            if args.top and count>=args.top:return
        if not args.follow:break
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--max-domain',type=int,default=0);a.add_argument('--engine',default='deep_local_fano_novel_essential.run');a.add_argument('--seconds',type=int,default=120);a.add_argument('--top',type=int,default=0);a.add_argument('--follow',action='store_true');a.add_argument('--name',choices=['C5','AT47'],default='C5');a.add_argument('--unfiltered',action='store_true');a.add_argument('--prefer-productive',action='store_true');a.add_argument('--only-mandatory',action='store_true');a.add_argument('--pick',nargs='*',type=int);main(a.parse_args())

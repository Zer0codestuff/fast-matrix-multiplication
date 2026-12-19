"""One-pivot A affine exchange after the independent C-synthetic column swap."""
from fractions import Fraction as F
from collections import defaultdict, Counter
from functools import cache
from pathlib import Path
from itertools import combinations
from random import Random
import sys,time,json
from compile_E35_odd_steiner import build_map,raw_module,rebase,explicit_completion,trace,Tape,N,E,System
from compile_E51_arithmetic import reverse_gap_formula,full_portfolio,multishear
from E37_odd_deleted_row_fill import tkey
from compile_E51_combined_cuts import transfer
from complete_fmm_crop import rows
from materialize_E51_synthetic_C import exchange_A
HERE=Path(__file__).resolve().parent

def run(n,K,h,variant=None):
    d=n//2;a=2*d-len(K);M=raw_module(n,False);P,Q=rebase(n);Fill,S=explicit_completion(n,(0,));_,proj,_,_=multishear(n,K);start=time.monotonic()
    tags=tuple((k,w,s)for f,T in trace(M,d)for k,w,s in T);I={tkey(t):i for i,t in enumerate(tags)}
    build=lambda p,**kw:build_map(n,p,S,Fill,P,Q,True,True,set(),tuned=True,external=True,project=proj,**kw)
    A0,V0=build(0);A1,V1=build(0,row_ghost=True);X=reverse_gap_formula(A0,V0,I,K,d,True);assert len(X)==A1.n-A0.n
    if variant:X,swaps=exchange_A(A0,A1,V0,V1,I,tags,X,K,d,h,variant)
    else:swaps=[]
    ev=transfer(A0,A1,X);A=tuple(ev(v).x for v in V1)
    B0,B=build(1);C0,_=build(2);C1,V1C=build(2,synthetic_column_ghost=True);Y=[C0.zero]*n
    Y[-1]=-C0.atom(2*d*a+h)-C0.atom(2*d*a+d-1)
    evc=transfer(C0,C1,Y);C=tuple(evc(v).x for v in V1C)
    rawp,_=full_portfolio(d,K,True,True,True);pids=[I[tkey(q)]for q in rawp];g=len(pids);F0=Tape(g);Z=[0]*len(tags)
    for i,j in enumerate(pids):Z[j]=-F0.atom(i).x
    V=reverse_gap_formula(F0,Z,I,K,d,True);R0=rows(F0);coeff=[R0(x.x)for x in V]
    def comp(Y,Z,s):
        for j,q in Z.items():
            w=Y.get(j,F(0))+s*q
            if w:Y[j]=w
            else:Y.pop(j,None)
        return Y
    @cache
    def df(i):
        if i<0:return {v:-w for v,w in df(-i).items()}
        if i<=A0.n:return {}
        if i<=A1.n:return coeff[i-A0.n-1]
        op,u,v=A1.code[i]
        return {k:z*v for k,z in df(u).items()} if op=='S' else comp(dict(df(u)),df(v),F(1))
    for j,k in enumerate(pids):assert df(V1[k])=={j:F(1)},(tags[k],df(V1[k]))
    if swaps:
        swap=dict(swaps);npids=[I[tkey(swap.get(p,p))] for p in rawp];H=System()
        for j,k in enumerate(npids):assert H.add(df(V1[k]),{j:F(1)},j)[0]==1
        Y=H.solution(g);coeff=[R0(x.x) for x in V];cf=[]
        for r in coeff:
            T={}
            for i,v in r.items():comp(T,Y[i],v)
            cf.append(T)
        coeff=cf;df.cache_clear();pids=npids
        for j,k in enumerate(pids):assert df(V1[k])=={j:F(1)}
    rp=Random(519700+n)
    def fp(T,p):
        U=[0,*[rp.randrange(p) for _ in range(T.n)]];r=lambda k:U[k] if k>=0 else -U[-k]
        for k,a,b in T.code[T.n+1:]:U.append((r(a)+r(b)if k=='A'else r(a)*b.numerator*pow(b.denominator,-1,p))%p)
        return U
    primes=(1000000007,1000000009);FA0,FA1=(fp(A0,p)for p in primes);FB,FC=(fp(T,primes[0])for T in (B0,C0))
    RA,RB,RC=map(rows,(A0,B0,C0))
    support=[i for i in range(len(tags)) if ((FB[abs(B[i])] or RB(B[i])) and (FC[abs(C[i])] or RC(C[i])))]
    S=set(support);deg=[defaultdict(list)for _ in range(g)];zero=[set()for _ in range(g)]
    for i in support:
        u=A[i];H=df(V1[i]);v0=FA0[abs(u)];v1=FA1[abs(u)]
        if u<0:v0=-v0;v1=-v1
        if not H:continue
        if not (v0 or v1):
            if RA(u):raise RuntimeError('unlikely double-prime fingerprint miss')
            for j in H:zero[j].add(i)
            continue
        for j,w in H.items():
            key=tuple(v*w.denominator*pow(w.numerator,-1,p)%p for v,p in zip((v0,v1),primes))
            deg[j][key].append(i)
    rules=json.loads((E/'E38-odd-multishear-cubic-pair-identity.json').read_text());guard=set()
    for trial in combinations(K,3):
        for b in rules:
            for (k,v,s),_ in b['terms']:guard.add(I[tkey((k,tuple(trial[u]for u in v),s))])
    if '--pair-search-fast' in sys.argv:
        return pair_scan_fast(n,K,h,variant,g,pids,support,guard,A,V1,df,RA,FA0,primes[0],tags,zero,start)
    if '--pair-search' in sys.argv:
        return pair_scan(n,K,h,variant,g,pids,support,guard,A,V1,df,RA,FA0,FA1,primes,tags,zero,start)
    out=[]
    for j,D in enumerate(deg):
        for V in D.values():
            if len(V)<=len(zero[j]) or set(V)&guard:continue
            u0=V[0];w0=df(V1[u0])[j];q={k:v/w0 for k,v in RA(A[u0]).items()}
            check=[i for i in V if RA(A[i])=={k:v*df(V1[i])[j] for k,v in q.items()}]
            if len(check)<=len(zero[j]):continue
            rec=dict(delta=len(check)-len(zero[j]),pivot=tags[pids[j]],column=j,lost=[tags[i]for i in sorted(zero[j])],gained=[tags[i] for i in check],new_pivot=tags[u0],delta_signal=[(k,str(-v))for k,v in sorted(q.items())])
            out.append(rec)
    out.sort(key=lambda q:(-q['delta'],str(q['pivot'])))
    largest=sorted((max(map(len,D.values()),default=0)-len(zero[j]),tuple(tags[pids[j]]))for j,D in enumerate(deg))
    L=dict(n=n,K=K,C_target=h,chart_size=g,variant=variant,raw_support=len(support),positive_exact=out,max_fingerprint_profit=largest[-5:],seconds=time.monotonic()-start)
    (HERE/f"B-E51-SYNTHETIC-C-A-EXCHANGE-n{n}-k{len(K)}-h{h}{('-'+variant if variant else '')}.json").write_text(json.dumps(L,indent=2)+'\n')
    print({k:v if k!='positive_exact' else [(r['delta'],r['pivot'],r['new_pivot']) for r in v] for k,v in L.items()},flush=True)
def pair_scan_fast(n,K,h,variant,g,pids,support,guard,A,V1,df,RA,fp,p,tags,zero,start):
    import subprocess
    group=[set()for _ in range(g)];slopes={};H={}
    for i in support:
        u=A[i];r=df(V1[i])
        if not r:continue
        slopes[i]=r;H[i]=(fp[abs(u)] if u>=0 else -fp[abs(u)])%p
        for j in r:group[j].add(i)
    cap=int(next((s.split('=',1)[1]for s in sys.argv if s.startswith('--pair-cap=')),'460'));active=[j for j in range(g)if len(group[j])<=cap]
    @cache
    def mod(q):return q.numerator*pow(q.denominator,-1,p)%p
    @cache
    def scale(u,v):
        w=u or v;R=(u/w,v/w);return (mod(R[0]),mod(R[1]),mod(-1/w),R)
    certified=0;direction_pairs=0;two_directions=0
    assert set(pids)<=set(support), 'every current pivot needs a live B,C support'
    def cases():
        nonlocal certified,direction_pairs,two_directions
        yield str(p)
        for l,r in combinations(active,2):
            J=group[l]|group[r]
            if not J:continue
            yield f'{l} {r} {len(J)} {len(zero[l]|zero[r])}'
            R={}
            for i in J:
                x,y=slopes[i].get(l,F(0)),slopes[i].get(r,F(0));u,v,s,QR=scale(x,y)
                r0=R.setdefault((u,v),QR);assert r0==QR,(l,r,r0,QR)
                yield f'{u} {v} {s*H[i]%p} {i}'
            certified+=1;direction_pairs+=len(R);assert len(R)>=2;two_directions+=int(len(R)==2)
    print('preparing',len(active),'directions at support cap',cap,flush=True)
    b0=next((x.split('=',1)[1]for x in sys.argv if x.startswith('--pair-budget=')),'1000000000')
    split=subprocess.run([str(HERE/'E51_pair_pivot_probe.run'),b0],input='\n'.join(cases())+'\n',text=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True)
    print(split.stderr,flush=True)
    def lin(A,x,B,y):return {j:v for j in set(A)|set(B) if (v:=x*A.get(j,F(0))+y*B.get(j,F(0)))}
    hits=[];count=0
    for line in split.stdout.splitlines():
        l,r,score,i,j=map(int,line.split());count+=1
        α,β=slopes[i].get(l,F(0)),slopes[i].get(r,F(0));γ,δ=slopes[j].get(l,F(0)),slopes[j].get(r,F(0));D=α*δ-β*γ
        if not D:continue
        U=lin(RA(A[i]),-δ/D,RA(A[j]),β/D);V=lin(RA(A[i]),γ/D,RA(A[j]),-α/D)
        old=zero[l]|zero[r];good=set()
        for k in group[l]|group[r]:
            q=slopes[k];X=lin(U,q.get(l,F(0)),V,q.get(r,F(0)));R=RA(A[k])
            if X=={i:-v for i,v in R.items()}:good.add(k)
        if len(good)<=len(old) or (good-old)&guard:continue
        rec=dict(delta=len(good)-len(old),columns=[l,r],old=[tags[pids[l]],tags[pids[r]]],new=[tags[i],tags[j]],new_points=[tags[k] for k in sorted(good-old)],lost=[tags[k] for k in sorted(old-good)],modification=[[(i,str(z))for i,z in sorted(w.items())]for w in (U,V)])
        hits.append(rec);print(rec,flush=True)
    tag=f'n{n}-k{len(K)}-h{h}-{variant}'
    doc=dict(n=n,K=K,C_target=h,variant=variant,axis_count=len(active),axis_cap=cap,full_axis_count=g,cxx=split.stderr.strip(),candidates=count,positive=sorted(hits,key=lambda r:-r['delta']),rational_slope_injective_planes=certified,rational_slope_count=direction_pairs,planes_with_two_directions=two_directions,scope='all rational slope pairs inject into Fp, RHS in Z_(p), both independent old pivots present. If zero modular candidates, exact Q no profitable two-coordinate pivot in covered planes; other directions excluded. Each positive candidate would require exact confirmation.',secs=time.monotonic()-start)
    label=next((w.split('=',1)[1]for w in sys.argv if w.startswith('--pair-report=')),'');doc['intersection_budget']=int(b0)
    (HERE/f'B-E51-SYNTHETIC-C-A-PAIR-EXCHANGE-FAST-{tag}{label}.json').write_text(json.dumps(doc,indent=2)+'\n');print({k:v if k!='positive' else len(v)for k,v in doc.items()},flush=True)

def pair_scan(n,K,h,variant,g,pids,support,guard,A,V1,df,RA,FA0,FA1,primes,tags,zero,start):
    """Complete two-axis cohort search for all pivot pairs within a declared cost ceiling."""
    group=[set()for _ in range(g)];slopes={};H={}
    for i in support:
        u=A[i];r=df(V1[i])
        if not r:continue
        slopes[i]=r
        H[i]=tuple((v[abs(u)] if u>=0 else -v[abs(u)])%p for v,p in zip((FA0,FA1),primes))
        for j in r:group[j].add(i)
    cap=int(next((s.split('=',1)[1]for s in sys.argv if s.startswith('--pair-cap=')),'460'))
    active=[j for j in range(g)if len(group[j])<=cap];possible=[];counts=Counter()
    def mod(q,p):return q.numerator*pow(q.denominator,-1,p)%p
    @cache
    def normalized(a,b):
        pivot=a or b;return (a/pivot,b/pivot),tuple(mod(1/pivot,p) for p in primes)
    @cache
    def inverse(u,v):
        a,b=u;c,d=v;det=a*d-b*c
        if not det:return None
        return tuple(tuple(mod(q,p)for q in (d/det,-b/det,-c/det,a/det))for p in primes)
    def lins(A,x,B,y):return {j:v for j in set(A)|set(B) if (v:=x*A.get(j,F(0))+y*B.get(j,F(0)))}
    for l,r in combinations(active,2):
        N=group[l]|group[r];loss=len(zero[l]|zero[r]);E0=defaultdict(lambda:defaultdict(list));counts['pairs']+=1
        for i in N:
            V=slopes[i];u,z=normalized(V.get(l,F(0)),V.get(r,F(0)))
            key=tuple(-(v*k)%p for v,k,p in zip(H[i],z,primes));E0[u][key].append(i)
        D=list(E0)
        if sum(max(map(len,V.values()))for V in E0.values())<=loss:counts['pruned_direction_bound']+=1;continue
        max0=loss;S0=None;Q0=None;P0=None
        pairs=sorted(combinations(D,2),key=lambda q:len(E0[q[0]])*len(E0[q[1]]))
        budget=sum(len(E0[u])*len(E0[v])for u,v in pairs)
        if budget>180000:counts['large_intersections_skipped']+=1;continue
        counts['cohort_intersections']+=budget
        tested=set()
        for u,v in pairs:
            inv=inverse(u,v)
            if inv is None:continue
            for x,Y0 in E0[u].items():
                for y,Z0 in E0[v].items():
                    p0,p1=primes;a,b,c,d=inv[0];ap,bp,cp,dp=inv[1]
                    X0=((a*x[0]+b*y[0])%p0,(ap*x[1]+bp*y[1])%p1)
                    X1=((c*x[0]+d*y[0])%p0,(cp*x[1]+dp*y[1])%p1)
                    pt=(X0,X1)
                    if pt in tested:continue
                    tested.add(pt)
                    J=[]
                    for w in D:
                        α,β=w
                        z=tuple((mod(α,p)*a+mod(β,p)*b)%p for a,b,p in zip(X0,X1,primes))
                        J.extend(E0[w].get(z,()))
                    if len(J)<=max0 or (set(J)&guard).difference(zero[l]|zero[r]):continue
                    q0=Y0[0];q1=Z0[0]
                    α,β=slopes[q0].get(l,F(0)),slopes[q0].get(r,F(0));γ,δ=slopes[q1].get(l,F(0)),slopes[q1].get(r,F(0));det=α*δ-β*γ
                    U=lins(RA(A[q0]),-δ/det,RA(A[q1]),β/det);V=lins(RA(A[q0]),γ/det,RA(A[q1]),-α/det);J2=[]
                    for i in J:
                        c=slopes[i]
                        R=lins(U,c.get(l,F(0)),V,c.get(r,F(0)))
                        if R=={j:-w for j,w in RA(A[i]).items()}:J2.append(i)
                    if len(J2)>max0:max0=len(J2);S0=J2;Q0=(U,V);P0=(q0,q1)
        if S0 is not None:
            out=dict(delta=max0-loss,columns=[l,r],old=[tags[pids[l]],tags[pids[r]]],new=[tags[i]for i in P0],new_points=[tags[i]for i in S0 if i not in zero[l]|zero[r]],lost=[tags[i]for i in sorted((zero[l]|zero[r])-set(S0))],modification=[[(j,str(z))for j,z in sorted(z0.items())]for z0 in Q0])
            possible.append(out);print(out,flush=True)
    tag=f'n{n}-k{len(K)}-h{h}-{variant}'
    doc=dict(n=n,K=K,C_target=h,variant=variant,axis_count=len(active),axis_cap=cap,full_axis_count=g,counts=dict(counts),positive=sorted(possible,key=lambda r:-r['delta']),secs=time.monotonic()-start)
    (HERE/f'B-E51-SYNTHETIC-C-A-PAIR-EXCHANGE-{tag}.json').write_text(json.dumps(doc,indent=2)+'\n');print({k:v if k!='positive' else len(v)for k,v in doc.items()},flush=True)

if __name__=='__main__':run(int(sys.argv[1]),tuple(map(int,sys.argv[2].split(','))),int(sys.argv[3]),sys.argv[4] if len(sys.argv)>4 else None)

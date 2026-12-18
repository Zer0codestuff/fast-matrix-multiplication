"""Search ternary sign lifts around rank313 binary flips and physical-index shears."""
from fmm_a144_signing_certificate_guided import *
import math

def physical(T,n,k,src,dst):
 a=n[k];b=n[(k+1)%3];j=(k+2)%3;c=n[j];m0=((1<<b)-1)<<(src*b);sh=(dst-src)*b;m1=sum(1<<(i*a+dst) for i in range(c));q=src-dst
 R=[]
 for w in T:
    w=list(w);u=w[k]&m0;v=w[j]&m1;w[k]^=u<<sh if sh>=0 else u>>(-sh);w[j]^=v<<q if q>=0 else v>>(-q);R.append(tuple(w))
 return tuple(sorted(R))

def nexts(T,n):
 yield from ((('flip',),x) for x in mutations(T))
 for k in range(3):
    for i,j in product(range(n[k]),repeat=2):
        if i!=j:yield ('ambient',k,i,j),physical(T,n,k,i,j)

def main():
 p=__import__('argparse').ArgumentParser();p.add_argument('input',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=58);p.add_argument('--depth',type=int,default=3);p.add_argument('--width',type=int,default=6);p.add_argument('--seed',type=int,default=33817);p.add_argument('--prior',type=Path);a=p.parse_args();start=time.monotonic();rng=Random(a.seed)
 n,W=data(a.input);D=[n[k]*n[(k+1)%3] for k in range(3)];T=norm(bits(W));assert len(T)==len(W)==313;C0=set(T)
 X0=as_f(T,D);va,R,G=encode(X0,n);p0,C,V=elim(R,[]);assert C;root=make_cert(n,C,R,n);assert root.excludes(T)
 certs=[root];seen={T};beam=[T];hist=[];found=None;attempts=[];cache_data={tuple(root.indices)}
 if a.prior:
    for X in json.loads(a.prior.read_bytes())['certificates']:
        t=tuple(X)
        if t not in cache_data:certs.append(Cert(t,n));cache_data.add(t)
 print('initial reusable certificates',len(certs),flush=True)
 for depth in range(1,a.depth+1):
    if time.monotonic()-start>a.seconds:break
    H={}
    for V in beam:
        for l,S in nexts(V,n):
            if S in seen:continue
            H[S]=l
    P=list(H);rng.shuffle(P);last=[];scores=Counter();complete=True
    H0=dict(depth=depth,parents=len(beam),new_neighbors=len(P));
    for S in P:
        if time.monotonic()-start>a.seconds:complete=False;break
        l=H[S];seen.add(S);scores['checked']+=1
        if len(S)!=313:scores['rank_changed_skip']+=1;continue
        ex=[x for x in certs if x.excludes(S)];
        if ex:
            scores['proved_by_reuse']+=1;last.append((len(ex),min(len(x.indices) for x in ex),-len(C0.intersection(S)),rng.random(),S));continue
        var,R,G=encode(as_f(S,D),n);P0,C,V=elim(R,[]);scores['exact_sign_systems']+=1
        if C:
            N=make_cert(n,C,R,n);assert N.excludes(S)
            if tuple(N.indices) not in cache_data:
                certs.append(N);cache_data.add(tuple(N.indices));scores['new_certificates']+=1
            last.append((1,len(N.indices),-len(C0.intersection(S)),rng.random(),S));continue
        scores['parity_feasible']+=1;rr,q=exact_or_sat(R,P0,var,9);attempts.append(dict(depth=depth,move=l,stage=rr));print('parity feasible',l,depth,rr,flush=True)
        if q is None:last.append((0,0,-len(C0.intersection(S)),rng.random(),S));continue
        E=[[list(0 for _ in range(D[j])) for j in range(3)] for i in range(313)]
        for j,(r,k,i) in enumerate(var,1):E[r][k][i]=-1 if q>>j&1 else 1
        from fmm_a03_targeted_flips import render
        f=a.out.with_name(a.out.stem+'-TERNARY-EXACT.json');render(n,E,f);found=str(f);break
    H0.update(scores=scores,complete=complete,certificates=len(certs));hist.append(H0);print(H0,flush=True)
    if found:break
    beam=[S for b,c,d,e,S in sorted(last)[:a.width]]
    if not beam:break
 with a.out.open('x') as q:json.dump(dict(source=str(a.input),certificates=[list(z.indices) for z in certs],levels=hist,exact_attempts=attempts,ternary_exact=found,
       scope='Only inspected binary supports reached by fixed-rank rank-one flips or physical-index shears; local search. Rank-312 is not pursued here.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()

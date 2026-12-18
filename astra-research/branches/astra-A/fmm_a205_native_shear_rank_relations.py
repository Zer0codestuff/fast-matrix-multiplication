"""Recover exact independent native-pool relations from recorded shear/merge construction."""
from fmm_a159_native_integral_pool_closure import *
import signal
from math import gcd


def fast(t,k,x,s=1):
    g=gcd(*x)
    if not g:return None
    if next(u for u in x if u)<0:g=-g
    a=list(t);a[k]=tuple(u//g for u in x)
    return tuple(a),g*s

def main():
 import argparse
 p=argparse.ArgumentParser();p.add_argument('a176',type=Path);p.add_argument('paired',type=Path);p.add_argument('out',type=Path);p.add_argument('--native',nargs='+',type=Path,required=True);p.add_argument('--sec',type=int,default=55);p.add_argument('--seed-relations',type=Path);a=p.parse_args()
 Z=json.loads(a.a176.read_bytes());W=json.loads(a.paired.read_bytes());N=[tuple(tuple(t) for t in s) for s in Z['native_base']];E=[tuple(tuple(t) for t in s) for s in Z['extra_columns']];L=N+E;sh=tuple(Z['shape']);base=Z['result'][0];last=Z['result'][-1];n0=base['directions'];n1=last['directions'];p0=65521
 assert n1==len(L) and len(set(L))==len(L) and Z['result'][0]['native_exact_rank_interval']==[1143,1143];P={t:i for i,t in enumerate(L)};H={};C=[];counts=Counter()
 def accept(Q,src,already=False):
    xx={i: int(c.numerator*pow(c.denominator,-1,p0)%p0) for i,c in Q.items() if i>=n0 and c.numerator%p0}
    while xx:
        h=min(xx);s=xx[h];W=H.get(h)
        if W is None:
            if not already:
                R={}
                for i,c in Q.items():
                    for j,v in sp((L[i],1),sh):R[j]=R.get(j,0)+c*v
                assert not any(R.values())
            v=pow(s,-1,p0);H[h]={k:c*v%p0 for k,c in xx.items()}
            C.append(dict(source=src,relation=[(i,c.numerator,c.denominator) for i,c in Q.items() if c]));counts[src]+=1;return
        for k,r in W.items():
            u=(xx.get(k,0)-s*r)%p0
            if u:xx[k]=u
            elif k in xx:del xx[k]
 def terms(entries):
    R={}
    for t,s in entries:R[P[t]]=R.get(P[t],0)+s
    return {i:F(v) for i,v in R.items() if v}
 Piv=[i if t==0 else len(N)+i for t,i in Z['pivot_labels']]
 for i,Z0 in Z['verified_sparse_full_triple_relations']:
    R={len(N)+i:F(-1)}
    for j,u,v in Z0:R[Piv[j]]=R.get(Piv[j],0)+F(u,v)
    accept(R,'A176-exact-rational',True)
 if a.seed_relations:
    for r in json.loads(a.seed_relations.read_bytes())['independent_projected_relations']:
        accept({i:F(v,d) for i,v,d in r['relation']},'known-'+r['source'],True)
 print('initial relation rank',len(H),flush=True)
 pool=set()
 for f in a.native:
    h,T=srcdata(f);assert h==sh;pool|={r for r,i in pack(T)}
 prev=tuple(sorted(pool));rounds=[];target=base['native_mod_rank']+(n1-n0)-last['native_mod_rank']
 def interrupted(*x):raise TimeoutError()
 signal.signal(signal.SIGALRM,interrupted);signal.alarm(a.sec)
 try:
    for rr in W['results']:
        if len(H)==target:break
        P0=tuple(sorted(pool));J=[defaultdict(list) for _ in range(3)];K=[defaultdict(list) for _ in range(3)];c0=Counter()
        for t,s in P0:
            for k in range(3):
                b0,b1=(k+1)%3,(k+2)%3;J[k][t[k]].append((t,s));K[k][(t[b0],t[b1])].append((t,s))
        start=time.monotonic()
        for k in range(3):
            i,j=(k+1)%3,(k+2)%3
            for G in K[k].values():
                for (u,s),(v,t) in combinations(G,2):
                    x=fast(u,k,tuple(s*x+t*y for x,y in zip(u[k],v[k])))
                    if x and x[0] in P:accept(terms([(u,s),(v,t),(x[0],-x[1])]),'exact-merge');c0['complete_merges']+=1
            for G in J[k].values():
                for (u,s),(v,t) in combinations(G,2):
                    if u[i]==v[i] or u[j]==v[j]:continue
                    for z in (1,-1,2,-2):
                        x=fast(u,i,tuple(x+z*y for x,y in zip(u[i],v[i])),s)
                        if not x or x[0] not in P:continue
                        y=fast(v,j,tuple(t*y-z*s*x for x,y in zip(u[j],v[j])))
                        if not y or y[0] not in P:continue
                        accept(terms([(u,s),(v,t),(x[0],-x[1]),(y[0],-y[1])]),'exact-shear');c0['complete_shears']+=1
                    if len(H)==target:break
                if len(H)==target:break
            if len(H)==target:break
        pool.update((tuple(tuple(w) for w in t),int(s)) for t,s,z in rr['inserted']);rounds.append(dict(round=rr['round'],relations=len(H),checked=c0));print(rounds[-1],time.monotonic()-start,flush=True)
 except TimeoutError:
    rounds.append(dict(timed_out=True,relations=len(H)))
 assert len(H)<=target
 X=dict(native_directions=n1,modular_native_lower=last['native_mod_rank'],first_catalog_exact_rank=1143,dependent_relations_rank=len(H),
        certified_native_upper=base['native_mod_rank']+(n1-n0)-len(H),exact_native_rank=last['native_mod_rank'] if len(H)==target else None,
        independent_projected_relations=C,counts=counts,rounds=rounds,source=str(a.a176),
        full_D13_quotient_nullity_2_certified=len(H)==target and last['D13_mod_quotient_rank']==311)
 with a.out.open('x') as q:json.dump(X,q,indent=2);q.write('\n')
 print({k:v if not isinstance(v,list) else len(v) for k,v in X.items()},flush=True)
if __name__=='__main__':main()

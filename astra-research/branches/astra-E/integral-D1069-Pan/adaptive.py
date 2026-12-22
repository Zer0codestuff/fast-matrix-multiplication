#!/usr/bin/env python3
"""Price mixed good/unit and scalar strips, as well as chart-level hybrid Pan pairing."""
from chart import *
from uniform_price import pairbest
from adaptive_control import pareto
import heapq,math

@lru_cache(None)
def lane(a,d,k):
    b=(a-1)%3
    if d==1:return tuple(int(p+q==0 and max(p,q)<INF)for p,q in orders(a,k))
    X=set(ids(k))
    return tuple(d*int(any(L and i//4 in X for i,(_,L) in enumerate(t[a]))
                      and any(L and i%4 in X for i,(_,L) in enumerate(t[b])))for t in S0)

def menu(a,cap,maxq=12,w=2,good_only_full=True):
    C=defaultdict(dict)
    dd=[()]+[(s,)for s in itertools.chain.from_iterable(itertools.product((q,), (15,) if good_only_full else range(1,16), (0,))for q in range(2,maxq+1))]
    scal=[tuple((1,k,0)for k in q)for n in range(w+1)for q in itertools.combinations_with_replacement(OPTIONS[a],n)]
    for d,g in itertools.product(dd,scal):
        L=d+g;n=sum(q*k.bit_count()for q,k,_ in L)
        if not(1<=n<=cap):continue
        row=tuple(map(sum,zip(*(lane(a,*s[:2])for s in L),strict=True)))
        if not any(row):continue
        C[n].setdefault(row,L)
    R={}
    for n,D in C.items():
        W=list(D.keys())
        val,i=pareto(np.array(W,dtype=np.int16),np.arange(len(W)))
        R[n]=(val,[D[W[j]]for j in i])
    return R

def load_prices(cap):
    z=json.loads((H/f'strong-prior-cap{cap}.json').read_text())
    C={tuple(s):v for s,v,p in z};K={tuple(s):p for s,v,p in z}
    return C,K

@lru_cache(None)
def edge_data(s,t,r,u):
    val,o,swap=pairbest(s,t)
    return r+u-val,val,o,swap

def best_pairs(sh,r):
    r0=sum(r);V=[];types=defaultdict(list)
    for i,(s,v)in enumerate(zip(sh,r,strict=True)):
        if v:types[s,v].append(i)
    for t,u in itertools.combinations_with_replacement(sorted(types),2):
        if t==u and len(types[t])<2:continue
        c,v,o,b=edge_data(t[0],u[0],t[1],u[1])
        if c>0:V.append((-c,t,u,v,o,b))
    ans=[]
    for c,t,u,v,o,b in sorted(V):
        while types[t] and types[u] and (t!=u or len(types[t])>=2):
            i,j=types[t].pop(),types[u].pop();r0+=c
            ans.append([j if b else i,i if b else j,v,o])
    return r0,ans

def plans(cap,w,full):
    C,K=load_prices(cap)
    lim=int(__import__("os").environ.get("CHART_LIMIT",cap))
    Q=[menu(a,lim,lim//4,w,full)for a in range(3)]
    p=np.zeros((cap+1,)*3,dtype=np.int32)
    for k in itertools.product(range(1,cap+1),repeat=3):
        p[k]=C[tuple(sorted(k))]
    best={};scount=0;paired_scans=0
    for A,B,H0 in itertools.product(*[sorted(R.items())for R in Q]):
        n=(A[0],B[0],H0[0]);y=tuple(sorted(n))
        # Skip trivially skinny cases already known exactly at naive count.
        if min(n)<2:continue
        aa,bb,cc=[x[1][0]for x in (A,B,H0)];deps=[x[1][1]for x in(A,B,H0)]
        z=p[aa[:,None,None,:],bb[None,:,None,:],cc[None,None,:,:]].sum(axis=-1)
        scount+=z.size;mv=int(z.min())
        if mv*100>120*C[y]:continue
        k=z.ravel().argsort()[:min(7,z.size)]
        for t in k:
            ro=np.unravel_index(t,z.shape)
            ordinary=int(z[ro])
            if ordinary*100>120*C[y]:break
            sh=tuple(zip(*[tuple(map(int,x[k0]))for x,k0 in zip((aa,bb,cc),ro,strict=True)],strict=True))
            r=[int(p[h])for h in sh];cost,G=best_pairs(sh,r);paired_scans+=1
            q0=dict(n=n,shape=y,config=[d[i]for d,i in zip(deps,ro,strict=True)],ordinary=ordinary,hybrid=cost,
                pair_count=len(G),pairs=G,prior=C[y],prior_recipe=K[y],widths=sh)
            if y not in best or (cost,ordinary)<(best[y]['hybrid'],best[y]['ordinary']):best[y]=q0
    print(scount,paired_scans,len(best),flush=True)
    return list(best.values())
def main():
    cap=int(sys.argv[1])if len(sys.argv)>1 else 48
    w=int(sys.argv[2])if len(sys.argv)>2 else 2
    full=bool(int(sys.argv[3]))if len(sys.argv)>3 else True
    D=plans(cap,w,full)
    z=[x for x in D if x['hybrid']<x['prior']]
    for x in sorted(z,key=lambda x:x['hybrid']-x['prior']):print(x,flush=True)
    for x in sorted(D,key=lambda x:(x['hybrid']/x['prior'],not x['pair_count']))[0:40]:
        print('near',x['shape'],x['ordinary'],x['hybrid'],x['prior'],x['pair_count'],x['config'],flush=True)
    f=H/f'adaptive-{cap}-{w}-{int(full)}'+Path('') if False else H / (f'adaptive-{cap}-{w}-{int(full)}' + (f'-{__import__("os").environ["CHART_LIMIT"]}' if 'CHART_LIMIT' in __import__('os').environ else '') + '.json')
    f.write_text(json.dumps(dict(output=D,strict=z),separators=(',',':'))+'\n')
    print(f,len(z),flush=True)
if __name__=='__main__':main()

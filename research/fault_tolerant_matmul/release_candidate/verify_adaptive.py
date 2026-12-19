"""Recompute the arbitrary-ring certificate from integer rows, then stress the generic decoder."""
from verify import D, U, V, W, states, get, bezout
from math import gcd
from itertools import combinations
from functools import reduce
from collections import defaultdict, Counter
import json,sys
def prime_factors(x):
    ans=set()
    for d in range(2,1+__import__('math').isqrt(x)):
        if d*d>x:break
        if x%d==0:ans.add(d)
        while x%d==0:x//=d
    if x>1:ans.add(x)
    return ans
def main(name):
    cert=json.loads((D/name).read_text());H,cols=get(name);t=len(H);assert t==cert['early']
    saved=0
    if "shared" in cert:
        sharing=cert["shared"];reused=dict(sharing["reused"]);res=sharing["residual"];saved=7-len(res);a,b=H[0]
        assert saved>0 and len(reused)==len(sharing["reused"]) and all(0<=idx<313 and d!=0 for idx,d in reused.items())
        for h in range(49):
            for k in range(63):
                i,j=divmod(h,7);l,m=divmod(k,9)
                expected=a[i]*b[m] if j==l else 0
                actual=sum(d*U[id][h]*V[id][k] for id,d in reused.items())+sum(a[i]*x[j]*y[l]*b[m] for x,y in res)
                assert actual==expected
        offsets={}
        for i,col in enumerate(W):
            sign=next(x for x in col if x); key=tuple(sign*x for x in col)
            off=sign*reused.get(i,0)
            if key in offsets:assert off==offsets[key]
            offsets[key]=off
        for i,col in enumerate(states):cols[i][0]-=offsets[col]
    n=len(states);pbar=set();counts=Counter()
    for v in cols:assert gcd(*v)==1
    for v,u in combinations(cols,2):
        div=reduce(gcd,(v[i]*u[j]-v[j]*u[i] for i,j in combinations(range(t),2)),0)
        assert div>0
        if div!=1:pbar|=prime_factors(div);counts[div]+=1
    assert sorted(pbar)==cert['exceptional_primes'] and counts=={int(k):v for k,v in cert['singular_gcd_counts'].items()}
    zero=(0,)*63;ws=states+[zero]*t
    def qrow(a,b):
        assert 0<a<128 and 0<b<512
        return [sum(x for z,x in enumerate(w) if a&(1<<(z%7)) and b&(1<<(z//7))) for w in ws]
    qcache={};sizes={};maxdep=0;nleaves=0
    for p in pbar:
        zz=defaultdict(list);lams=[]
        for i,col in enumerate(cols):
            first=next(x for x in col if x%p); scale=pow(first,-1,p)
            zz[tuple(x*scale%p for x in col)].append(i);lams.append(scale)
        groups={tuple(g) for g in zz.values() if len(g)>1}
        entries=cert['trees'][str(p)]
        assert {tuple(d['group']) for d in entries}==groups and len(entries)==len(groups)
        sizes[p]=max(map(len,groups),default=1)
        for ent in entries:
            def sub(tree,g,dep):
                nonlocal maxdep,nleaves
                if isinstance(tree,int):
                    assert g==[tree];maxdep=max(dep,maxdep);nleaves+=1;return
                assert dep<9-t
                key=tuple(tree['probe'])
                if key not in qcache:qcache[key]=qrow(*key)
                m=defaultdict(list)
                for i in g:m[lams[i]*qcache[key][i]%p].append(i)
                assert {str(x) for x in m}==set(tree['branches'])
                for obs,group in m.items():sub(tree['branches'][str(obs)],group,dep+1)
            sub(ent['tree'],ent['group'],0)
    # Generic decoder needs no characteristic test or division. Compare predicted
    # additive-group elements directly. A verified finite query pool suffices.
    Q=6; projections=list(qcache.values()); coeffs=list(qcache);bez=[bezout(c) for c in cols];total=0;worst=0;hist=Counter()
    # For single block errors, coordinates are multiples of one additive element.
    # Matrix fixtures exhaust physical single products in verify.py; test these
    # adaptive trees over cyclic subgroups of orders 2,3,6, which also occur in
    # 2x2 matrices over Z/6. Test every signature even if products share it.
    def decoder(syn,predicted_oracle):
        nonlocal worst,total
        possibilities=[]
        for i,(c,b) in enumerate(zip(cols,bez)):
            e=sum(u*v for u,v in zip(b,syn))%Q
            if all(e*x%Q==v for x,v in zip(c,syn)):possibilities.append((i,e))
        assert possibilities
        def plan(ids,depth):
            if len(ids)==1:return ids[0]
            if depth==0:return None
            opts=[]
            for q,row in enumerate(projections):
                bins=defaultdict(list)
                for idx in ids:
                    i,e=possibilities[idx];bins[row[i]*e%Q].append(idx)
                worstlen=max(map(len,bins.values()))
                if worstlen<len(ids):opts.append((worstlen,q,dict(bins)))
            opts.sort(key=lambda t:(t[0],t[1]))
            for _,q,bins in opts:
                kids={v:plan(group,depth-1) for v,group in bins.items()}
                if all(k is not None for k in kids.values()):return (q,kids)
            return None
        tr=plan(list(range(len(possibilities))),9-t)
        assert tr is not None;d=0
        while not isinstance(tr,int):
            q,children=tr;obs=predicted_oracle(projections[q]);tr=children[obs];d+=1
        worst=max(worst,d);total+=1;hist[d]+=1
        return possibilities[tr]
    for e in [1,2,3,4,5]:
        for j,c in enumerate(cols):
            s=[x*e%Q for x in c]
            i,ep=decoder(s,lambda q:q[j]*e%Q)
            assert all(x*ep%Q==y*e%Q for x,y in zip(ws[i],ws[j]))
    return dict(shape=[7,7,9],base_products=313,output_classes=n,unimodular_prefix=t,exceptional_primes=sorted(pbar),largest_ambiguity_by_prime=sizes,tree_leaves=nleaves,extra_tree_height=maxdep,query_pool=len(qcache),reused_savings=saved,all_ring_no_fault_products=313+7*t-saved,all_ring_worst_products=313+7*(t+maxdep)-saved,binary_information_lower=(n+1-1).bit_length(),generic_Z6_decoder_cases=total,generic_Z6_observed_depth_histogram=hist)
if __name__=='__main__':print(json.dumps(main(sys.argv[1] if len(sys.argv)>1 else 'adaptive4.json'),indent=2))

"""Exact F2 substitutions in A209's 38-product patch by paired dyad addition."""
from binary312_trade_census import *
from random import Random

def outer(u,v,D):
    return sum(v<<(D*i) for i in bits(u))

def decode(h,D):
    if not h:return 0,0
    first=h.bit_length()-1
    k=first//D;mask=(1<<D)-1;v=(h>>(k*D))&mask;u=1<<k
    h^=v<<(D*k)
    while h:
        k=(h.bit_length()-1)//D
        if ((h>>(k*D))&mask)!=v:return None
        h^=v<<(D*k);u^=1<<k
    return u,v

def reduce(S):
    U=set()
    for s in S:
        if all(s):
            if s in U:U.remove(s)
            else:U.add(s)
    while True:
        rep={}
        for i,t in enumerate(sorted(U)):
            for h in range(3):
                q=(h,t[(h+1)%3],t[(h+2)%3])
                if q in rep:break
                rep[q]=t
            else:continue
            u=rep[q];v=list(t);v[h]^=u[h];v=tuple(v)
            U.remove(u);U.remove(t)
            if all(v):
                if v in U:U.remove(v)
                else:U.add(v)
            break
        else:return frozenset(U)

def candidate_subsets(T,h,limit,roots=None):
    a,b=(h+1)%3,(h+2)%3
    W=[outer(t[a],t[b],D[b]) for t in T]
    # Only emit support touching the chosen roots.
    roots=set(range(len(T)) if roots is None else roots)
    for k in range(2,limit+1):
        for chosen in combinations(range(len(T)),k):
            if roots.isdisjoint(chosen):continue
            z=0
            for i in chosen:z^=W[i]
            w=decode(z,D[b])
            if w is not None:yield chosen,w

def apply(T,slots,h,w,pivot):
    a,b=(h+1)%3,(h+2)%3
    v=list(T[pivot]);v[a],v[b]=w
    K=[tuple(v)]
    for j in slots:
        if j==pivot:continue
        S=list(T[j]);S[h]^=T[pivot][h];K.append(tuple(S))
    return K

def initial(A,opt):
    patch=A[275:]
    hists=[]
    pool=set(A);small=[]
    ends=set(); root=set()
    for h in range(3):
        F=Counter();S=Counter()
        for slot,w in candidate_subsets(patch,h,opt.depth):
            F[len(slot),bool(all(w))]+=1
            if len(slot)>=2:root.update(slot)
            for x in slot:
                Q=apply(patch,slot,h,w,x)
                pool.update(t for t in Q if all(t))
                Z=reduce([t for i,t in enumerate(patch) if i not in slot]+Q)
                S[len(Z)]+=1
                if len(Z)<38:
                    small.append(dict(mode=h,slots=slot,pivot=x,new=sorted(Z)))
                else:
                    ends.add(Z)
        hists.append(dict(axis=h,dyad_unions=[[k,s,n] for (k,s),n in sorted(F.items())],rank_after=[[k,v] for k,v in sorted(S.items())]))
    return hists,pool,ends,small,root

def main(opt):
    T=load_all();A=T[0];assert exact(A)==target
    h,pool,ends,small,root=initial(A,opt)
    print('initial',h,'pool',len(pool),'ends',len(ends),'small',len(small),'active',len(root),flush=True)
    for q in small:
        assert exact(q['new'])==exact(A[275:])
        print('PATCH DECREASE',q,flush=True)
    full=set(A[:275]);lower=[]
    for E in ends:
        if len(reduce(E|full))<313:
            K=reduce(E|full);assert exact(K)==target;lower.append(sorted(K))
            print('BOUNDARY DECREASE',len(K),flush=True)
    opt.output.write_text(json.dumps(dict(initial=h,active_patch_indices=sorted(root),new_pool=sorted(pool),end_count=len(ends),patch_decrease=small,full_decrease=lower),indent=2)+'\n')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('output',type=Path);p.add_argument('--depth',type=int,default=5);main(p.parse_args())

from binary312_all_pair_segre_multibasis import *
from itertools import combinations
from functools import lru_cache
from time import monotonic

def span_has(V,R):
    for w in R:
        while w:
            p=w.bit_length()-1
            q=V.get(p)
            if q is None:return False
            w^=q
    return True

def choose(V,R,opt):
    rr=len(Linear(R).p);d=len(Linear(V).p);ann=d-rr;cur=int(opt.k)
    assert d>=cur>=rr and span_has(Linear(V).p,R)
    stat=Counter();seen=set();deadline=monotonic()+opt.seconds
    def f(C,R0):
        if monotonic()>deadline or stat["tested_hypers"]>opt.hypercap:
            stat["too_large"]+=1;return None
        E=Linear();base=[];Cn=[]
        for j in C:
            w=V[j]
            if E.push(w):base.append(j)
        n=len(base)
        if n<cur:return base
        if n-rr>opt.limit:
            stat['too_large']+=1
            return None
        # A basis of the current rank-one span is the local coordinate reference.
        basis=Dep.Quotient([V[j] for j in base])
        S=[basis.reduce(V[j]) for j in C]
        T=[basis.reduce(r) for r in R0]
        if any(Y[0] for Y in T):return None
        assert not any(Y[0] for Y in S)
        K2=list(Linear([c for _,c in T]).null(n))
        stat['tested_flats']+=1
        assert len(K2)==n-rr
        for z in span(K2):
            if not z:continue
            if monotonic()>deadline or stat["tested_hypers"]>opt.hypercap:
                stat["too_large"]+=1;break
            stat['tested_hypers']+=1
            L=tuple(j for j,(_,w) in zip(C,S) if not((w&z).bit_count()%2))
            if L in seen:continue
            seen.add(L)
            # If available dyads in ker z do not span that hyperplane, we may
            # still recurse on their (smaller) true span if it contains target.
            # When they miss target, every contained subspace also misses.
            W=Linear([V[j]for j in L])
            if not span_has(W.p,R0):
                stat['no_target']+=1;continue
            new=f(L,R0)
            if new is not None:return new
        return None
    K=f(tuple(range(len(V))),R)
    return K,stat

def scan(opt):
    A=load_all()[0];n=len(A);out=[]
    for h in opt.axes:
        p=Path(f'binary312_all_pair_segre_{opt.mode}_{h}.in')
        z=list(p.read_text().splitlines());dims=int(z[0]);Q=[tuple(map(int,l.split()))for l in z[1:]]
        assert Q[:313]==A and len(Q)==dims
        more={}
        for l in Path(f'binary312_all_pair_segre_{opt.mode}_{h}.txt').read_text().splitlines():
            p,q,*L=map(int,l.split());z=sum(c<<(64*j)for j,c in enumerate(L));assert z not in more
            check=0
            for j in bits(z):check^=Dep.pair(Q[j],h)
            assert check==outer(p,q,D[(h+2)%3]);more[z]=p,q
        assert all(1<<j in more for j in range(len(Q)))
        S=comp_of(more,len(Q));st=[];found=[]
        for I in sorted(S,key=len,reverse=True):
            L={i:j for j,i in enumerate(I)}
            def tr(c):return sum(1<<L[j]for j in bits(c))
            C=[c for c in more if c.bit_length()-1 in L];V=[tr(c)for c in C]
            T=[A[i][h] if i<313 else 0 for i in I]
            R=[sum(((v>>j)&1)<<i for i,v in enumerate(T))for j in range(D[h])]
            k=sum(j<313 for j in I);target_rank=len(Linear(R).p)
            if len(I)==1 and k==target_rank:continue
            assert k>=target_rank
            rec=dict(dim=len(I),dyads=len(C),target_rank=target_rank,baseline=k,raw_axis=h,indices=I)
            if k==target_rank:rec.update(status='exact-flat-rank')
            else:
                print('comp',h,rec,flush=True)
                opt.k=k
                G,stats=choose(V,R,opt)
                rec.update(computation=dict(stats),status='witness' if G is not None else 'unresolved' if stats['too_large'] else 'ruled out')
                if G is not None:
                    W=[C[j]for j in G]
                    Z=build(W,list(range(D[h])),h,T,L)
                    other=[A[i]for i in range(313)if i not in L];chg=[]
                    for v,w in zip(Z,W):
                        q=[0,0,0];q[h]=v;q[(h+1)%3],q[(h+2)%3]=more[w]
                        if v:chg.append(tuple(q))
                    E=reduce(other+chg)
                    assert len(E)<313 and exact(E)==target
                    print('FOUND',h,len(E),'slots',I,flush=True)
                    found.append(dict(removed=[i for i in I if i<313],replacement=chg,scheme=sorted(E)))
            st.append(rec)
        print('finished',h,'basis',len(Q),'Segre',len(more),'nontrivial',len(st),'wins',len(found),flush=True)
        out.append(dict(h=h,basis=len(Q),segre=len(more),components=st,winning=found))
    opt.output.write_text(json.dumps(out,indent=2)+'\n')

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('output',type=Path);p.add_argument('--mode',default='mixed');p.add_argument('--axes',nargs='+',type=int,default=[0,1,2]);p.add_argument('--limit',type=int,default=22);p.add_argument('--seconds',type=int,default=30);p.add_argument('--hypercap',type=int,default=250000)
    scan(p.parse_args())

#!/usr/bin/env python3
"""Support screen for quota-three with a transversal line and independent coset."""
from pair49_shrink import *
def gen(S,m,H0,args):
    A,B,C=[[t[(m+r)%3] for t in S] for r in (1,2,0)]
    D0=[sum(b<<(16*i) for i in bits(a)) for a,b in zip(A,B)]
    P0={a:b for a,b in zip(A,B)};P1={b:a for a,b in zip(A,B)}
    W={}
    for i,x in enumerate(D0):
        z=1<<i
        while x:
            k=x.bit_length()-1
            if k not in W:W[k]=(x,z);break
            y,u=W[k];x^=y;z^=u
        assert x
    pivots=sorted(W,reverse=True)
    def mat(a,b):return sum(b<<(16*i) for i in bits(a))
    @lru_cache(maxsize=180000)
    def quo(a,b):
        x=mat(a,b);z=0
        for k in pivots:
            if x>>k&1:u,v=W[k];x^=u;z^=v
        return x,z
    def rank1(x):
        V=[(x>>(16*j))&65535 for j in range(16)];S=set(V)-{0}
        if len(S)!=1:return None
        return sum(1<<j for j,v in enumerate(V) if v),next(iter(S))
    def axes(x):
        V=[(x>>(16*j))&65535 for j in range(16)]
        Y=[sum(((v>>j)&1)<<i for i,v in enumerate(V)) for j in range(16)]
        return list(system_cols(Y).values()), list(system_cols(V).values())
    G={}
    for u,r in H0['masks']:
      if r==2:
        x=xor_words(D0[i] for i in bits(u));aa,bb=axes(x)
        assert len(aa)==len(bb)==2
        for a,b in product((*aa,aa[0]^aa[1]),(*bb,bb[0]^bb[1])):
            if rank1(x^mat(a,b)) is None:continue
            q,k=quo(a,b)
            if q:G.setdefault(q,set()).add((a,b,k))
    def buckets(q,k,a,b):
        V=set(G.get(q,[(a,b,k)]))
        for x,y,z in list(V):
            for u,v in [(x,y^P0.get(x,0)),(x^P1.get(y,0),y)]:
                if u and v:
                    s,w=quo(u,v);assert s==q,(n,m,q,k,a,b,x,y,z,u,v,s,w,quo(x,y),P0.get(x),P1.get(y))
                    V.add((u,v,w))
        return sorted(V)
    def triples(u):
        x=xor_words(D0[i] for i in bits(u))
        AA,_=axes(x);assert len(AA)==3
        cc={xor_words(a for j,a in enumerate(AA) if i>>j&1):i for i in range(8)}
        V=[(x>>(16*j))&65535 for j in range(16)]
        Y=[sum((v>>j&1)<<i for i,v in enumerate(V)) for j in range(16)]
        BB=[sum((cc[y]>>k&1)<<j for j,y in enumerate(Y)) for k in range(3)]
        for pp in combinations(range(1,8),3):
            if len(system_cols(pp))!=3:continue
            aa=[xor_words(a for j,a in enumerate(AA) if i>>j&1) for i in pp]
            co={xor_words(a for j,a in enumerate(pp) if i>>j&1):i for i in range(8)}
            bb=[xor_words(BB[j] for j in range(3) if co[1<<j]>>k&1) for k in range(3)]
            U=[(*quo(a,b),a,b) for a,b in zip(aa,bb)]
            assert xor_words(mat(a,b) for _,_,a,b in U)==x
            if all(q for q,k,a,b in U) and len({q for q,k,a,b in U})==3:yield U
    F=json.loads((H/f'pair49_quota3_three_active_{args.index}.json').read_text())[m]
    W0=sorted(set(x[2] for x in F['bucket_entries']))
    rank=lambda U:len(system_cols(C[i] for i in bits(U)))
    ct=Counter();seen=set();note=[]
    @lru_cache(maxsize=60000)
    def admit(u):
        A=[]
        for v in W0:
            if not u&v:continue
            w=u|v
            if w.bit_count()-rank(w)>=4:A.append(v)
        return tuple(A)
    K={u:r for u,r in H0['masks'] if r<=2};K[0]=0
    R2=[u for u in sorted(K)]
    for q,g in list(G.items()):
        if not g:continue
        a,b,k=next(iter(g));G[q]=buckets(q,k,a,b)
    terms=[(q,*t) for q,g in G.items() for t in g]
    TA=defaultdict(set);TB=defaultdict(set)
    for ii,(q,a,b,f) in enumerate(terms):TA[a].add(ii);TB[b].add(ii)
    for u in R2:
      z=xor_words(D0[i] for i in bits(u));aa,bb=axes(z)
      if not aa:continue
      A0={xor_words(aa[j] for j in bits(k)) for k in range(1<<len(aa))}
      B0={xor_words(bb[j] for j in bits(k)) for k in range(1<<len(bb))}
      if len(aa)==2:index=set().union(*(TA[x] for x in A0),*(TB[x] for x in B0))
      else:index=range(len(terms))
      for ii in index:
        q,a,b,f=terms[ii]
        M=z^mat(a,b)
        if len(aa)==1:
            if aa[0]==a or bb[0]==b:continue
            X,Y=(a,aa[0]),(b,bb[0])
        else:
            X,Y=axes(M)
            if len(X)!=2:continue
        for i,j in product((*X,X[0]^X[1]),(*Y,Y[0]^Y[1])):
            Z=rank1(M^mat(i,j))
            if Z is None or (i,j)>Z:continue
            s,g=quo(i,j);t,k=quo(*Z)
            if not s or not t or s==t or s==q or t==q:continue
            U=sorted(((q,f,a,b),(s,g,i,j),(t,k,*Z)));Q=tuple(v[0] for v in U)
            if Q in seen:continue
            seen.add(Q);ct['planes']+=1
            L=[buckets(*v) for v in U]
            V=u
            for g in L:
                v=g[0][2]
                for a,b,w in g:V|=v^w
            ok=admit(V)
            if not ok:continue
            ct['admissible_planes']+=1;ct['admissible_supports']+=len(ok)
            if len(note)<args.keep:note.append((u,U,V,ok))
    print(m,len(R2),dict(ct),flush=True)
    return {'mode':m,'counts':ct,'sample':args.sample,'retained_plans':note}

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--index',default=0,type=int);p.add_argument('--mode',default=0,type=int)
    p.add_argument('--sample',default=0,type=int);p.add_argument('--seed',default=2554,type=int)
    p.add_argument('--keep',default=2000,type=int);args=p.parse_args()
    F=(P/'full_binary_rank49_population_flips.in').read_text().splitlines();i=args.index
    S=[tuple(map(int,l.split())) for l in F[50*i+1:50*(i+1)]]
    m=args.mode;A,B=[[t[(m+j)%3] for t in S] for j in (1,2)]
    inp=' '.join(map(str,A+B))+chr(10)
    Z=subprocess.run([str(H/'pair49_rank3.run'),'10000000','49'],input=inp,encoding='utf-8',capture_output=True,check=True)
    hh,ss,*L=Z.stdout.splitlines();assert int(ss.split()[2])<10000000
    masks=[list(map(int,l.split())) for l in L]
    X=gen(S,m,{'masks':masks},args)
    (H/(f'pair49_quota3_line_support_lowrank_{i}_{m}.json')).write_text(json.dumps(X,separators=(',',':'))+chr(10))

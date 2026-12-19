#!/usr/bin/env python3
"""Rank-three quotient with a line plus independent coset, on retained anchors."""
from pair49_shrink import *
def gen(S,m,H0,F,U0,cap,lowrank=False):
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
    low={u for u,r in H0['masks'] if r<=2}|{0}
    G0=defaultdict(list)
    for q,Y,u in U0['bucket_entries']:
        G0[u].append((q,tuple(tuple(t) for t in Y)))
    rt=lambda X:len(system_cols(X))
    ct=Counter();out=[];seen=set()
    @lru_cache(maxsize=40000)
    def nd(g):
        eligible=[]
        for k in range(1,len(g)+1):
          for L in combinations(g,k):
            u=0
            for _,_,x in L:u|=x^L[0][2]
            eligible.append((L,u))
        return eligible
    for w,U,V,ok in F['retained_plans']:
      Q=tuple(q for q,k,a,b in U);assert xor_words(Q)==0
      B0=[nd(tuple(buckets(*x))) for x in U]
      for X in product(*B0):
        L1=tuple(x[0] for x in X);k0=sum(len(g) for g in L1)
        if lowrank and any(xor_words(t[2] for t in g) not in low for g in product(*L1)):continue
        J0=xor_words(g[0][2] for g in L1)
        for g,v in X:J0|=v
        if J0.bit_count()<=k0:continue
        for v in ok:
          if not v&J0:continue
          J=J0|v;I=list(bits(J))
          if len(I)-rt(C[i] for i in I)<4:continue
          for q,Y in G0[v]:
            if q in Q:continue
            groups=L1+(Y,);K=sum(groups,());k=len(K)
            if k+1>len(I):continue
            k0=Q+(q,)
            sig=tuple((u,tuple(sorted(v))) for u,v in zip(k0,groups))
            if sig in seen:continue
            seen.add(sig);ct['ambient_sets']+=1
            q0=[];p=0
            for g in groups:
                q0.append(((1<<len(g))-1)<<p);p+=len(g)
            R=[q0[0]^q0[2],q0[1]^q0[2],q0[3]]
            P0={i:sum((t[2]>>i&1)<<j for j,t in enumerate(K)) for i in I}
            E0=system_cols(R);Jp=sorted(E0,reverse=True)
            def rowred(u):
                for h in Jp:
                    if u>>h&1:u^=E0[h]
                return u
            Rows=[rowred(P0[i]) for i in I]
            if len(set(Rows)-{0})<k+1 or rt(Rows)!=k-3:continue
            ct['label_feasible']+=1;nodes=0;seen_sol=set()
            def solve_rec(start,rows,labels,E):
                nonlocal nodes
                if nodes>=cap:return
                if len(rows)==k-3:
                    x=solve_system(R+rows,[0,0,0]+labels,k)
                    assert x is not None
                    if not all(x):return
                    key=tuple(x)
                    if key in seen_sol:return
                    seen_sol.add(key)
                    ch={i:xor_words(x[j] for j in bits(P0[i])) for i in I}
                    O={i for i in ch if ch[i]==C[i]}
                    if len(O)<k+1:return
                    def lift(a0,b0,c0):
                        T=[0]*3
                        for j,v in enumerate((a0,b0,c0)):T[(m+j+1)%3]=v
                        return tuple(T)
                    B1=[lift(a,b,c) for (a,b,u),c in zip(K,x)]
                    B1.extend(lift(a,b,c^ch.get(i,0)) for i,(a,b,c) in enumerate(zip(A,B,C)) if c^ch.get(i,0))
                    assert len(B1)==49+k-len(O)<=48
                    z=residual(B1,shape,goal);flag=member(system_cols(jacobian(B1,shape)),z)
                    ct['binary',len(B1)]+=1;ct['mod4']+=flag
                    out.append({'mode':m,'terms_mod2':B1,'compatible_mod4':flag,'omitted':sorted(O)})
                    if flag:print('MOD4 COMPATIBLE',O,flush=True)
                    return
                avail=set();ok0=0
                for u,i in zip(Rows,I):
                    x=0
                    while u:
                        h=u.bit_length()-1
                        if h not in E:break
                        t,v=E[h];u^=t;x^=v
                    if u:avail.add(u)
                    elif x==C[i]:ok0+=1
                if ok0+len(avail)<k+1:return
                for j in range(start,len(I)):
                    nodes+=1
                    if nodes>cap:return
                    u=Rows[j];x=C[I[j]]
                    while u:
                        h=u.bit_length()-1
                        if h not in E:break
                        t,v=E[h];u^=t;x^=v
                    if not u:continue
                    B=E.copy();B[h]=(u,x)
                    solve_rec(j+1,rows+[P0[I[j]]],labels+[C[I[j]]],B)
            solve_rec(0,[],[],{})
            ct['decoder_nodes']+=nodes
            if nodes>=cap:ct['decoder_capped']+=1
    print(m,dict(ct),flush=True)
    return {'mode':m,'counts':[[k,v] for k,v in ct.items()],'candidates':out}
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--index',default=0,type=int);p.add_argument('--mode',default=0,type=int)
    p.add_argument('--sample',default=300,type=int);p.add_argument('--lowrank',action='store_true');p.add_argument('--cap',default=50000,type=int);args=p.parse_args()
    i=args.index;m=args.mode
    F0=(P/'full_binary_rank49_population_flips.in').read_text().splitlines();S=[tuple(map(int,l.split())) for l in F0[50*i+1:50*(i+1)]]
    A,B=[[t[(m+j)%3] for t in S] for j in (1,2)]
    inp=' '.join(map(str,A+B))+chr(10)
    Z=subprocess.run([str(H/'pair49_rank2.run'),'10000000','49'],input=inp,encoding='utf-8',capture_output=True,check=True)
    hh,ss,*L=Z.stdout.splitlines();assert int(ss.split()[2])<10000000
    masks=[list(map(int,l.split())) for l in L]
    name=f'lowrank_{i}_{m}' if args.lowrank else f'{i}_{m}_{args.sample}'
    F=json.loads((H/f'pair49_quota3_line_support_{name}.json').read_text())
    X=json.loads((H/f'pair49_quota3_three_active_{i}.json').read_text())[m]
    W=gen(S,m,{'masks':masks},F,X,args.cap,args.lowrank)
    (H/(f'pair49_quota3_line_finish_{name}.json')).write_text(json.dumps(W,separators=(',',':'))+chr(10))

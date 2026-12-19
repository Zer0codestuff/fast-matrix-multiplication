#!/usr/bin/env python3
"""All rank48 binary bases containing a non-special old dyad span, modulo frame symmetries."""
from global_pairspan_bucket_exhaustive import *
def gen(n,m):
    S=read(n);a,b=(m+1)%3,(m+2)%3
    A,B,C=[[t[j] for t in S] for j in (a,b,m)]
    P=json.loads((H/'all_15_pairspan_rank2.json').read_text())
    W=next(z for z in P if z['name']==n and z['mode']==m);assert W['complete']
    assert sum(r==1 for u,r in W['masks'])==47
    def mat(a,b):return sum(b<<(16*i) for i in bits(a))
    D=[mat(a,b) for a,b in zip(A,B)]
    P0={a:b for a,b in zip(A,B)};P1={b:a for a,b in zip(A,B)}
    assert len(P0)==len(P1)==47
    E={}
    for i,x in enumerate(D):
        z=1<<i
        while x:
            k=x.bit_length()-1
            if k not in E:E[k]=(x,z);break
            u,v=E[k];x^=u;z^=v
        assert x
    def quo(x):
        z=0
        for k in sorted(E,reverse=True):
            if x>>k&1:u,v=E[k];x^=u;z^=v
        return x,z
    G={}
    for u,r in W['masks']:
        if r!=2:continue
        X=xor_words(D[i] for i in bits(u));Y=[(X>>(16*j))&65535 for j in range(16)]
        bb=list(system_cols(Y).values());aa=list(system_cols([sum(((z>>j)&1)<<i for i,z in enumerate(Y)) for j in range(16)]).values())
        assert len(aa)==len(bb)==2
        for a,b in product((*aa,aa[0]^aa[1]),(*bb,bb[0]^bb[1])):
            Z=X^mat(a,b)
            if len({(Z>>(16*j))&65535 for j in range(16)}-{0})!=1:continue
            q,k=quo(mat(a,b))
            if q:G.setdefault(q,set()).add((a,b,k))
    for q,g in G.items():
        L=set(g)
        for a,b,k in g:
            for x,y in [(a,b^P0.get(a,0)),(a^P1.get(b,0),b)]:
                if x and y:
                    v,u=quo(mat(x,y));assert q==v
                    L.add((x,y,u))
        G[q]=L
    Q=list(G.values())
    F=[A+[0],B+[0],C+[0]]
    H0=[]
    for d,T in [('direct',F),('transpose',[[trans(x) for x in F[1]],[trans(x) for x in F[0]],[trans(x) for x in F[2]]])]:
        D0,_=frames(F,T)
        for a,b,c,z,*s in D0:
            assert s[47]==47 and not z
            H0.append((d,a,b,inv(b),inv(c),s))
    def map_term(T,h):
        d,P,Q,I,J,s=h;a,b=T;x=mm(mm(P,a),I);y=mm(mm(Q,b),J)
        return (x,y) if d=='direct' else (trans(y),trans(x))
    terms=[tuple(sorted((a,b) for a,b,k in g)) for g in Q];idx={t:i for i,t in enumerate(terms)}
    assert len(terms)==len(idx)
    Out=[];ct=Counter();seen=set()
    for gi,g in enumerate(Q):
        g=sorted(g)
        if len(g)==2 and (g[0][2]^g[1][2]).bit_count()<=2:continue
        Z=[idx[tuple(sorted(map_term(t,h) for t in terms[gi]))] for h in H0]
        if min(Z)!=gi:continue
        ct['buckets']+=1
        L=[h for h,z in zip(H0,Z) if z==gi]
        T0={tuple(t[:2]):i for i,t in enumerate(g)}
        M=[(tuple(T0[map_term(t[:2],h)] for t in g),h[-1]) for h in L]
        for w in range(2,len(g)+1):
          for I in combinations(range(len(g)),w):
            Z=[tuple(sorted(p[i] for i in I)) for p,s in M]
            if min(Z)!=I:continue
            R=[s for z,(p,s) in zip(Z,M) if z==I]
            Y=[g[i] for i in I]
            if w==2 and (Y[0][2]^Y[1][2]).bit_count()<=2:continue
            ct['outside_subsets']+=1
            groups=defaultdict(list)
            for j in range(47):
                x=sum((((Y[r][2]^Y[0][2])>>j)&1)<<(r-1) for r in range(1,w))
                if x:groups[x].append(j)
            for v in combinations(groups,w-1):
                if len(system_cols(v))!=w-1:continue
                for J in product(*(groups[j] for j in v)):
                  miss=tuple(sorted(J))
                  if any(tuple(sorted(s[i] for i in miss))<miss for s in R):continue
                  ct['bases']+=1
                  rows=[(1<<w)-1];rhs=[0]
                  for j in miss:
                    rows.append(sum((item[2]>>j&1)<<i for i,item in enumerate(Y)));rhs.append(C[j])
                  X=solve_system(rows,rhs,w);assert X is not None
                  T=[(a,b,c) for (a,b,k),c in zip(Y,X) if c]
                  for j in range(47):
                    if j in miss:continue
                    v=C[j]^xor_words(X[i] for i,item in enumerate(Y) if item[2]>>j&1)
                    if v:T.append((A[j],B[j],v))
                  T=tuple(sorted(T));assert xor_words(rank1(*t,shape) for t in T)==goal
                  assert T not in seen;seen.add(T);ct[f'length_{len(T)}']+=1;Out.append(T)
    return {'name':n,'mode':m,'frame_symmetries':len(H0),'bucket_sizes':Counter(map(len,Q)),'counts':ct,'candidates':Out}
if __name__=='__main__':
    data=[]
    for n in sys.argv[1:] or ('AT47','KM47','C3','C4','C5'):
        G0=json.loads((H/f'{n}_ambient_pairspan_rankone.json').read_text())
        for W0 in G0:
            if len(W0['actual'])!=47:continue
            m=W0['mode'];Q=gen(n,m);data.append(Q)
            print(n,m,Q['frame_symmetries'],dict(Q['bucket_sizes']),dict(Q['counts']),flush=True)
            (H/'nonspecial_pairspan_superspaces.json').write_text(json.dumps(data,separators=(',',':'))+'\n')

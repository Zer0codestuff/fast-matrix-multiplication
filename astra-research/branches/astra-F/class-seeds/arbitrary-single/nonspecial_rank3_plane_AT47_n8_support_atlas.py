#!/usr/bin/env python3
"""Positive hunt from all support>=8 rank3 pairspan elements in non-special axes."""
from global_pairspan_plane_rank3 import *
def gen(n,m,H0):
    S=read(n);A,B,C=[[t[(m+r)%3] for t in S] for r in (1,2,0)]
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
    rank8=lambda W:len(system_cols(W))
    R3=[u for u,r in H0['masks'] if r==3 and u.bit_count()<=8]
    out=set();ct=Counter();seen=set();cache={}
    for u in R3:
      for U in triples(u):
        q0=tuple(sorted(x[0] for x in U))
        key=q0,u
        if key in seen:continue
        seen.add(key)
        if q0 not in cache:
            D1=set()
            for x in U:
              B0=buckets(*x)
              for v,w in combinations(B0,2):
                k=v[2]^w[2]
                if k.bit_count()<=8:D1.add(k)
            cache[q0]=D1
        L=cache[q0];w=u
        for z in L:w|=z
        if w.bit_count()<8:continue
        ct['eligible_planes']+=1
        VV={u}
        for z in L:VV|={v|z for v in VV if (v|z).bit_count()<=8}
        for v in VV-set(out):
          if v.bit_count()!=8:continue
          I=list(bits(v))
          if rank8([C[j] for j in I])!=7:continue
          if any(rank8([X[j] for j in I])==8 for X in (A,B)):continue
          if rank8([S[j][2] for j in I])==7:continue # F54 already
          out.add(v)
    print(n,m,'rank3',len(R3),'planes',len(seen),'eligible',dict(ct),'remaining candidate masks',len(out),flush=True)
    return {'name':n,'mode':m,'rank3':len(R3),'planes':len(seen),'counts':ct,'remaining':sorted(out)}
if __name__=='__main__':
    Q=json.loads((H/'all_15_pairspan_rank3.json').read_text());A=[]
    for W in Q:
        assert W['complete'];n,m=W['name'],W['mode']
        if n!='AT47':continue
        if sum(r==1 for u,r in W['masks'])!=47:continue
        A.append(gen(n,m,W))
        (H/'nonspecial_rank3_plane_AT47_n8_support_atlas.json').write_text(json.dumps(A,separators=(',',':'))+'\n')

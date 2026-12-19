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
    R3=[u for u,r in H0['masks'] if r==3 and u.bit_count()>=8]
    opts=[(u,sum(1<<j for j in u)) for u in sorted(circuits(C,3)[3])]
    out=[];counts=Counter();seen=set();bases=set()
    for u in R3:
      for U in triples(u):
        q0=tuple(sorted(x[0] for x in U))
        if q0 in seen:continue
        seen.add(q0)
        B0=[buckets(*x) for x in U]
        for J,J0 in opts:
          for i in range(3):
            j,k=(i+1)%3,(i+2)%3
            if len(B0[i])<2:continue
            for p,q in combinations(B0[i],2):
              xx=(p[2]^q[2])&J0
              if xx.bit_count()!=2:continue
              for y,z in product(B0[j],B0[k]):
                yy=(p[2]^y[2]^z[2])&J0
                if yy.bit_count()!=2 or yy==xx:continue
                Y=(p,q,y,z);rows=[7,11];rhs=[0,0]
                for g in J:
                  v=sum((t[2]>>g&1)<<r for r,t in enumerate(Y))
                  if len(system_cols(rows+[v]))>len(rows):rows.append(v);rhs.append(C[g])
                assert len(rows)==4
                X=solve_system(rows,rhs,4);assert X is not None
                R1=tuple(sorted((t[0],t[1],x) for t,x in zip(Y,X) if x))
                uid=J,R1
                if uid in bases:continue
                bases.add(uid)
                V=list(R1)
                for g in range(47):
                    if g in J:continue
                    f=C[g]^xor_words(X[r] for r,t in enumerate(Y) if (t[2]>>g)&1)
                    if f:V.append((A[g],B[g],f))
                V.sort();assert xor_words(rank1(*x,shape) for x in V)==goal
                counts[f'length_{len(V)}']+=1
                out.append(V)
    print(n,m,'rank3 high',len(R3),'planes',len(seen),'candidates',dict(counts),flush=True)
    return {'name':n,'mode':m,'rank3_high':len(R3),'planes':len(seen),'counts':counts,'candidates':out}
if __name__=='__main__':
    Q=json.loads((H/'all_15_pairspan_rank3.json').read_text());A=[]
    for W in Q:
        assert W['complete'];n,m=W['name'],W['mode']
        if len(sys.argv)>1 and n not in sys.argv[1:]:continue
        if sum(r==1 for u,r in W['masks'])!=47:continue
        A.append(gen(n,m,W))
        (H/'nonspecial_rank3_plane_high_support.json').write_text(json.dumps(A,separators=(',',':'))+'\n')

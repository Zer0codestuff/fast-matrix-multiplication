#!/usr/bin/env python3
"""Native row-pattern label obstruction for four-coset cap with two heavy groups."""
from pair49_shrink import *
def gen(S,m,H0):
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
    rank2={u for u,rk in H0['masks'] if rk==2}
    P0={}
    ct=Counter();out=[]
    for q,g in G.items():
        g=buckets(q,*[next(iter(g))[i] for i in (2,0,1)])
        for k in range(2,len(g)+1):
          for Y in combinations(g,k):
            x=[u^Y[0][2] for a,b,u in Y[1:]]
            B=system_cols(x)
            if len(B)!=k-1:continue
            R={0}
            for w in B.values():R|={v^w for v in R}
            if not any((v[2]^w[2]) in rank2 for v,w in combinations(Y,2)):continue
            u=0
            for y in x:u|=y
            if u.bit_count()<k-1:continue # other heavy support surplus is at most 3
            p=tuple(sorted(R))
            if p not in P0:P0[p]=[u,list(B.values()),[]]
            P0[p][-1].append((q,Y))
    F=list(P0.items());ct['heavy_patterns']=len(F)
    assert max(Y[0].bit_count()-len(Y[1])-1 for _,Y in F)<=3
    def count3(Q,old,atleast):
        if len(Q&old)>=atleast:return True
        if len(Q)==8:return False
        for x in old-Q:
            X=Q|{v^x for v in Q}
            if len(X&old)>=atleast:return True
            if len(X)==8:continue
            for y in old-X:
                Y=X|{v^y for v in X}
                if len(Y&old)>=atleast:return True
        return False
    for p,(u,L,L0) in F:
        k=len(L)+1;need=k+1
        if u.bit_count()<need:continue
        I=list(bits(u))
        row={j:sum(((x>>j)&1)<<i for i,x in enumerate(L)) for j in I}
        for size in range(need,len(I)+1):
          for O in combinations(I,size):
            P={};R=set();ct['eligible_heavy_omits']+=1
            for j in O:
                x,y=row[j],C[j]
                while x:
                    h=x.bit_length()-1
                    if h not in P:P[h]=(x,y);break
                    t,w=P[h];x^=t;y^=w
                if x or not y:continue
                R.add(y)
                if len(system_cols(R))>3:break
            else:
                r=len(system_cols(R));Q={0}
                for v in R:Q|={x^v for x in Q}
                # Five thin groups and at most five native C labels in
                # any common 3-space (independently verified).
                need_out=k+6-size
                old={x for j,x in enumerate(C) if j not in O}
                if r and not count3(Q,old,need_out):continue
                ct['label_feasible']+=1
                out.append({'heavy':L0,'matched_sites':O,'required_common_C':sorted(Q),'need_out':need_out})
    print(m,dict(ct),'survivors',len(out),flush=True)
    return {'mode':m,'counts':ct,'remaining':out}
if __name__=='__main__':
    i=int(sys.argv[1]) if len(sys.argv)>1 else 0
    F=(P/'full_binary_rank49_population_flips.in').read_text().splitlines();S=[tuple(map(int,l.split())) for l in F[50*i+1:50*(i+1)]]
    Y=[]
    for m in range(3):
        A,B=[[t[(m+j)%3] for t in S] for j in (1,2)]
        inp=' '.join(map(str,A+B))+chr(10)
        Z=subprocess.run([str(H/'pair49_rank2.run'),'10000000','49'],input=inp,encoding='utf-8',capture_output=True,check=True)
        hh,ss,*L=Z.stdout.splitlines();assert int(ss.split()[2])<10000000
        X=gen(S,m,{'masks':[list(map(int,l.split())) for l in L]});Y.append(X)
    (H/(f'pair49_quota3_six_one_heavy_{i}.json')).write_text(json.dumps(Y,separators=(',',':'))+chr(10))

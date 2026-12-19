#!/usr/bin/env python3
"""Check all support patterns for exactly three independent active cosets."""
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
    # Any group whose corrected native support has size <= the number
    # of its selected exterior products can be eliminated, contradicting
    # the complete no-shrink result for quotient dimension two.
    L=[];ct=Counter()
    for q,g in G.items():
        g=buckets(q,*[next(iter(g))[i] for i in (2,0,1)])
        for k in range(2,len(g)+1):
          for Y in combinations(g,k):
            u=0
            for z in Y:u|=z[2]^Y[0][2]
            if u.bit_count()<=k:continue
            L.append((q,Y,u))
            ct['bucket_support',u.bit_count(),k]+=1
    # Supports in disconnected groups can be repaired separately; a
    # globally improving count then improves some component on its own,
    # again contradicting the quotient-two theorem.
    points=sorted(set(t[2] for t in L))
    W={p:set(i for i,s in enumerate(points) if p&s) for p in points}
    ct['supports']=len(points);out=[]
    for i,u in enumerate(points):
      for j in range(i,len(points)):
        v=points[j]
        Q=(W[u]&W[v]) if not u&v else (W[u]|W[v])
        for k in Q:
            if k<j:continue
            w=points[k];T=u|v|w;ct['connected_support_triples']+=1
            r=len(system_cols(C[i] for i in bits(T)))
            if T.bit_count()-r<4:continue
            ct['possible_corank4']+=1;out.append((u,v,w,T,r))
    print(m,dict(ct),'remaining',len(out),flush=True)
    return {'mode':m,'counts':[[k,v] for k,v in ct.items()],'support_survivors':out,
            'bucket_entries':[list(x) for x in L] if out else []}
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
    (H/f'pair49_quota3_three_active_{i}.json').write_text(json.dumps(Y,separators=(',',':'))+chr(10))

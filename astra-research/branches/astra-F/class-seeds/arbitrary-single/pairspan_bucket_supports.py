#!/usr/bin/env python3
"""How many original products can a full-marginal one-extra surgery truly change?"""
from nonspecial_pairspan_superspaces import *
def gen(n,m,W):
    S=read(n);a,b=(m+1)%3,(m+2)%3
    A,B=[[t[j] for t in S] for j in (a,b)]
    def mat(a,b):return sum(b<<(16*i) for i in bits(a))
    D=[mat(a,b) for a,b in zip(A,B)]
    R1=[u for u,r in W['masks'] if r==1]
    P0={};P1={}
    for u in R1:
        v=xor_words(D[i] for i in bits(u));rows=[v>>(16*j)&65535 for j in range(16)]
        b=next(x for x in rows if x);a=sum(bool(x)<<j for j,x in enumerate(rows))
        P0[a]=b;P1[b]=a
    assert len(R1)==len(P0)==len(P1)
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
    best=0;arg=[];hist=Counter()
    for B0 in G.values():
        for k in range(2,len(B0)+1):
          for L in combinations(sorted(B0),k):
            Q=L[0][2];u=0
            for z in L[1:]:u|=z[2]^Q
            if u.bit_count()>16:continue
            hist[u.bit_count()]+=1
            if u.bit_count()>best:best=u.bit_count();arg=[]
            if u.bit_count()==best:arg.append([list(bits(u)),L])
    return {'name':n,'mode':m,'rank1_count':len(R1),'support_hist':hist,'max_support':best,'max_witnesses':arg}
if __name__=='__main__':
    Q=json.loads((H/'all_15_pairspan_rank2.json').read_text());A=[]
    for W in Q:
        assert W['complete']
        n,m=W['name'],W['mode'];R=gen(n,m,W);A.append(R)
        print(n,m,R['max_support'],dict(R['support_hist']),flush=True)
    (H/'pairspan_bucket_supports.json').write_text(json.dumps(A,separators=(',',':'))+'\n')

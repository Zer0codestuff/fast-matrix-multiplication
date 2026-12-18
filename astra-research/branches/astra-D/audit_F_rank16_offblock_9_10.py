"""Smaller independent rank-15 check of all final H=14 projector orbit representatives."""
from pathlib import Path
from itertools import product,combinations
from collections import defaultdict,Counter
import json,time

F=Path('../astra-F/rank48-public')
N='4x4x4_48_201'
def read(q):return json.load(open(F/(N+q+'.json')))
def bit(x):return x.bit_count()&1
def linear(a,M):
    z=0
    while a:
        i=(a&-a).bit_length()-1;a^=1<<i
        z^=M[i]
    return z
def basis(U):
    E={}
    for i,x in enumerate(U):
        w=x;l=1<<i
        while w:
            j=w.bit_length()-1
            if j in E:
                q,k=E[j];w^=q;l^=k
            else:
                E[j]=(w,l);break
    return E
def red(x,E):
    y=0
    for j in sorted(E,reverse=True):
        if (x>>j)&1:
            a,b=E[j];x^=a;y^=b
    return x,y
def span(B):
    K={0}
    for b in B:K|={v^b for v in K}
    return K
def trans(R,n):
    return [sum(int(v>>k&1)<<j for j,v in enumerate(R)) for k in range(n)]
def prod(A,B):return [linear(a,B) for a in A]
def inv(M):
    E=basis(M);assert len(E)==len(M)
    return [red(1<<j,E)[1] for j in range(len(M))]
def to_ab(z):
    if not z:return (0,0)
    b=next(z>>(4*j)&15 for j in range(4) if (z>>(4*j))&15)
    a=sum(int(z>>(4*j)&15==b)<<j for j in range(4))
    return a,b
def outer(a,b):
    return sum(int(a>>i&1)*b<<(4*i) for i in range(4))
def pack(R,d):return sum(r<<(d*i) for i,r in enumerate(R))
def unpack(x,d):return [x>>(d*i)&((1<<d)-1) for i in range(d)]
def prod4(x,y):return pack(prod(unpack(x,4),unpack(y,4)),4)
def pi(M):
    return pack([v>>4 for v in M[:4]],4)|(pack([v&15 for v in M[4:]],4)<<16)
def diag(M):
    return pack([v&15 for v in M[:4]],4),pack([v>>4 for v in M[4:]],4)
def conjugate(M,columns):
    C=trans(columns,8);return prod(prod(inv(C),M),C)
def verify_diag(C,IA,done):
    for k in range(len(C)):
        r=C[k]
        if not (IA[r[0]] and IA[r[1]]):return False
        for s in C[:k]:
            if prod4(r[0],s[0])!=prod4(s[0],r[0]) or prod4(r[1],s[1])!=prod4(s[1],r[1]):return False
    return True
def main():
    vals=read('_residual_8cube')['residual']
    S=[[sum((vals[(i*8+j)*8+k]&1)<<j for j in range(8)) for i in range(8)]for k in range(8)]
    P0=[[outer(a,b) for a,b in product(range(1,16),repeat=2)]]
    dyads=[0,*P0[0]]
    pairs=[u|(v<<16) for u,v in product(dyads,repeat=2) if u or v]
    DD={}
    def lifts(x):
        if x in DD:return DD[x]
        A,B=to_ab(x&65535);C,D=to_ab(x>>16)
        if A and C:r=[(outer(A,D),outer(C,B))]
        elif A:r=[(outer(A,j),0) for j in range(16)]+[(0,outer(j,B)) for j in range(1,16)]
        else:
            assert C;r=[(0,outer(C,j)) for j in range(16)]+[(outer(j,D),0) for j in range(1,16)]
        DD[x]=r
        return r
    ide=[prod4(t,t)==t for t in range(65536)]
    result=[]
    for light,id0 in [(7,9),(7,10)]:
        J=inv([linear(light,[S[k][i] for k in range(8)]) for i in range(8)])
        W=[prod(M,J) for M in S]
        P=[linear(id0,[W[k][i] for k in range(8)]) for i in range(8)]
        assert prod(P,P)==P
        groups=[]
        for z in [0,1]:
            B=[]
            for x in range(1,256):
                r=linear(x,trans(P,8))
                if r!=(x if z else 0):continue
                if len(basis([*B,x]))>len(B):B.append(x)
            assert len(B)==4;groups.extend(B)
        VV=[conjugate(M,groups) for M in W]
        O=[pi(M) for M in VV];DG=[diag(M) for M in VV]
        E=basis(O);d=len(E);assert d in (5,6)
        H0=span([v for v,t in E.values()]);C=sorted(set(pairs)&H0);c0=len(basis(C))
        buckets=defaultdict(list)
        for t in pairs:
            s0,_=red(t,E)
            if s0:buckets[s0].append(t)
        br={i:len(basis(v)) for i,v in buckets.items()};mx=max(br.values())
        cert=dict(light=light,idempotent=id0,offblock_rank=d,zero_syndrome_rank=c0,max_bucket_rank=mx,
                  zero_syndrome_cases=0,rank8_projected_spans=0,rank8_bases=0,diagonal_lifts=0,complete=False)
        assert d==6 and c0==2
        br2={q:len(basis([*C,*v]))-c0 for q,v in buckets.items()}
        assert max(br2.values())<5  # rank <=7 projections can never contain W
        H=set()
        L=sorted(br2,key=lambda q:-br2[q])
        for i,a in enumerate(L):
            v=br2[a]
            if 3*v<6:break
            for b in L[i+1:]:
                w=br2[b]
                if v+2*w<6:break
                c=a^b
                if v+w+br2.get(c,0)<6:continue
                H.add(tuple(sorted((a,b,c))))
        pools=[C+sum((buckets.get(q,[]) for q in t),[]) for t in H]
        for pool in pools:
            E0=basis(pool)
            if len(E0)!=8 or any(red(x,E0)[0] for x in O):continue
            cert['rank8_projected_spans']+=1
            assert len(pool)==8 and all(x&65535 and x>>16 for x in pool)
            for Bx in combinations(sorted(pool),8):
                B=basis(Bx)
                if len(B)!=8:continue
                coeff=[red(x,B)[1] for x in O]
                assert not linear(light,coeff)
                cert['rank8_bases']+=1
                for LA in product(*(lifts(x) for x in Bx)):
                    E0=[list(y) for y in DG]
                    for j,q in enumerate(coeff):
                        for i in range(8):
                            if (q>>i)&1:
                                a,b=LA[i];E0[j][0]^=a;E0[j][1]^=b
                    cert['diagonal_lifts']+=1
                    if verify_diag(E0,ide,False):
                        raise RuntimeError(('rank16 candidate',light,id0,Bx,LA,coeff))
        cert['complete']=True;result.append(cert)
        print(cert,flush=True)
    Path('audit_F_rank16_offblock_9_10_result.json').write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':main()

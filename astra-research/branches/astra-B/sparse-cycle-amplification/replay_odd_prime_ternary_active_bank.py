"""Finite ternary-active geometry and full ordered-product replay on M2(F3)."""
from itertools import product
from fractions import Fraction
from random import Random
import json
from replay_odd_prime_relative_label_bank import (
    HERE,q,DIG,ADD,NEG,MUL,pw,tr,sub,addv,inv_mat,num,ms,ma,mm,dot,T,NULL,
)

def run():
    ell=4;L=1;N=3**ell*2**L;k=1<<ell;BITS=2*ell+L
    X=sorted(sum(a<<(2*j)for j,a in enumerate(z))+(tail<<(2*ell))
             for z in product(range(3),repeat=ell)for tail in range(1<<L))
    active=set(X)
    assert len(active)==N==162
    # Code g(z) has one systematic bit per two-bit physical block.
    sup=[sum(3<<(2*j)for j in range(ell)if z>>j&1) |
         ((z.bit_count()&1)<<(2*ell))for z in range(k)]
    actual_eligible={}
    for z in range(1,k):
        actual=sum(1 for x,y in product(X,repeat=2)if not ((x^y)&sup[z]))
        assert actual==Fraction(N*N,3**z.bit_count()*2**(z.bit_count()&1))
        actual_eligible[z]=actual
    weighted=sum((2**z.bit_count())*actual_eligible[z]for z in range(1,k))
    expect=N*N*sum(Fraction((2**z.bit_count()),3**z.bit_count())*
                   Fraction(1,2**(z.bit_count()&1))for z in range(1,k))
    assert weighted==expect
    cls0={};R=[];cols=(1,3,9,13)
    for b in range(k):
        a=T(b,cols)
        if a in cls0:R.append(b)
        else:cls0[a]=b
    assert len(R)==1
    cols2=(1,3,9,27)
    parts=[(cols,cls0),(cols2,{T(b,cols2):b for b in R})]
    exps=(0,40)
    D=[e for e,A in enumerate(DIG)if all(x in (0,1)for x in A)]
    g=next(i for i in range(2,q)if all(pw(i,(q-1)//p)!=1 for p in (2,5)))
    H0=tuple(pw(g,i)for i in range(len(D)))
    H1=tuple(pw(g,i)for i in range(len(D),2*len(D)))
    assert not set(H0)&set(H1)
    V=[[pw(t,e)for e in D]for t in range(q)]
    Iv=[inv_mat([V[t]for t in H])for H in (H0,H1)]
    stages=[]
    for j,(Cs,cls) in enumerate(parts):
        for h,(targets,H,M) in enumerate([(set(cls)-set(H0),H0,Iv[0]),
                                          (set(cls)&set(H0),H1,Iv[1])]):
            if not targets:continue
            Rw={}
            for i in targets:
                Rw[i]=[tr(addv(MUL[V[i][u]][M[u][v]]for u in range(len(H))))*
                       pow(4,-1,3)%3 for v in range(len(H))]
            stages.append((j,h,cls,Cs,tuple(sorted(targets)),H,Rw))
    expA=[[0 if u==0 else tr(pw(u,e))*pow(16,-1,3)%3 for e in exps]for u in range(q)]
    expB=[[0 if u==0 else tr(pw(u,(-e)%(q-1)))for e in exps]for u in range(q)]
    rng=Random(620882)
    Dat=[{x:[tuple(rng.randrange(3)for _ in range(4))for _ in exps]for x in X}for _ in range(2)]
    A,B=Dat
    F0,F1=[{x:[ma(*(ms(coef[p],row[p])for p in range(len(exps))))for coef in tab]for x,row in DATA.items()}
           for tab,DATA in [(expA,A),(expB,B)]]
    bank={};uses=0;good=bad=priv=0;out={};allcosets=0
    for t in range(1<<BITS):
        X_t={x for x in X if (x^t) in active};W=[t&c for c in sup]
        for j in range(ell):
            u=(t>>(2*j))&3
            ith={v for v in range(3)if v^u in range(3)}
            assert len(ith)==(2 if u else 3) and {v^u for v in ith}==ith
        if len(set(W))!=k:
            cert=next(z for z in range(1,k)if not(t&sup[z]))
            for a in X_t:
                assert not(a^(a^t))&sup[cert]
                out[a,a^t]=dot(A[a],B[a^t]);bad+=1
            continue
        seen=set()
        for a in sorted(X_t):
            if a in seen:continue
            C={a^w for w in W}
            assert C<=X_t and C.isdisjoint(seen) and len(C)==k
            seen.update(C);allcosets+=1
            for j,h,cls,Cs,targets,H,Rw in stages:
                dat={}
                for v in set(H)|set(targets):
                    AAA=[F0[a^W[cls[i]]][sub(v,i)] for i in targets]
                    BBB=[F1[a^W[cls[i]]^t][sub(v,i)] for i in targets]
                    S=mm(ma(*AAA),ma(*BBB));priv+=1
                    correction=NULL
                    for ith,i in enumerate(targets):
                        for oth,i2 in enumerate(targets):
                            if ith==oth:continue
                            b,b2=cls[i],cls[i2]
                            x,y=a^W[b],a^W[b2]^t
                            z=b^b2;D0=sub(i2,i);u=sub(v,i)
                            assert x in active and y in active and not (x^y)&sup[z]
                            assert D0==addv(Cs[jj] if b2>>jj&1 else NEG[Cs[jj]]
                                           for jj in range(ell) if z>>jj&1)
                            key=(x,y,j,z,D0,u)
                            raw=F0[x][u],F1[y][sub(u,D0)]
                            assert raw==(AAA[ith],BBB[oth])
                            if key in bank:assert bank[key][0]==raw
                            else:bank[key]=raw,mm(*raw)
                            correction=ma(correction,bank[key][1]);uses+=1
                    dat[v]=ma(S,ms(2,correction))
                for i in targets:
                    b=cls[i];key=(a^W[b],a^W[b]^t)
                    assert key not in out
                    out[key]=ma(ms(2,dat[i]),*(ms(v,dat[t0])for v,t0 in zip(Rw[i],H)))
                    good+=1
        assert seen==X_t
    assert good and bad and len(out)==N*N and uses>len(bank)
    assert all(out[x,y]==dot(A[x],B[y])for x,y in out)
    assert bad<=sum(actual_eligible.values())
    assert len(bank)<=len(parts)*q*weighted
    return dict(outer_side=N,ambient_side=1<<BITS,q=q,ell=ell,random_parity_bits=L,good_cosets=allcosets,
                good_outputs=good,bad_outputs=bad,bad_union_bound=sum(actual_eligible.values()),
                signed_weighted_pair_enumerator=weighted,private_products=priv,
                relative_bank_keys=len(bank),relative_bank_uses=uses,
                verified_M2F3_outputs=len(out))
if __name__=='__main__':
    report=run();print(report,flush=True)
    (HERE/'ODD-PRIME-TERNARY-ACTIVE-SYSTEMATIC-BANK-REPLAY.json').write_text(json.dumps(report,indent=2)+'\n')

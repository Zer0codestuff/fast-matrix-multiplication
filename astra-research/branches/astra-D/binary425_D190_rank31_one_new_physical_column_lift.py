"""Exact one-fresh-product physical-column lift, old projected tape frozen."""
from binary425_D189_rank32_no_new_physical_column_lift import *
from binary425_D114_pair_span_exact_hyperplanes import cols_with_reps,rep,canon_basis
from binary425_D110_mixed_slot_screen import rem
import itertools

def ideal(c):
    return sum(1<<((2*i+j)*20+16+i)for i in range(4)for j in bits(c))
def full(A,C,B0,x,y,c,d,b,a,w):
    U=[]
    for j,((aa,oldb,oldw),cw)in enumerate(zip(A,C,strict=True)):
        sig=(x>>j&1)|((y>>j&1)<<1)
        v=next(v for v in range(4)if ((v&c).bit_count()%2)|(((v&d).bit_count()%2)<<1)==sig)
        newb=pack(oldb)|((v&1)<<4)|((v>>1)<<9)
        U.append((aa,newb,cw))
    if w:U.append((a,((b&1)<<4)|((b>>1)<<9),w))
    assert 31<=len(U)<=32 and calc(U)==target
    return U
def test31(T):
    assert len(T)==31 and cap28(T)
    _,K,dim=solve_lin([rank1(a,b,8)for a,b,w in T],0)
    _,L,dim2=solve_lin([rank1(a,w,16)for a,b,w in T],0)
    assert 4<=len(K)<=5 and 0<=len(L)<=5
    AS=[sum(1<<j for j,t in enumerate(T)if t[0]>>q&1)for q in range(8)]
    def f(k,x):
        return sum(((m&k&x).bit_count()%2)<<j for j,m in enumerate(AS))
    checks=0;closed=0
    for b in (1,2,3):
        c={1:2,2:1,3:3}[b];d=b&-b
        for x in submask(L)[1:]:
            Y=[f(k,x)for k in K]
            leak=[sum(((a>>(2*i)&1)*(b&1)^(a>>(2*i+1)&1)*(b>>1))<<i for i in range(4))for a in Y]
            _,N,_=solve_lin(leak,0)
            if len(N)<4:continue
            K0=[xorall(K[j]for j in bits(m))for m in N]
            val=[squeeze(f(k,x),0 if c&1 else 1)for k in K0]
            Q=[]
            for j in range(4):
                z,M,_=solve_lin(val,1<<j)
                if z is None:break
                Q.append([xorall(K0[q]for q in bits(m)) for m in submask(M) for m in [m^z]])
            if len(Q)<4:continue
            for K1 in itertools.product(*Q):
                closed+=1
                W=[w|sum(((k>>i)&1)<<(16+j) for j,k in enumerate(K1))for i,(a,b0,w)in enumerate(T)]
                D=[rank1(a,w,20)for (a,b0,w0),w in zip(T,W)]
                Span=canon_basis(D);Z=cols_with_reps(D)
                e=ideal(d);need=rem(Span,e)
                if not need:
                    y=rep(Z,e);assert y is not None
                    U=full(T,W,None,x,y,c,d,b,0,0)
                    return {'status':'EXACT','terms':U,'AB_rank':dim,'AW_rank':dim2,'delta_W':K1,'checks':checks,'closures':closed}
                M=[[rem(Span,1<<(i*20+j))for j in range(20)]for i in range(8)]
                R=[0]*20;a=0
                for i in range(1,256):
                    idx=(i&-i).bit_length()-1;a^=1<<idx
                    R=[r^m for r,m in zip(R,M[idx])]
                    w,N,_=solve_lin(R,need);checks+=1
                    if w is None:continue
                    y=rep(Z,e^rank1(a,w,20));assert y is not None
                    U=full(T,W,None,x,y,c,d,b,a,w)
                    return {'status':'EXACT','terms':U,'AB_rank':dim,'AW_rank':dim2,'delta_W':K1,'checks':checks,'closures':closed}
    return {'status':'excluded','AB_rank':dim,'AW_rank':dim2,'checks':checks,'closures':closed}
if __name__=='__main__':
    import sys
    label=sys.argv[1]
    sources=[Path(sys.argv[2]) if len(sys.argv)>2 else Path(f'binary425-D187-projected-capacity-census-{label}.log')]
    seen=set();count=Counter();N=0
    with Path(f'binary425-D190-rank31-physical-one-new-{label}.jsonl').open('w')as f:
        for p in sources:
            for _,s,v,T in chart_read(p):
                if len(T)!=31:continue
                C=tuple(sorted(T))
                if C in seen:continue
                seen.add(C);N+=1
                z=test31(T);z.update({'source_file':p.name,'source':s,'direction':v})
                print(json.dumps(z),file=f,flush=True)
                count[(z['status'],z['AB_rank'],z['AW_rank'])]+=1
                if z['status']=='EXACT':
                    Path('binary425-D190-RANK32-PHYSICAL-ONE-NEW-EXACT.json').write_text(json.dumps(z,indent=2)+'\n')
                    print('EXACT RANK',len(z['terms']),s,v,flush=True);raise SystemExit(0)
    print('done',N,dict(count),flush=True)

"""Complete no-new-product lift for rank32 projected M424 charts via shared kernel maps."""
from binary425_D182_complete_rank28_double_orphan_lift import *
from pathlib import Path
from collections import Counter

def submask(G):
    out=[0]
    for g in G:out += [g^q for q in out]
    return out
def squeeze(a,color):
    return sum(((a>>(2*i+color))&1)<<i for i in range(4))
def pack(b):
    return (b&15)|((b>>4)<<5)

def test32(T):
    assert len(T)==32 and cap28(T) # function verifies projected tensor regardless term count
    _,K,dim=solve_lin([rank1(a,b,8)for a,b,w in T],0)
    _,L,dim2=solve_lin([rank1(a,w,16)for a,b,w in T],0)
    assert 4<=len(K)<=6 and 0<=len(L)<=6
    AS=[sum(1<<j for j,t in enumerate(T)if t[0]>>q&1)for q in range(8)]
    def f(k,x):
        return sum(((m&k&x).bit_count()%2)<<j for j,m in enumerate(AS))
    M=[(x,[f(k,x)for k in K])for x in submask(L)[1:]]
    checks=0
    if len(K)==4:
        # All of K must participate; exact dictionary by the common invertible map.
        def filt(c):
            A0={}
            for x,Y in M:
                if any(squeeze(q,1-c)for q in Y):continue
                q=tuple(squeeze(q,c)for q in Y)
                if len(set(submask(q)))==16:A0[q]=x
            return A0
        A0=filt(0);A1=filt(1);checks=len(M)*2
        for C in A0.keys()&A1.keys():
            x,y=A0[C],A1[C]
            k=tuple(xorall(K[j]for j in bits(solve_lin(C,1<<i)[0]))for i in range(4))
            U=material32(T,x,y,k)
            return {'status':'EXACT','terms':U,'AB_rank':dim,'AW_rank':dim2,'delta_W':k,'x':x,'y':y,'checks':checks,'maps':[len(A0),len(A1)]}
        return {'status':'excluded','AB_rank':dim,'AW_rank':dim2,'checks':checks,'maps':[len(A0),len(A1)]}
    else:
        for x,V in M:
            for y,W in M:
                checks+=1
                B=[squeeze(v,1)|(squeeze(w,0)<<4)|((squeeze(v,0)^squeeze(w,1))<<8) for v,w in zip(V,W)]
                _,N,_=solve_lin(B,0)
                if len(N)<4:continue
                K0=[xorall(K[j]for j in bits(q))for q in N]
                C=[squeeze(f(k,x),0)for k in K0]
                if len(set(submask(C)))<16:continue
                k=tuple(xorall(K0[j]for j in bits(solve_lin(C,1<<i)[0]))for i in range(4))
                U=material32(T,x,y,k)
                return {'status':'EXACT','terms':U,'AB_rank':dim,'AW_rank':dim2,'delta_W':k,'x':x,'y':y,'checks':checks}
    return {'status':'excluded','AB_rank':dim,'AW_rank':dim2,'checks':checks}

def material32(T,x,y,K):
    U=[]
    for j,(a,b,c) in enumerate(T):
        b=pack(b)|(((x>>j)&1)<<4)|(((y>>j)&1)<<9)
        c|=sum(((k>>j)&1)<<(16+i)for i,k in enumerate(K))
        U.append((a,b,c))
    assert len(U)==32 and all(all(t)for t in U) and calc(U)==target
    return U

def chart_read(P):
    L=P.read_text().splitlines();i=0
    while i<len(L):
        p=L[i].split();i+=1
        if p[0]!='CHART':continue
        s,v,r=map(int,p[1:]);T=[tuple(map(int,t.split()))for t in L[i:i+r]];i+=r
        yield p[0],s,v,T
if __name__=='__main__':
    import sys
    label=sys.argv[1]
    sources=[Path(f'binary425-D187-projected-capacity-census-{label}.log')]
    seen=set();count=Counter();N=0
    with Path(f'binary425-D189-rank32-physical-no-new-{label}.jsonl').open('w')as f:
        for p in sources:
            for _,s,v,T in chart_read(p):
                if len(T)!=32:continue
                C=tuple(sorted(T))
                if C in seen:continue
                seen.add(C);N+=1
                z=test32(T);z.update({'source_file':p.name,'source':s,'direction':v})
                print(json.dumps(z),file=f,flush=True)
                count[(z['status'],z['AB_rank'],z['AW_rank'])]+=1
                if z['status']=='EXACT':
                    Path('binary425-D189-RANK32-PHYSICAL-NO-NEW-EXACT.json').write_text(json.dumps(z,indent=2)+'\n')
                    print('EXACT RANK',len(z['terms']),s,v,flush=True);raise SystemExit(0)
    print('done',N,dict(count),flush=True)

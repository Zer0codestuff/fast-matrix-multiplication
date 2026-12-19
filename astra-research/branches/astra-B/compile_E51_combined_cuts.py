"""E51 full A row chart, then ordinary inner-axis columns and full B chart."""
from pathlib import Path
from functools import cache
from collections import Counter,defaultdict
from fractions import Fraction as F
from random import Random
from itertools import product
import json,sys,gzip,hashlib,time
from math import gcd,lcm,comb
from compile_E35_odd_steiner import build_map,raw_module,rebase,explicit_completion,drops,trace,N,Tape,E,live
from compile_E51_arithmetic import multishear,full_portfolio
from E37_odd_deleted_row_fill import tkey,integrate_cubic
from E41_two_leg_arithmetic import apply_second
from e20_lane_adjoint import synth
from optimize_E35_odd_adjoint import gauge
from complete_fmm_crop import rows
HERE=Path(__file__).resolve().parent

def transfer(A0,A1,aux):
    @cache
    def ev(i):
        if i<0:return -ev(-i)
        if not i:return A0.zero
        if i<=A0.n:return A0.atom(i-1)
        if i<=A1.n:return aux[i-A0.n-1]
        k,x,y=A1.code[i];return ev(x)+ev(y) if k=='A' else ev(x)*y
    return ev

def special_a(K,J,d,A,U,I,V):
    L=d-1;t=d-2;n=2*d+1
    raw=lambda tag:N(A,U[I[tkey(tag)]])
    X=lambda b,i,j:N(A,V[b,i,j])
    cube=lambda V:raw(('cube',V,0))
    z=lambda h,i:raw(('edge',(h,i),0))
    IN=lambda i,h:raw(('edge',(i,h),4))
    G=IN(2,0)
    QD={h:-X(2,0,h)-X(3,0,h)-A.atom(d*n+d+h) for h in J}
    Dd={h:QD[h] if h in J else IN(1,h)-IN(h,1)+z(h,1) for h in K};P0={};Pd={};Q0={};Xd={}
    for h in K:
        Xd[h]=cube((1,h,d));P0[h,0]=-G-cube((2,h,0));Pd[h]=raw(('column',(h,0),2))-P0[h,0]
        for i in range(1,d):
            if i not in K:P0[h,i]=-G-Dd[h] if (h,i)==(3,2) else IN(i,h)-Dd[h]-G
    for h in K:
        for i in K:P0[h,i]=A.zero if i==h else -G-cube((1,h,i))-P0[i,1]
        for i in range(d):Q0[h,i]=A.zero if i==h else P0[h,i]+Dd[h]-Dd.get(i,A.zero)+z(h,i)
    Z0=sum(Dd.values(),A.zero)/(2*t);W=[]
    for h in K:
        x=Pd[h]-G+Z0-Xd[h];pL=Pd[h]+P0[h,L]
        u=[P0[h,i]-P0[h,L] for i in range(L)]+[pL-x];v=[Dd[h]+P0[h,i]-Q0[h,i] for i in range(L)]
        v.append(Dd[h]+P0[h,L]-Q0[h,L]+sum(v,A.zero));W.extend((*u,*v,x))
    assert len(W)==len(K)*(2*d+1)
    return W

def special_b(K,J,d,A,U,I):
    L=d-1;t=d-2;raw=lambda tag:N(A,U[I[tkey(tag)]])
    cube=lambda V,b=0:raw(('cube',V,b))
    pi=lambda i,h:raw(('edge',(i,h),3))
    G=pi(2,0);D={};Pbar={};Qbar={};Pdiag={};qD={};K=set(K)
    pivot=[('edge',(2,0),3)];twins={('edge',(2,0),10)}
    for h in J:
        tag=(2,h,d);pivot.append(tkey(('cube',tag,0)));qD[h]=cube(tag)
        if h==3:D[h]=cube((1,3,2))
        else:
            gap=('tri',(0,h,1),0);D[h]=-raw(gap)-cube((2,h,1),1);pivot.append(gap)
        for j in range(d):
            if j==h:continue
            v=(2,h,j) if j in (0,1) else (1,h,j);Qbar[h,j]=-G-cube(v,1) if j not in J else None;pivot.append(tkey(('cube',v,1)))
            if j==0:w=(L,h,j)
            elif (h,j)==(3,2):w=(1,3,2)
            elif j in K:w=(2,h,j)
            else:w=None
            if w is None:
                Pbar[h,j]=pi(j,h)-D[h]-G;pivot.append(('edge',(j,h),3));twins.add(('edge',(j,h),10))
            else:
                pivot.append(tkey(('cube',w,0)))
                if j not in J:Pbar[h,j]=-G-cube(w)
        col=('column',(h,0),1);pivot.append(col);Pdiag[h]=raw(col)-Pbar[h,0]
    for h in J:
        for j in J:
            if j==h:Pbar[h,j]=Qbar[h,j]=A.zero;continue
            Pbar[h,j]=-G-cube((2,h,j))-Pbar[j,2]
            Qbar[h,j]=-G-cube((1,h,j),1)-Qbar[j,1]
    Z=sum(D.values(),A.zero)/(2*t);out=[]
    for h in J:
        x=Pdiag[h]-G+Z-qD[h];pL=Pdiag[h]+Pbar[h,L];u=[Pbar[h,j]-Pbar[h,L] for j in range(L)]+[pL-x]
        v=[D[h]+Pbar[h,j]-Qbar[h,j] for j in range(L)];v.append(D[h]+Pbar[h,L]-Qbar[h,L]+sum(v,A.zero));out.extend((*u,*v,x))
    assert len(set(pivot))==len(pivot)==len(out)==len(J)*(2*d+1)
    return out,set(pivot),twins

def crop_a(T,a,n,cut):
    pos={q:i for i,q in enumerate(j for j in range(n) if j not in cut)};m=len(pos);assert T.n==a*n
    U=Tape(a*m);X=[U.zero]
    for h in range(T.n):
        i,j=divmod(h,n);X.append(U.atom(i*m+pos[j]) if j in pos else U.zero)
    read=lambda v:X[v] if v>=0 else -X[-v]
    for op,i,j in T.code[T.n+1:]:X.append(read(i)+read(j) if op=='A' else read(i)*j)
    return U,read

def run(n,K,J,archiving):
    start=time.monotonic();d=n//2;t=d-2;assert n==2*d+1 and 3 in J and set(J)<=set(K)<=set(range(3,d-1));P,Q=rebase(n);Fill,S=explicit_completion(n,(0,));M=raw_module(n,False)
    _,proj0,tagset,bad=multishear(n,K);proj=(proj0,(1,d,tuple(d+j for j in J)));old=drops(d,(0,),True)
    tags=[(k,w,h) for f,T in trace(M,d) for (k,w,h) in T if (k,w,h) not in old];I={tkey(t):i for i,t in enumerate(tags)};a,b,c=2*d-len(K),n-len(J),n
    build=lambda p,projection,g=False:build_map(n,p,S,Fill,P,Q,True,True,old,tuned=True,external=True,project=projection,row_ghost=g,metadata_K=tuple(range(d)))
    T0,U0,M0=build(0,proj0);T1,U1,M1=build(0,proj0,True);aux=special_a(K,J,d,T0,U0,I,M0);TA=transfer(T0,T1,aux)
    W0=tuple(TA(v).x for v in U1);M00={k:TA(v).x for k,v in M1.items()};T0a,fa=crop_a(T0,a,n,{d+j for j in J})
    pivot,co=full_portfolio(d,K,True,True,True)
    freed={('edge',(h,1),4)for h in J}|{('edge',(h,1),11)for h in J}
    A0=(set(pivot)|co)-freed;RA=rows(T0a);checkedA=0
    for t0 in A0:
        assert not RA(fa(W0[I[tkey(t0)]]).x),('A cancellation',t0);checkedA+=1
    PA={t0:fa(v) for t0,v in M00.items()};Aout=tuple(fa(v).x for v in W0)
    for i,j in product(range(d),J):
        if i==j:continue
        for u,w in ((0,1),(2,3)):assert not RA((PA[u,i,j]+PA[w,i,j]).x),('A paired cols',i,j,u)
        checkedA+=2
    for h in K:
        for i in range(d):
            if h!=i:assert not RA((PA[2,h,i]+PA[3,h,i]).x),('A high',h,i)
    B0,V0,MB0=build(1,proj);B1,V1,MB1=build(1,proj,True);bout,Bkill,Btwins=special_b(K,J,d,B0,V0,I);TB=transfer(B0,B1,bout);RB=rows(B0);checkedB=0
    for t0 in Bkill|Btwins:
        assert not RB(TB(V1[I[tkey(t0)]]).x),('B cancellation',t0);checkedB+=1
    print('exact A/B pivots and pairs',checkedA,checkedB,'nominal new B',len((Bkill|Btwins)-A0-set(bad)),flush=True)
    P0,CP,PC=build(2,proj);R0=rows(P0);Bout=tuple(TB(v).x for v in V1);Bval={k:v for k,v in MB1.items()};Bmeta={q:TB(v) for q,v in MB1.items()}
    RR=(RA,RB,R0);T=[T0a,B0,P0];g0=A0|set(bad)|Bkill|Btwins;keep=[];zeros=Counter()
    inc=[i for i,h in enumerate(tags) if h not in g0]
    p=65521;rg=Random(519700+n)
    def fingerprint(T):
        X=[0,*[rg.randrange(p) for _ in range(T.n)]];get=lambda i:X[i] if i>=0 else -X[-i]
        for k,a,b in T.code[T.n+1:]:X.append((get(a)+get(b) if k=='A' else get(a)*b.numerator*pow(b.denominator,-1,p))%p)
        return X
    Fr=tuple(map(fingerprint,T));O0=Aout,Bout,CP
    for i in inc:
        mask=tuple(j for j in range(3) if not Fr[j][abs(O0[j][i])] and not RR[j](O0[j][i]))
        if not mask:keep.append(i)
        else:zeros[(tags[i][0],mask)]+=1
    R1=[tuple(O[i] for i in keep) for O in O0];L=tuple(tags[i] for i in keep);W=[F(-t if k in ('cube','tri') and d in v else 1)for k,v,s in L]
    R2,W,a_del,checks,L,ops=integrate_cubic(T,R1,W,L,tuple(K),PA,set(J),True,set(J))
    R3,W,L,Binfo=apply_second(T,R2,W,L,tuple(J),Bmeta,E,True)
    Y,Z=zip(*(gauge(V,R,sc)for V,R,sc in zip(T,R3,(True,True,False),strict=True)));Wt=tuple(a*b*c*d for a,b,c,d in zip(W,*Z,strict=True));O,Oout=synth(T[2],Y[2],Wt,'target')
    ell=sum(sum(live(V,R)[1].values())for V,R in [(T[0],Y[0]),(T[1],Y[1]),(O,Oout)])
    for _ in range(3):
        X=[[F(rg.randint(-4,4),rg.randint(1,3)) for _ in range(V.n)]for V in T[:2]]
        A,B=(V.evaluate(xx,R) for V,xx,R in zip(T[:2],X,Y[:2],strict=True));Sout=O.evaluate([v*w for v,w in zip(A,B,strict=True)],Oout)
        assert Sout==[sum(X[0][i*b+j]*X[1][j*c+k]for j in range(b))for k in range(c)for i in range(a)]
    report=dict(shape=[a,b,c],cutsets=[K,J],rank=len(W),linear=ell,A_pair=a_del,B_pair=Binfo,exact_dense=3*a*c,side_zeros=dict((str(k),v)for k,v in zeros.items()),before_cubics=len(keep),noduplicate_theoretic=len(tags)-len(g0),A_checks=checkedA,B_checks=checkedB,elapsed=time.monotonic()-start)
    if archiving:
        from merge_weighted_pairs_exact import normalize,write
        name=f'{a}x{b}x{c}_m{len(W)}_Q_B-E51-combined-cuts.txt.gz';h=hashlib.sha256()
        with gzip.GzipFile(filename=str(HERE/name),mode='wb',mtime=0,compresslevel=5) as w:
            def put(q):h.update(q);w.write(q)
            put(f'FMMQ1 {a} {b} {c} {len(W)}\n'.encode())
            for w0,V in zip(W,zip(*R3,strict=True),strict=True):
                f=[]
                for r,z in zip(RR,V,strict=True):
                    q,A=normalize(r(z));assert q;w0*=q;f.append(A)
                data=[w0.numerator,w0.denominator];
                for A in f:data.extend([len(A),*(c for t in A for c in t)])
                put((' '.join(map(str,data))+'\n').encode())
        (HERE/(name.removesuffix('.txt.gz')+'-tags.json')).write_text(json.dumps(L)+'\n');report.update(archive=name,sha256_uncompressed=h.hexdigest())
    (HERE/f'B-E51-COMBINED-CUTS-n{n}-k{len(K)}l{len(J)}.json').write_text(json.dumps(report,indent=2)+'\n');print(report,flush=True)

if __name__=='__main__':run(int(sys.argv[1]),tuple(map(int,sys.argv[2].split(','))),tuple(map(int,sys.argv[3].split(','))),'--archive' in sys.argv)

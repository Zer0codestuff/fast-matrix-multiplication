"""Compile rank 2R_MM(m)+5m(m−1) in place of pure double-selected triples."""
from fractions import Fraction as F
from functools import cache
from random import Random
from itertools import product
from pathlib import Path
from math import comb
import sys
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path.insert(0,str(ROOT))
import construct
from e12_circuit import N
from complete_fmm_crop import rows


def bulk_rows(A,B,C,U,V,X,Y,keys,Z0=0):
    n=len(keys);weights={};out=[]
    def outsum(G,i,j):return sum((G[j,z] for z in keys if z not in (i,j)),Z0)
    def insum(G,i,j):return sum((G[z,i] for z in keys if z not in (i,j)),Z0)
    for i,j in product(keys,repeat=2):
        if i==j:continue
        k0=(n-2)*(B[0][i,j]+X[j]-U[j])+sum((Y[z]-V[z] for z in keys if z not in (i,j)),0)
        q0=C[0][i,j];q1=C[1][i,j]
        out.extend(((A[i,j],k0+outsum(B[1],i,j),q0), (A[i,j],k0-outsum(B[0],i,j),q1),
                    (A[i,j],Y[i]-V[i],insum(C[0],i,j)+insum(C[1],i,j)),
                    (outsum(A,i,j),B[1][i,j]+X[i]-U[i],q0+q1),
                    (insum(A,i,j),B[0][i,j]+B[1][i,j],q0)))
    assert len(out)==5*n*(n-1)
    return out

def check_abstract():
    from B_selected_cube_pivot_bulk import abstract
    H,_=abstract();J=Random(2026419);checks=0
    for n in (3,4,5,6,9,14,17):
        I=list(range(n));int0=lambda:J.randint(-9,9)
        for trial in range(3):
            A={(i,j):int0() for i in I for j in I if i!=j};B,C=tuple(({e:int0() for e in A},{e:int0() for e in A}) for _ in range(2));U,V,X,Y=({i:int0() for i in I} for _ in range(4));P=(U,V,X,Y);lhs=0
            for i in I:
                for j in I:
                    for k in I:
                        if i>=j or i>=k or j==k:continue
                        T=(i,j,k);E=tuple(zip(T,T[1:]+T[:1]));lhs+=sum(w*A[E[a0]]*(B[b][E[j0]] if f=='edge' else P[b][T[j0]])*C[c][E[c0]] for (a0,a,f,j0,b,c0,c),w in H.items())
            rhs=sum(A[i,j]*(B[0][j,k]*C[0][k,i]-B[1][j,k]*C[1][k,i]) for i in I for j in I for k in I if i!=j and j!=k and k!=i)
            rhs+=sum(a*b*c for a,b,c in bulk_rows(A,B,C,U,V,X,Y,I));assert lhs==rhs,(n,trial,lhs,rhs);checks+=1
    return checks

def inner_source(n):
    if n<8:
        return n**3, 'naive', ((F(1),(((a*n+b,1),),((b*n+c,1),),((c*n+a,1),))) for a,b,c in product(range(n),repeat=3))
    odd=bool(n%2);p=ROOT/'.local/ref'/('lita_odd.py' if odd else 'lita.py');U=construct.read_lita(p,odd=odd)
    large_odd=odd and n>=32
    if large_odd:U._check_dimension=lambda n:None # Proven in E34 uniform odd witness, not upstream release scope.
    expected=U.lita_odd_rank(n) if odd else U.lita_rank(n)
    def gen():
        scale=n//2-2 if odd else 1
        for term in construct.square_terms(U,n):
            w=F(1,scale**3);forms=[]
            for f,den in term:w/=den;forms.append(tuple(sorted(f.items())))
            yield w,tuple(forms)
    return expected, ('pinned-LITA-odd-E34-uniform' if large_odd else 'pinned-LITA-odd') if odd else 'pinned-LITA-even',gen()

def exact_inner_rect12():
    E=HERE.parent/'astra-E';sys.path.insert(0,str(E))
    from compose_E20_exact_rectangular import Smirnov40,pack,kron
    from verify_E33_rank48_seed_and_color_fusion import Q,parse
    from collections import defaultdict
    def verify(S,T):
        a,b,c=S;X=defaultdict(F)
        for w,U in T:
            for (i,p),(j,q),(k,r) in product(*U):X[i,j,k]+=w*p*q*r
        assert {k:w for k,w in X.items() if w}=={(i*b+j,j*c+k,k*a+i):1 for i,j,k in product(range(a),range(b),range(c))}
    X=[]
    for r in Q['multiplications']:
        _,e=r.split('=');p,q=e.split(')*(')
        A={ (int(x[1])-1)*4+int(x[2])-1:v for x,v in parse(p.strip()[1:],'a').items()}
        B={ (int(x[1])-1)*4+int(x[2])-1:v for x,v in parse(q.strip()[:-1],'b').items()}
        X.append([A,B,{}])
    for r in Q['elements']:
        h,t=r.split('=');h=h.strip();a,b=(int(k)-1 for k in h[1:]);
        for j,c in parse(t,'m').items():X[int(j[1:])-1][2][b*4+a]=c
    D=pack((4,4,4),[(F(1),U) for U in X]);S,_=Smirnov40()
    verify(*D);verify(*S)
    H,T=kron(S,D);assert H==(12,12,24) and len(T)==1920
    return H,T


def color_crop(T,O,PA,PB,PC,shape,d,K):
    """Set selected lower B columns and the corresponding C rows to zero."""
    from e12_circuit import Tape
    a,b,c=shape;gone={d+j for j in K};J=[j for j in range(c) if j not in gone];pos={j:i for i,j in enumerate(J)};c1=len(J)
    Q=[T[0]];U=[O[0]];P=[PA]
    for mode,P0 in ((1,PB),(2,PC)):
        V=T[mode];X=Tape(b*c1 if mode==1 else c1*a);z=[X.zero]
        for h in range(V.n):
            i,j=divmod(h,c if mode==1 else a)
            if mode==1:z.append(X.atom(i*c1+pos[j]) if j in pos else X.zero)
            else:z.append(X.atom(pos[i]*a+j) if i in pos else X.zero)
        at=lambda h:z[h] if h>=0 else -z[-h]
        for op,i,j in V.code[V.n+1:]:z.append(at(i)+at(j) if op=='A' else at(i)*j)
        Q.append(X);U.append(tuple(at(h).x for h in O[mode]));P.append({k:at(v.x if isinstance(v,N) else v).x for k,v in P0.items()})
    return Q,U,*P,c1


def install(T,O,W,tags,K,PA,PB,PC,archiving=False,rectangular=False,trim=False,fused_color=False):
    m=len(K);assert m>=3;assert not fused_color or (trim and not rectangular);factor_checks=0
    if rectangular:
        assert m==12;S0,inner=exact_inner_rect12();Rm=len(inner);source='Smirnov-40 tensor rational DPS-48'
    else:Rm,source,inner=inner_source(m)
    assert check_abstract()==21
    AA,BB,CC=(rows(G) for G in T)
    nn=lambda G,x:x if isinstance(x,N) else N(G,x)
    for i,j in product(K,repeat=2):
        if i==j:continue
        for G,P,R in ((T[0],PA,AA),(T[2],PC,CC)):
            for a,b in ((0,1),(2,3)):
                assert not R((nn(G,P[a,i,j])+nn(G,P[b,i,j])).x),('selected arc balance',i,j,a)
                factor_checks+=1
        for c in (0,3):
            assert not BB(sum((nn(T[1],PB[c,u,v])for u,v in ((1,i),(i,j),(j,1))),T[1].zero).x),('B potential cube',i,j,c);factor_checks+=1
    a=lambda c,i,j:nn(T[0],PA[c,i,j]);b=lambda c,i,j:nn(T[1],PB[c,i,j]);c=lambda h,i,j:nn(T[2],PC[h,i,j]);E=[(i,j)for i,j in product(K,repeat=2) if i!=j]
    A={e:a(0,*e)+a(2,*e) for e in E};B=({e:b(0,*e)+b(2,*e) for e in E},{e:b(1,*e)+b(3,*e) for e in E});C=({e:c(0,*e) for e in E},{e:c(2,*e) for e in E})
    U={j:b(0,1,j) for j in K};V={j:b(0,j,1) for j in K};X={j:b(3,1,j) for j in K};Y={j:b(3,j,1) for j in K}
    # Each multi-term rebate factor is built in just one leg. No shared cross-rail scalar zero is needed.
    extra=[]
    def rails(D,T0,outgoing):
        return {i:sum((D[i,j] if outgoing else D[j,i] for j in K if j!=i),T0.zero) for i in K}
    ao,ai=rails(A,T[0],True),rails(A,T[0],False)
    bo=tuple(rails(V0,T[1],True) for V0 in B);ci=tuple(rails(V0,T[2],False) for V0 in C)
    pv={i:Y[i]-V[i] for i in K};pt=sum(pv.values(),T[1].zero)
    if trim:assert all(not BB(v.x) for v in pv.values())
    if fused_color:
        assert all(not BB((B[0][e]+B[1][e]).x) for e in E)
        C=((dict((e,C[0][e]+C[1][e]) for e in E)),C[1])
    nreb=(2 if fused_color else 4 if trim else 5)*m*(m-1)
    for i,j in product(K,repeat=2):
        if i==j:continue
        z=(m-2)*(B[0][i,j]+X[j]-U[j])+pt-pv[i]-pv[j]
        a0=A[i,j];c0=C[0][i,j];c1=C[1][i,j]
        R=((a0,z+bo[1][j]-B[1][j,i],c0),(a0,z-bo[0][j]+B[0][j,i],c1),(a0,pv[i],ci[0][i]+ci[1][i]-C[0][j,i]-C[1][j,i]),
           (ao[j]-A[j,i],B[1][i,j]+X[i]-U[i],c0+c1),(ai[i]-A[j,i],B[0][i,j]+B[1][i,j],c0))
        if fused_color:R=((a0,z-bo[0][j]+B[0][j,i],c0),(ao[j]-A[j,i],-B[0][i,j]+X[i]-U[i],c0))
        extra.extend((F(1),tuple(p.x for p in V0),('bulk-rebate',(i,j),q)) for q,V0 in enumerate(R) if fused_color or not trim or q!=2)
    K0=(AA,BB,CC);pre=[{} for _ in range(3)];P=1_000_000_007;ZZ=Random(519700+m)
    def fingerprint(T):
        x=[0,*[ZZ.randrange(P) for _ in range(T.n)]]
        def v(h):return x[h] if h>=0 else -x[-h]
        for k,a,b in T.code[T.n+1:]:x.append((v(a)+v(b) if k=='A' else v(a)*b.numerator*pow(b.denominator,-1,P))%P)
        return x
    def balanced_sum(U,zero):
        if not U:return zero
        while len(U)>1:U=[U[i]+U[i+1] if i+1<len(U) else U[i]for i in range(0,len(U),2)]
        return U[0]
    @cache
    def exact_arc(p,h):return K0[p](h)
    def exact_combination(p,R):
        Q={}
        for c,h in R:
            for i,v in exact_arc(p,h).items():Q[i]=Q.get(i,0)+c*v
        return {i:v for i,v in Q.items() if v}
    print('cube bulk balance checks',factor_checks,'extra rebates',len(extra),flush=True)
    allocated=0
    for i,(w,F0) in enumerate(inner):
        allocated+=1
        for leg in (range(1) if rectangular or fused_color else range(2)):
            M=A,B[leg],C[leg];O0=[]
            for p,(T0,D,L) in enumerate(zip(T,M,F0,strict=True)):
                R=[]
                for h,v in L:
                    x,y=divmod(h,2*m if rectangular and p==1 else m)
                    if x%m==y%m:continue
                    e=K[x%m],K[y%m]
                    if rectangular and p:
                        if p==1:R.append((v,B[y//m][e]))
                        else:R.append(((1 if x<m else -1)*v,C[x//m][e]))
                    else:R.append((v,D[e]))
                n0=balanced_sum([v*H for v,H in R],T0.zero).x;O0.append(n0)
                if archiving and n0 not in pre[p]:pre[p][n0]=exact_combination(p,[(v,H.x) for v,H in R])
            extra.append((w*(1 if leg==0 else -1),tuple(O0),('bulk-MM',(leg,),i)))
    assert allocated==Rm and len(extra)==(Rm if rectangular or fused_color else 2*Rm)+nreb
    drop={i for i,(k,F0,b0) in enumerate(tags) if k=='tri' and all(j in K for j in F0)}
    assert len(drop)==12*comb(m,3),(len(drop),m)
    F0=[(w,U,tag) for i,(w,U,tag) in enumerate(zip(W,zip(*O,strict=True),tags,strict=True)) if i not in drop]
    Fr=[fingerprint(T0) for T0 in T]
    def survived_form(p,h):
        if h in pre[p]:return bool(pre[p][h])
        if Fr[p][abs(h)]:return True # One nonzero modular evaluation proves nonzero over Q.
        Q=K0[p](h)
        if archiving:pre[p][h]=Q
        return bool(Q)
    survived=[(w,U,tag) for w,U,tag in extra if all(survived_form(p,h) for p,h in enumerate(U))]
    outer_before=len(F0)
    if fused_color:F0=[(w,U,tag) for w,U,tag in F0 if all(survived_form(p,h) for p,h in enumerate(U))]
    pruned_side=outer_before-len(F0);F0.extend(survived)
    W,O,tags=zip(*F0,strict=True)
    return tuple(zip(*O,strict=True)),W,tags,pre,dict(m=m,abstract_checks=21,factor_checks=factor_checks,drop=len(drop),raw_inner_rank=Rm,rectangular_core=rectangular,inner_source=source,rebate_rank=nreb,trimmed=trim,fused_color=fused_color,side_terms_pruned=pruned_side,raw_replacement=len(extra),live_replacement=len(survived),gain=len(drop)-len(survived))

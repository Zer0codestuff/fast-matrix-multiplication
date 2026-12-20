"""Structured, exact arithmetic for opposite half zero-core (odd one defect)."""
from fractions import Fraction as F
from itertools import product, permutations, combinations
from pathlib import Path
import sys,time,json,gzip
from sympy import Matrix
from e12_circuit import N,Tape
from E35_even_gauge_control_materialize import basis
from compile_E35_odd_steiner import build_map,rebase,explicit_completion,raw_module,trace
from compile_E35_mixed_half_arithmetic import check,sparse
from compile_E35_mixed_half_compounded_arithmetic import compress
from certify_E35_Cstar_opposite_half_zero_core import valid_formulas
from E35_logical_potential_exact import directions
from complete_fmm_crop import rows
from install_E51_column_aggregate import load,read,normalize,norm
from optimize_masked_E35_tape_adjoint import pack,run as adjoint
from audit_E35_compiled_tape import run as source_audit
from audit_E35_masked_adjoint_tape_archive import run as reverse_audit
from evaluate_mod_fmm import live

def geometry(d,m):
    n=2*d+1;P,Q=rebase(n);Fill,S=explicit_completion(n,(0,));S=tuple(S);V=tuple(range(1,m+1));assert m<=d-2
    def a0(Q,k,x):return Matrix([[dict(Q[x]).get(i,0)for i in range(S[k])]])
    A=Matrix.vstack(*(a0(P,0,i)+a0(P,0,d+1+i)for i in V))
    B=Matrix.vstack(*(a0(Q,0,i)-a0(Q,0,d+1+i)for i in V))
    C=Matrix.vstack(*[a0(P,2,c+i)for i in V for c in (0,d+1)])
    D=Matrix.vstack(*(a0(Q,1,(d+1)*c+i)for i in V for c in (0,1)))
    assert not any(A*B.T)
    I=set(range(m));J=set(range(m,2*m));K=set(range(2*m))
    G=[basis(A,B,I,J),basis(Matrix.zeros(0,S[1]),D,set(),K),basis(C,Matrix.zeros(0,S[2]),K,set())]
    H=[T.inv().T for T in G]
    M=[{a*S[1]+b for a in I for b in K},set(),{a*S[0]+b for a in K for b in J}]
    return S,V,M,P,Q,Fill,list(map(sparse,G)),list(map(sparse,H))

def pull(src,nodes,T,physical):
    X=[T.zero,*physical];assert len(X)==src.n+1
    def node(i):return X[i] if i>=0 else -X[-i]
    for k,i,j in src.code[src.n+1:]:X.append(node(i)+node(j)if k=='A'else node(i)*j)
    return [node(i) for i in nodes]

def prepare(d,m,order,fuse,bmode=0):
    n=2*d+1
    if bmode:
        from replay_E35_Cstar_opposite_half_zero_core_physical import raw
        S,M,G,H=raw(d,m,1,bmode=bmode,geometry_only=True);V=tuple(range(1,m+1));P,Q=rebase(n);Fill,S0=explicit_completion(n,(0,));assert S==tuple(S0)
    else:S,V,M,P,Q,Fill,G,H=geometry(d,m)
    T0=[];RT=[];MT=[]
    tags=tuple(t for _,A in trace(raw_module(n,False),d)for t in A)
    for k in range(3):
        j=(k+1)%3;a,b=S[k],S[j];T=Tape(a*b)
        Z=[[T.zero if i*b+h in M[k] else T.atom(i*b+h) for h in range(b)]for i in range(a)]
        if order[k]==0:
            L=[[sum(u*Z[i][h]for i,u in V0)for h in range(b)]for V0 in G[k]]
            X=[sum(v*R[h]for h,v in V0)for R in L for V0 in H[j]]
        else:
            L=[[sum(v*R[h]for h,v in V0)for V0 in H[j]]for R in Z]
            X=[sum(u*L[i][h]for i,u in V0)for V0 in G[k] for h in range(b)]
        B=dict(tuned=True,fused=bool(fuse>>k&1),gamma_anchor=(2,3),metadata_K=V)
        src,oo,yy=build_map(n,k,S,Fill,P,Q,True,True,set(),**B)
        if k==2:
            vv=dict(zip(yy,pull(src,list(yy.values()),T,X),strict=True))
            K=[T.zero for z in range(2*d)]
            for j0 in V:
                i0=next(i for i in V if i!=j0);K[d+j0]=-vv[0,i0,j0]-vv[1,i0,j0]
            src,oo,yy=build_map(n,k,S,Fill,P,Q,True,True,set(),**B,ghost=(2*d,directions(d),'coherent'));X+=K
        O=pull(src,[*oo,*yy.values()],T,X)
        T0.append(T);RT.append(dict(zip(tags,O[:len(tags)],strict=True)));MT.append(dict(zip(yy,O[len(tags):],strict=True)))
    return S,V,M,tags,T0,RT,MT

def programs(d,m,D,bulk):
    S,V,M,tags,T,F0,Y=D;R=[rows(t) for t in T]
    active={}
    for g in tags:
        Z=[q[g]for q in F0];U=[r(z.x)for r,z in zip(R,Z,strict=True)]
        if all(U):active[g]=[Z,U]
    bad=set();updates={};reb=[];rel=[]
    for Z in combinations(V,3):
      for W in (Z,Z[::-1]):
        A=[(('cube',W,0),-1),(('cube',W,1),-1)]+[(('tri',W[t:]+W[:t],b),1)for t,b in product(range(3),(0,1))]
        bad.update(g for g,q in A)
        if not bulk:
            q0,c0=next((g,s)for g,s in A if g in active);X0=active[q0][0][1]
            rel.append((q0,[(g,-s*F(1,c0)*X0)for g,s in A if g in active and g!=q0]))
    def add(Z):
        if all(r(z.x)for r,z in zip(R,Z,strict=True)):reb.append(Z)
    if bulk:
        a,b,W0,_=valid_formulas();Z0=[*a,*b];same={(j,c):F(w)for j,c,w in W0}
        def v(a,X,i,j):return sum(u*Y[a][2*b if a==2 else b,i,j]for b,u in X.items())
        SW={}
        for t,(a,u,x,g,h) in enumerate(Z0):
            c=(a+2)%3
            SW[t,'out']={i:sum(v(c,g,i,j) for j in V if i!=j)for i in V}
            SW[t,'in']={i:sum(v(c,h,j,i) for j in V if i!=j)for i in V}
        for i,j in permutations(V,2):
            for t,(a,u,x,g,h) in enumerate(Z0):
                b,c=(a+1)%3,(a+2)%3
                U0=v(a,u,i,j);V0=v(b,x,i,j)
                W=SW[t,'out'][j]-v(c,g,j,i)+SW[t,'in'][i]-v(c,h,j,i)
                W+=(len(V)-2)*sum(w*Y[c][2*k if c==2 else k,i,j]for (q,k),w in same.items()if q==t)
                if not all(R[k](z.x) for k,z in zip((a,b,c),(U0,V0,W))):continue
                q=('edge',(i,j),(8,0,7,2)[t]) if t<4 else None
                if q in active:
                    X,Xr=active[q];f=F(1)
                    for k,n in ((a,U0),(b,V0)):
                        e,u0=normalize(R[k](n.x));e0,v0=normalize(Xr[k])
                        u0,s=norm(u0);v0,t0=norm(v0)
                        assert u0==v0,(q,k)
                        f*=e*s/(e0*t0)
                    X=list(X);X[c]+=f*W
                    updates[q]=X
                else:
                    X=[None]*3;X[a],X[b],X[c]=U0,V0,W;add(X)
    else:
        bad={q for q,w in rel}
        for q,W in rel:
            for g,w in W:
                X=list(active[g][0]);X[1]+=w;updates[g]=X
    O=[updates.get(g,X)for g,(X,U)in active.items()if g not in bad]
    O=[X for X in O if all(r(z.x)for r,z in zip(R,X,strict=True))]
    O+=reb
    return [tuple(n.x for n in r0)for r0 in zip(*O,strict=True)]

def canon(w,V):
    A=tuple(norm(x)for x in V)
    for x,c in A:w*=c
    return w,tuple(x for x,c in A)

def run(d,m,mode,order=(0,0,0),fuse=0,bmode=0):
    assert 0<=fuse<=3
    t0=time.monotonic();D=prepare(d,m,order,fuse,bmode);S,V,M,tags,T,F0,Y=D
    A=[]
    for bulk in (False,True):
        O=programs(d,m,D,bulk);U,P,changes=compress(T,O);r=len(U)
        stages=[]
        for a,(t,g) in enumerate(zip(T,P)):
            used,c=live(t,g);n=sum(1<=x<=t.n for x in used)
            stages.append(dict(add_sub=c['A']+(r-n if a==2 else 0),nonunit=c['S']))
        score=sum(sum(V.values())for V in stages)
        checks=[(p,check(S,M,T,P,p,2501+k))for k,p in enumerate((65521,65519,65497))]
        stem='x'.join(map(str,S))+f'_m{r}_Q_B-E35-OPPOSITE-HALF-ZERO-CORE-'+('NONLOCAL'if bulk else 'LOCAL-FACE-COMPRESSED')+f'-m{m}-a1'+(f'-B{bmode}'if bmode else '')
        R0=[rows(t)for t in T]
        K=[canon(s,tuple(v for v,o in X))for s,X in U]
        V0=[]
        for v in zip(*P,strict=True):
            X=[normalize(rr(i))for rr,i in zip(R0,v,strict=True)]
            w=X[0][0]*X[1][0]*X[2][0];V0.append(canon(w,tuple(tuple(u)for q,u in X)))
        assert K==V0
        with gzip.open(stem+'.txt.gz','rt') as f:
            shape,c=load(f);assert shape==S and c==r;F1=list(map(read,f));L=[canon(w,q)for w,q in F1]
        import hashlib
        orig=hashlib.sha256(gzip.open(stem+'.txt.gz','rb').read()).hexdigest()
        from collections import Counter
        assert Counter(K)==Counter(L),('normalized leaf mismatch',bulk,len(Counter(K)-Counter(L)),len(Counter(L)-Counter(K)))
        data=dict(bulk=bulk,rank=r,linear=score,stages=stages,checks=checks,order=order,fused=fuse,B_band=bmode,source_archive=stem+'.txt.gz',compression=changes,seconds=time.monotonic()-t0)
        if mode=='tape':
            from E35_odd_triangle_star_potential_materialize import verify
            stem=stem+'-opp-moment-'+''.join(map(str,order))+(f'-fused{fuse}' if fuse else '')
            archive0=[]
            for g in zip(*P,strict=True):
                V1=[normalize(r0(j))for r0,j in zip(R0,g,strict=True)]
                archive0.append((V1[0][0]*V1[1][0]*V1[2][0],tuple(tuple(X)for h,X in V1)))
            assert [canon(w,Q)for w,Q in archive0]==V0
            src=verify(S,archive0,stem,M)
            tape=stem+'-tape.json.gz'
            phases=[pack(t,W)[0]for t,W in zip(T,P,strict=True)]
            score=0
            for k,(t,g) in enumerate(zip(T,P,strict=True)):
                use,ops=live(t,g)
                score+=sum(ops.values())+(r-sum(1<=x<=t.n for x in use)if k==2 else 0)
            C=dict(FMM_linear_tape_format=1,shape=S,rank=r,linear=score,masks=[sorted(z)for z in M],phases=phases,source_archive=src['archive'],source_archive_uncompressed_sha256=src['sha256_uncompressed'])
            with gzip.GzipFile(filename=tape,mode='wb',mtime=0,compresslevel=3)as z:z.write(json.dumps(C,separators=(',',':')).encode())
            source_audit(tape);adjoint(tape);rev=tape.removesuffix('.json.gz')+'-lane-adjoint.json.gz';reverse_audit(rev);J=json.load(gzip.open(rev,'rt'))
            data.update(linear=J['linear'],counts=J['counts'],tape=rev,replay_archive=src)
        print(data,flush=True);A.append(data)
    Path(f'B-E35-OPPOSITE-HALF-ARITHMETIC-d{d}-m{m}-'+''.join(map(str,order))+'-'+mode+(f'-fused{fuse}' if fuse else '')+(f'-B{bmode}'if bmode else '')+'.json').write_text(json.dumps(A,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]if len(sys.argv)>3 else 'counts',tuple(map(int,sys.argv[4]))if len(sys.argv)>4 else (0,0,0),int(sys.argv[5]) if len(sys.argv)>5 else 0,int(sys.argv[6]) if len(sys.argv)>6 else 0)

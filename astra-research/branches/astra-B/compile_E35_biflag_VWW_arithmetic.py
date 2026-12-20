"""Small exact live tape for cyclic VWW biflag, same ordinary control."""
from itertools import permutations,product,combinations
from fractions import Fraction as F
from collections import Counter
import gzip,json,sys,time
from pathlib import Path
from e12_circuit import N,Tape
from complete_fmm_crop import rows
from install_E51_column_aggregate import normalize,norm,load,read
from compile_E35_mixed_half_compounded_arithmetic import compress
from replay_E35_opposite_biflag_VWW import raw_even,construct,ROOT
from compile_E35_mixed_half_arithmetic import check
from E35_odd_triangle_star_potential_materialize import verify
from optimize_masked_E35_tape_adjoint import pack,run as adjoint
from audit_E35_compiled_tape import run as source_audit
from audit_E35_masked_adjoint_tape_archive import run as reverse_audit
from evaluate_mod_fmm import live

def chart(d,m,l,adapt):
    n=2*d;S,V,W,M,G,H=raw_even(d,m,l,guard_full=True,adapt=adapt,geometry_only=True)
    tag=[]
    src=construct.read_lita(ROOT/'.local/ref/lita.py');l0=src._Lift(n);y=l0.entry
    for A in combinations(range(d+1),3):
        for i,j,k in permutations(A):
            for b in (0,1):
                if i<j<k or i>j>k:tag.append(('cube',(i,j,k),b))
                tag.append(('tri',(i,j,k),b))
    for A in combinations(range(d),2):
        for i,j in (A,A[::-1]):
            pi=y(1,i,j)+y(2,j,i)-l0.g
            tag.extend(('edge',(i,j),k)for k in range(12)if pi or k not in (3,4,5,9,10,11))
    q=sum(1 for _ in src._boundary_edges(l0));p=sum(1 for _ in src._center(l0));tag.extend(('other',(i,),0)for i in range(q+p))
    T=[];Y=[];Z=[]
    for a in range(3):
        A=Tape(n*n);T.append(A)
        X=[[A.zero if i*n+j in M[a] else A.atom(i*n+j)for j in range(n)]for i in range(n)]
        Y0=[[sum(u*X[i][j]for i,u in U)for j in range(n)]for U in G]
        R=[sum(v*U[j]for j,v in W0)for U in Y0 for W0 in H]
        mod=construct.read_lita(ROOT/'.local/ref/lita.py')
        class F0:
            def __init__(self,C0,d=1,*,node=None):
                self.v={i:F(c,d)for i,c in C0.items()if c}
                self.x=sum(c*R[i]for i,c in self.v.items()) if node is None else node
            @staticmethod
            def sum(L):
                v={};x=A.zero
                for U in L:
                    x+=U.x
                    for i,c in U.v.items():v[i]=v.get(i,0)+c
                return F0(v,node=x)
            def __bool__(self):return bool(self.v)
            def __neg__(self):return self*-1
            def __add__(self,B):return self if B==0 else F0.sum((self,B))
            __radd__=__add__
            def __sub__(self,B):return self+-B
            def __mul__(self,r):return F0({i:c*r for i,c in self.v.items()},node=r*self.x)
            __rmul__=__mul__
            def __truediv__(self,r):return self*F(1,r)
        mod._Form=F0;l0=mod._Lift(n);O=[]
        for f in (mod._triangles,mod._ordinary_edges,mod._boundary_edges,mod._center):
            O.extend(U[a].x for U in f(l0))
        assert len(O)==len(tag);Z.append(dict(zip(tag,O,strict=True)))
        Y.append({(k,i,j):l0.entry(k,i,j).x for i,j in permutations(V+W,2)for k in range(4)})
    return S,V,W,M,T,Z,Y,tag

def actual(data,bulk):
    S,V,W,M,T,Z,Y,tag=data;P,Q=set(V),set(W);A=tuple(sorted(P|Q));ell=len(W);R=[rows(t)for t in T]
    active={}
    for g in tag:
        U0=[U[g]for U in Z]
        if all(r(U.x)for r,U in zip(R,U0,strict=True)):active[g]=U0
    rem=set();O0=[]
    for X in combinations(A,3):
        if len(set(X)&P)!=1:continue
        for C0 in (X,X[::-1]):
            P0=[('cube',C0,b)for b in (0,1)]+[('tri',C0[k:]+C0[:k],b)for k,b in product(range(3),(0,1))]
            rem.update(P0)
            if not bulk:
                Z0=[tuple(U.x for U in active[g])for g in P0 if g in active]
                if not Z0:continue
                _,W0,_=compress(T,list(zip(*Z0,strict=True)))
                O0.extend(tuple(N(t,j)for t,j in zip(T,V0,strict=True))for V0 in zip(*W0,strict=True))
    updates={};reb=[]
    if bulk:
        J=json.loads(Path('B-E35-OPPOSITE-BIFLAG-MIXED-VWW-EXACT-v3.json').read_bytes())['coefficients'][2]
        def lin0(a,U,i,j):return sum((F(v)*Y[a][2*int(k)if i in Q and j in P else int(k),i,j]for k,v in U.items()),T[a].zero)
        for i,j in permutations(W,2):
            for a,L0,L1,g,out,inc,same in J:
                b,c=(a+1)%3,(a+2)%3;U0=lin0(a,L0,i,j);V0=lin0(b,L1,i,j)
                W0=sum((lin0(c,out,j,k)+lin0(c,inc,k,i)for k in V),T[c].zero)+len(V)*lin0(c,same,i,j)
                if not all(R[k](z.x)for k,z in zip((a,b,c),(U0,V0,W0))):continue
                R0=('edge',(i,j),g)
                if R0 in active:
                    X=list(active[R0]);f=F(1)
                    for k,u in ((a,U0),(b,V0)):
                        e,x=normalize(R[k](u.x));e0,y=normalize(R[k](X[k].x));x,s=norm(x);y,t=norm(y);assert x==y
                        f*=e*s/(e0*t)
                    X[c]+=f*W0;updates[R0]=X
                else:
                    X=[None]*3;X[a],X[b],X[c]=U0,V0,W0;reb.append(X)
        for i in V:
            A0=[{j:Y[k][0,i,j]+Y[k][1,i,j]for j in W}for k in range(3)]
            B0=[{j:Y[k][0,j,i]+Y[k][2,j,i]for j in W}for k in range(3)]
            if ell*(ell-1)<3*ell+1:
                for j,k in permutations(W,2):reb.append([a[j]+b[k]for a,b in zip(A0,B0,strict=True)])
            else:
                aa=[sum(C.values())for C in A0];bb=[sum(C.values())for C in B0]
                for j in W:
                    for L0,u in (([A0[k][j]+bb[k]/ell for k in range(3)],ell),([B0[k][j]+aa[k]/ell for k in range(3)],ell),([A0[k][j]+B0[k][j]for k in range(3)],-1)):
                        L0[1]*=u;reb.append(L0)
                V0=[x+y for x,y in zip(aa,bb,strict=True)];V0[1]*=-F(1,ell);reb.append(V0)
    X=[updates.get(g,O)for g,O in active.items()if g not in rem];X+=reb if bulk else O0
    X=[tuple(z.x for z in U)for U in X if all(r(z.x)for r,z in zip(R,U,strict=True))]
    return list(zip(*X,strict=True))

def run(d,m,l,adapt=0):
    t0=time.monotonic();D=chart(d,m,l,adapt);S,V,W,M,T,*_=D;all0=[]
    for bulk in (False,True):
        O=actual(D,bulk);U,P,changes=compress(T,O);r=len(U)
        score=0;archive0=[];R=[rows(t)for t in T]
        for k,(t,g) in enumerate(zip(T,P,strict=True)):
            used,ops=live(t,g);score+=sum(ops.values())+(r-sum(1<=x<=t.n for x in used)if k==2 else 0)
        for v in zip(*P,strict=True):
            X=[normalize(rr(i))for rr,i in zip(R,v,strict=True)]
            w=X[0][0]*X[1][0]*X[2][0];archive0.append((w,tuple(tuple(u)for q,u in X)))
        def can(w,Z):
            L=tuple(norm(x)for x in Z)
            for x,s in L:w*=s
            return w,tuple(x for x,s in L)
        method='NONLOCAL'if bulk else 'LOCAL'
        pref='x'.join(map(str,S))+f'_m{r}_Q_B-E35-OPPOSITE-BIFLAG-VWW-{method}-m{m}-l{l}-fullguard'
        source=None;origin=None
        for ver in ('-v5','-v4'):
            path=Path(pref+ver+('-adapt'if adapt else '')+'.txt.gz')
            log=path.with_name(path.name.removesuffix('.txt.gz')+'.verify.log')
            if not (path.is_file()and log.is_file()):continue
            V0=json.loads(log.read_bytes());assert not V0['violations']
            with gzip.open(path,'rt')as f:
                shape,a=load(f);assert shape==S and a==r;L=list(map(read,f))
            assert Counter(can(w,Z)for w,Z in L)==Counter(can(w,Z)for w,Z in archive0)
            source=path.name;origin=V0;break
        stem='x'.join(map(str,S))+f'_m{r}_Q_B-E35-BIFLAG-VWW-COMPILED-{method}-m{m}-l{l}'+('-adapt'if adapt else '')
        if origin is not None:
            import materialize_B_E35_76_nested_public_leaves as G
            C=G.emit(S,archive0,'VWW-TAPE-GAUGE-'+method+f'-m{m}-l{l}'+('-adapt'if adapt else ''))
            C.update(exact_multiset_identity=source,source_verification=origin)
        else:C=verify(S,archive0,stem,M)
        tape=stem+'-tape.json.gz';J=dict(FMM_linear_tape_format=1,shape=S,rank=r,linear=score,masks=[sorted(z)for z in M],phases=[pack(t,W)[0]for t,W in zip(T,P,strict=True)],source_archive=C['archive'],source_archive_uncompressed_sha256=C['sha256_uncompressed'])
        with gzip.GzipFile(filename=tape,mode='wb',mtime=0,compresslevel=3)as z:z.write(json.dumps(J,separators=(',',':')).encode())
        source_audit(tape);adjoint(tape);rev=tape.removesuffix('.json.gz')+'-lane-adjoint.json.gz';reverse_audit(rev);J=json.load(gzip.open(rev,'rt'))
        K=dict(rank=r,linear=J['linear'],counts=J['counts'],tape=rev,range_factored=bool(adapt),bulk=bulk,physical=C,comparison_source=source,compression=changes,seconds=time.monotonic()-t0);print(K,flush=True);all0.append(K)
    Path(f'B-E35-BIFLAG-VWW-ARITHMETIC-d{d}-m{m}-l{l}'+('-adapt'if adapt else '')+'.json').write_text(json.dumps(all0,indent=2)+'\n')
if __name__=='__main__':run(*map(int,sys.argv[1:]))

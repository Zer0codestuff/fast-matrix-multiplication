#!/usr/bin/env python3
"""Binary rank-16 SAT on the 8-cube, with optional frozen projected A/B pairs."""
from pathlib import Path
from random import Random
from collections import Counter
import itertools,json,sys,argparse,time,gzip,hashlib,subprocess,re
D=Path(__file__).resolve().parent
sys.path[:0]=[str(D.parent),str(D.parent/'sat-local/vendor')]
from lift_core import *
from pysat.solvers import Cadical195
from residual_structure import slices,choose_comb,rank,mat_trans,mapx
from find_rank3_completion import system,solve
def mask(f):return sum((a&1)<<j for j,a in enumerate(f))
class CNF:
    def __init__(self,native=False):self.n=0;self.clauses=[];self.andcache={};self.native=native;self.xors=[]
    def new(self):
        self.n+=1;return self.n
    def add(self,*a):
        if any(x is True for x in a):return
        self.clauses.append([x for x in a if x is not False])
    def AND(self,a,b):
        if a is False or b is False:return False
        if a is True:return b
        if b is True:return a
        if a==b:return a
        p=tuple(sorted((a,b)))
        x=self.andcache.get(p)
        if x is not None:return x
        x=self.new();self.andcache[p]=x
        self.add(-x,a);self.add(-x,b);self.add(x,-a,-b);return x
    def XOR(self,a,b):
        if a is False:return b
        if b is False:return a
        if a is True:return self.NEG(b)
        if b is True:return self.NEG(a)
        if a==b:return False
        if a==-b:return True
        x=self.new()
        if self.native:self.assert_parity([a,b,x],False)
        else:self.add(a,b,-x);self.add(-a,-b,-x);self.add(-a,b,x);self.add(a,-b,x)
        return x
    def assert_parity(self,vs,b):
        d=Counter()
        for v in vs:
            if v is False:continue
            if v is True:b^=1;continue
            if v<0:b^=1;v=-v
            d[v]^=1
        if self.native:
            L=sorted(v for v,p in d.items() if p)
            if L:self.xors.append((L,bool(b)))
            elif b:self.add(False)
            return
        cur=False
        for v in sorted(d):
            if d[v]:cur=self.XOR(cur,v)
        if cur is True:self.add(bool(b))
        elif cur is False:self.add(not b)
        else:self.add(cur if b else -cur)
    def NEG(self,v):
        return not v if v is True or v is False else -v
    def OR(self,a,b):
        return self.NEG(self.AND(self.NEG(a),self.NEG(b)))
    def tally(self,vs,atleast):
        if atleast<=0:return True
        if atleast>len(vs):return False
        dp=[True]+[False]*atleast
        for v in vs:
            for j in range(atleast,0,-1):
                dp[j]=self.OR(dp[j],self.AND(dp[j-1],v))
        return dp[atleast]
    def val(self,v,model):
        if v is True or v is False:return v
        return model[v] if v>0 else not model[-v]

def encode(T,pairs,r,plant=None,lex=False,cuts=False,light=False,pencil=False,old_C=None,breaker=None,native=False,even=False):
    c=CNF(native=native);X=[];latents=[[],[]]
    if pencil:
        assert r==16 and not pairs and not plant and not light
        matrices=[choose_comb(slices(T,2),x) for x in (32,128)]
        bases=[]
        for R in matrices:
            M=mat_trans(R);K=system(M);assert len(K)==4
            A=[v for v,a in K.values()];L=system(A);coeff=[solve(L,v) for v in M]
            B=[sum(((a>>j)&1)<<i for i,a in enumerate(coeff)) for j in range(4)]
            assert [xor_words(B[j] for j in range(4) if (A[j]>>i)&1) for i in range(8)]==R
            bases.append((A,B))
    def linear_form(Y,W,i):
        x=False
        for g,y in zip(Y,W):
            if y>>i&1:x=c.XOR(x,g)
        return x
    for i in range(r):
        if pencil and i>=8:
            g=(i-8)//4;L=[[c.new() for k in range(4)] for m in range(2)]
            Z=[[linear_form(Y,W,j) for j in range(8)] for Y,W in zip(L,bases[g])]
            Z.append([c.new() if j not in (5,7) else (g==0 if j==5 else g==1) for j in range(8)])
            latents[g].append(L)
        else:
            Z=[[c.new() if m==2 or i>=len(pairs) or j<2 else bool(pairs[i][m]>>(j-2)&1) for j in range(8)] for m in range(3)]
            if light:Z[2][0]=bool(i<8)
            if pencil:
                Z[2][5]=Z[2][7]=False
                if old_C:
                    selectors=[]
                    for v in old_C:
                        m0=c.new();selectors.append(m0)
                        for j,x in enumerate(Z[2]):
                            if (v>>j)&1:c.add(-m0,x)
                            else:c.add(-m0,c.NEG(x))
                    c.add(*selectors)
        X.append(Z)
    if pencil:
        for A in latents:
            for i,j in itertools.product(range(4),repeat=2):
                c.assert_parity([c.AND(u,v) for u,v in zip(A[i][0],A[j][1])],i==j)
    if even:
        assert r==15 and not plant
        for m,j in itertools.product(range(3),range(8)):
            c.assert_parity([t[m][j] for t in X],False)
    if breaker:
        def forbid(f,v):
            return [c.NEG(x) if (v>>j)&1 else x for j,x in enumerate(f)]
        for a in range(1,256):
            if a not in breaker:c.add(*forbid(X[0][0],a))
            else:
                bad=breaker[a];L=forbid(X[0][0],a)
                for b in bad:c.add(*L,*forbid(X[0][1],b))
    if plant:
        for i,row in enumerate(X):
            for m,f in enumerate(row):
                for j,v in enumerate(f):
                    b=plant[i][m]>>j&1
                    if v is True or v is False:assert v==bool(b)
                    else:c.add(v if b else -v)
    if lex:
        # Nondecreasing unsigned A masks among arbitrary extra terms (ties allowed).
        for i in range(len(pairs),r-1):
            if (light and i==7) or (pencil and i>=7):continue
            aa,bb=X[i][0],X[i+1][0];eq=True
            for j in reversed(range(8)):
                a,b=aa[j],bb[j]
                assert isinstance(a,int) and isinstance(b,int)
                c.add(False if eq is True else -eq,-a,b)
                z=c.XOR(a,b)
                eq=c.AND(eq,-z)
    if cuts:
        # Valid for this tensor: rank counts of slices, all-invertible 3-flats,
        # and a global weighted argument guarantees >0 light full-rank slices.
        for m in range(3):
            Sd=slices(T,m);rk={x:rank(choose_comb(Sd,x)) for x in range(1,256)}
            full={x for x,v in rk.items() if v==8}
            assert len(full)==72
            H={}
            for x in range(1,256):
                HH=[]
                for A in X:
                    v=False
                    for j in bits(x):v=c.XOR(v,A[m][j])
                    HH.append(v)
                H[x]=HH
                if x in full:c.add(c.tally(HH,8))
            flats={}
            for a,b,d in itertools.combinations(sorted(full),3):
                q=(a,b,d,a^b,a^d,b^d,a^b^d)
                if all(t in full for t in q):flats.setdefault(tuple(sorted(q)),(a,b,d))
            assert len(flats)==16
            for a,b,d in flats.values():
                F=[c.NEG(c.OR(c.OR(u,v),w)) for u,v,w in zip(H[a],H[b],H[d])]
                c.add(c.NEG(c.tally(F,r-14+1)))
            if r<=16:
                for W in flats:
                    c.add(*[c.NEG(c.tally(H[x],9)) for x in W])
            if r<=16:
                e=[v for v in range(1,256) if sum((x&v).bit_count()%2 for x in full)>40]
                assert len(e)==6 and all(sum((x&v).bit_count()%2 for x in full)==48 for v in e)
                assert any(all(not (x&v).bit_count()%2 for v in e) for x in full)
                L=[c.NEG(c.tally(H[x],10)) for x in sorted(full)]
                c.add(c.tally(L,min(72,max(0,(720-(48*r-64)+1)//2))))
    if light:
        # The first slice is identity and exactly eight products support it.
        # AB^T=I is already a Brent condition; B^T A=I is safe and improves propagation.
        for i,j in itertools.product(range(8),repeat=2):
            c.assert_parity([c.AND(u,v) for u,v in zip(X[i][0],X[j][1])],i==j)
    Cs=[[] for _ in range(512)]
    for A,B,C in X:
        AB=[[c.AND(a,b) for b in B] for a in A]
        for i,j,k in itertools.product(range(8),repeat=3):
            Cs[64*i+8*j+k].append(c.AND(AB[i][j],C[k]))
    for y,v in zip(Cs,T):c.assert_parity(y,v)
    return c,X
def light_change(T,x):
    assert 0<x<256
    M=[sum(xor_words(T[64*i+8*j+k] for k in bits(x))<<i for i in range(8)) for j in range(8)]
    L=system(M);assert len(L)==8
    Mi=[solve(L,1<<i) for i in range(8)]
    p=next(bits(x));C=[x]+[1<<i for i in range(8) if i!=p]
    ci=system(mat_trans(C));assert len(ci)==8
    def apply(u,U):return xor_words(U[j] for j in bits(u))
    def change(T0,U,m):
        out=[0]*512
        for i,j,k in itertools.product(range(8),repeat=3):
            a=[i,j,k]
            if not T0[64*i+8*j+k]:continue
            u=a[m]
            for t in bits(U[u]):
                a[m]=t;out[64*a[0]+8*a[1]+a[2]]^=1
        return out
    R=change(change(T,mat_trans(C),2),Mi,0)
    assert all(R[64*i+8*j]==int(i==j) for i in range(8) for j in range(8))
    def inverse(X):
        return [(apply(a,M),b,solve(ci,c)) for a,b,c in X]
    return R,inverse,M,Mi

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--scheme',default='4x4x4_48_201');p.add_argument('--keep',type=int,default=13);p.add_argument('--drop',type=int,default=0)
    p.add_argument('--omit',help='Comma-separated 0-based projected-pair indices to leave free');p.add_argument('--r',type=int,default=16);p.add_argument('--budget',type=int,default=30000)
    p.add_argument('--plant',action='store_true');p.add_argument('--lex',action='store_true');p.add_argument('--proof',action='store_true');p.add_argument('--cuts',action='store_true');p.add_argument('--light-mask',type=int);p.add_argument('--pencil-split',action='store_true');p.add_argument('--pencil-old-c',action='store_true');p.add_argument('--light-stabilizer',action='store_true');p.add_argument('--solver',choices=('cadical','cms'),default='cadical');p.add_argument('--seconds',type=int,default=60);p.add_argument('--even-factors',action='store_true')
    a=p.parse_args()
    X0=json.loads((D/(a.scheme+'_residual_8cube.json')).read_text());T=[x&1 for x in X0['residual']]
    D1=json.loads((D/(a.scheme+'_core_boundary.json')).read_text());pairs=[(mask(u),mask(v)) for u,v,w in D1['core_terms']]
    if a.omit is not None:
        omit=sorted(set(map(int,a.omit.split(','))))
        assert all(0<=i<len(pairs) for i in omit)
        pairs=[v for i,v in enumerate(pairs) if i not in omit]
        a.keep=len(pairs);suffix='omit'+'-'.join(map(str,omit))
    else:
        p0=len(pairs)-a.keep
        del pairs[a.drop:a.drop+p0]
        assert len(pairs)==a.keep or not a.keep
        if not a.keep:pairs=[]
        suffix=f'drop{a.drop}'
    T_orig=T.copy();breaker=None
    if a.light_mask is not None:
        assert not pairs and not a.plant
        T,inverse,M0,Mi=light_change(T,a.light_mask);suffix+=f'-light{a.light_mask}'
        if a.light_stabilizer:
            assert a.lex
            def phi(A,z):return xor_words(A[i] for i in bits(z))
            D0=json.loads((D/(a.scheme+'_ambient_residual_symmetry.json')).read_text())
            K=[]
            for g in D0['ambient_symmetries_and_induced_maps']:
                A2,B2,C2=g['induced']
                if sum(((a.light_mask&v).bit_count()%2)<<i for i,v in enumerate(C2))==a.light_mask:
                    R=[phi(Mi,phi(A2,x)) for x in M0]
                    K.append((R,B2))
            assert K
            breakpoint={}
            for v in range(1,256):
                if min(phi(A2,v) for A2,B2 in K)!=v:continue
                H=[B2 for A2,B2 in K if phi(A2,v)==v]
                assert H
                breakpoint[v]=[b for b in range(1,256) if min(phi(B2,b) for B2 in H)<b]
            breaker=breakpoint
            suffix+='-stabilizer'
            print('active slice stabilizer',len(K),'eligible first A orbits',len(breaker),flush=True)
    if a.cuts:suffix+='-cuts'
    if a.even_factors:suffix+='-evenfactors'
    oldc=None
    if a.pencil_old_c:
        assert a.pencil_split
        from fractions import Fraction
        from fractional_term_graph import primitive
        H=[[[Fraction(v) for v in m] for m in t] for t in X0['residual_rational_rank16']]
        oldc=[sum((x&1)<<j for j,x in enumerate(r[2])) for _,r in primitive(H)]
    if a.pencil_split:suffix+='-pencil'+('-oldc' if oldc else '')
    fx=None
    if a.plant:
        p=Random(423456);fx=[((v[0]<<2)|p.randrange(4),(v[1]<<2)|p.randrange(4),p.randrange(1,256)) for v in pairs]
        fx.extend(tuple(p.randrange(1,256) for _ in range(3)) for i in range(a.r-len(fx)))
        if a.lex:fx[len(pairs):]=sorted(fx[len(pairs):])
        y=xor_words(rank1(*x,(8,8,8)) for x in fx);T=[y>>j&1 for j in range(512)]
    native=a.solver=='cms'
    if native:suffix+='-cms'
    c,vars=encode(T,pairs,a.r,fx,a.lex,a.cuts,a.light_mask is not None,a.pencil_split,oldc,breaker,native,a.even_factors)
    meta={'scheme':a.scheme,'rank_cap':a.r,'gates_vars':c.n,'clauses':len(c.clauses),'native_xor_clauses':len(c.xors),'frozen_projected_pairs':pairs,'conflict_budget':a.budget,'planted_regression':a.plant,'lex_extras':a.lex,'slice_rank_cuts':a.cuts,'first_eight_light_slice_original_mask':a.light_mask,'rank8_C_pencil_direct_split':a.pencil_split,'pencil_old_C':a.pencil_old_c,'stabilizer_first_pair_breaker':a.light_stabilizer,'even_total_in_each_factor_mode':a.even_factors}
    print(meta,flush=True)
    t=time.monotonic()
    name=a.scheme+f'_binary_rank{a.r}_sat_keep{a.keep}_{suffix}'
    M=set()
    if native:
        assert not a.proof
        B0=[p for p in (D.parent/'sat-local/cms/build').rglob('cryptominisat5') if p.is_file()]
        assert len(B0)==1 and B0[0].is_file(),B0
        lines=[' '.join(map(str,row+[0])) for row in c.clauses]
        lines+=['x'+' '.join(map(str,([L[0] if b else -L[0]]+L[1:]+[0]))) for L,b in c.xors]
        file=D/(name+'.xcnf')
        file.write_text('p cnf %d %d\n'%(c.n,len(lines))+'\n'.join(lines)+'\n')
        p0=subprocess.run([str(B0[0]),'--verb=0','--threads=1',f'--maxtime={a.seconds}',str(file)],capture_output=True,text=True,timeout=a.seconds+90)
        (D/(name+'_cms_stdout.log')).write_text(p0.stdout+p0.stderr)
        if 's SATISFIABLE' in p0.stdout:
            res=True
            M={int(v) for l in p0.stdout.splitlines() if l.startswith('v ') for v in l.split()[1:] if int(v)>0}
        elif 's UNSATISFIABLE' in p0.stdout:res=False
        else:res=None
        stats={'returncode':p0.returncode}
    else:
        with Cadical195(bootstrap_with=c.clauses,with_proof=a.proof) as S:
            S.conf_budget(a.budget);res=S.solve_limited();stats=S.accum_stats()
            if res:M=set(x for x in S.get_model() if x>0)
            if a.proof and res is False:
                cnf=('p cnf %d %d\n'%(c.n,len(c.clauses))+'\n'.join(' '.join(map(str,row+[0])) for row in c.clauses)+'\n').encode()
                proof=('\n'.join(S.get_proof())+'\n').encode()
                pf=D/'proofs';(pf/(name+'.cnf.gz')).write_bytes(gzip.compress(cnf,mtime=0))
                (pf/(name+'.drat.gz')).write_bytes(gzip.compress(proof,mtime=0))
                meta['unsat_proof']={'name':name,'cnf_sha256':hashlib.sha256(cnf).hexdigest(),'drat_sha256':hashlib.sha256(proof).hexdigest(),'proof_bytes':len(proof)}
    if res:
        model={i:i in M for i in range(1,c.n+1)}
        ans=[tuple(sum(bool(c.val(v,model))<<j for j,v in enumerate(f)) for f in row) for row in vars]
        z=xor_words(rank1(*x,(8,8,8)) for x in ans);assert z==sum(v<<j for j,v in enumerate(T))
        if a.light_mask is not None:
            ans=inverse(ans)
            assert xor_words(rank1(*x,(8,8,8)) for x in ans)==sum(v<<j for j,v in enumerate(T_orig))
        meta['factors']=ans
    meta.update({'result':res,'solver_stats':stats,'wall_seconds':time.monotonic()-t})
    f=D/(a.scheme+f'_binary_rank{a.r}_sat_keep{a.keep}_{suffix}_plant{int(a.plant)}.json')
    f.write_text(json.dumps(meta,indent=2)+'\n');print(meta,flush=True)

#!/usr/bin/env python3
"""Replay KM corrections in its native summand order, independently of any AT witness."""
from pathlib import Path
import json,sys,random,itertools,gzip,hashlib,os
basedir=Path(__file__).resolve().parent
home=Path(os.environ['FMM_SEED_DIR']).absolute() if 'FMM_SEED_DIR' in os.environ else basedir
assert home.is_relative_to(basedir.parent)
sys.path.insert(0,str(basedir.parent))
from lift_core import *
from find_rank3_completion import system,solve
from verify_rankone_pair_compatibility import rank1_with_slice
from prepare_rankone_rescue import load_pairs,prepare
from verify_fmm_f01_completion import unpack,full_tensors
from reduce_quadratic import report,Poly
from mod8_family_obstruction import toggle,lowwords,kernel,mod8_residual
from climb_precision import add_digit,climb,residual_t

def write(name,d):
    (home/name).write_text(json.dumps(d,separators=(',',':'))+'\n')
def read(name):return json.loads((home/name).read_text())
def get():
    return canonical_library(home/'km47_seed.npz')
def candidates(Q,s):
    pairs=load_pairs(home/'km47_two_slice_wide_results.txt');data={};exact=[{},{}]
    for line in (home/'km47_rankone_rescue_wide_results.txt').read_text().splitlines():
        f=line.split()
        if f[0]!='witness':continue
        i,side,a,b,nn,*ns=map(int,f[1:])
        assert len(ns)==nn
        axis,x=pairs[i][2*side:2*side+2];u,y=pairs[i][2*(1-side):2*(1-side)+2]
        dest=data.setdefault((u,y),{})
        ex=exact[side].setdefault(i,{})
        for j in range(1<<nn):
            v=b^xor_words(ns[t] for t in bits(j));
            if not v:continue
            f,A=rank1_with_slice(s,axis,x,a,v)
            af=Q.project(A);ex.setdefault(af,f)
            dest.setdefault(Q.target^af,f)
    n=0
    for i in exact[0].keys() & exact[1].keys():
        for q,a in exact[0][i].items():
            b=exact[1][i].get(q^Q.target)
            if b is not None:
                n+=1; yield ('pair',(a,b))
    print('tagged exact pair candidates:',n,'singleton directions for triples:',len(data),flush=True)
    yield ('data',data)

def triple_test(Q,s,terms,R,J):
    for typ,record in candidates(Q,s):
        if typ=='pair':yield record
        else:data=record
    rng=random.Random(5842842);masks=[rng.getrandbits(len(Q.free)) for _ in range(64)]
    comp=lambda v:sum(((p&v).bit_count()%2)<<j for j,p in enumerate(masks))
    checked=0;seen=set()
    for (axis,x),targets in sorted(data.items()):
        free=[j for j in range(3) if j!=axis]
        As=sorted(set(1<<j for j in range(16))|{q[free[0]] for q in terms}|{(1<<j)|(1<<k) for j in range(16) for k in range(j+1,16)})
        colmat={a:[Q.project(rank1_with_slice(s,axis,x,a,1<<j)[1]) for j in range(16)] for a in As}
        pmat={a:[comp(v) for v in C] for a,C in colmat.items()}
        ctargets={t:comp(t) for t in targets}
        for p,a in enumerate(As):
            for b in As[p+1:]:
                c=system(pmat[a]+pmat[b]);checked+=1
                for t,f in targets.items():
                    ans=solve(c,ctargets[t])
                    if ans is None:continue
                    sol=solve(system(colmat[a]+colmat[b]),t)
                    if sol is None:continue
                    u=sol&65535;v=sol>>16
                    if not u or not v:continue
                    f1,A=rank1_with_slice(s,axis,x,a,u);f2,B=rank1_with_slice(s,axis,x,b,v)
                    extra=tuple(sorted([f,f1,f2]))
                    if extra in seen:continue
                    seen.add(extra)
                    assert not Q.target^Q.project(xor_words(rank1(*x,s) for x in extra))
                    print('certified mod4 extra',extra,'tested row pairs',checked,flush=True)
                    yield extra

def construct(extra,number):
    s,terms,T=get();R=residual(terms,s,T);J=list(jacobian(terms,s))
    h=solve(system(J),R^xor_words(rank1(*x,s) for x in extra));assert h is not None
    F=[[unpack(v) for v in row] for row in terms]
    F+= [[[2*v for v in unpack(a)],unpack(b),unpack(c)] for a,b,c in extra]
    for i in bits(h):F[i//48][i//16%3][i%16]+=2
    exact,target=full_tensors(F);assert len(exact)==4096 and all(not (a-b)%4 for a,b in zip(exact,target))
    write(f'km{len(F)}_candidate{number:03d}_mod4.json',{'terms':F,'extra':extra,'binary_factor_corrections':list(bits(h))})
    return F,target

def sparse_counts(F):
    d=[0]*4096
    for A,B,C in F:
        A=[(i,x) for i,x in enumerate(A) if x]
        B=[(j,y) for j,y in enumerate(B) if y]
        C=[(k,z) for k,z in enumerate(C) if z]
        for i,x in A:
            for j,y in B:
                b=256*i+16*j;q=x*y
                for k,z in C:d[b+k]+=q*z
    return d

def lift(F,T,number):
    n=len(F);base=f'km{n}_candidate{number:03d}'
    model=base+'_mod8_reduced_quadratic.json'
    if (home/model).exists():R=read(model)
    else:
        R=report(F)
        write(model,R)
    if R.get('linear_consequence_obstructed'):return None
    C=[int(x,16) for x in R['parameter_masks']];o=int(R['origin'],16)
    P=Poly(int(R['constant'],16),list(map(lambda x:int(x,16),R['linear'])),[list(map(lambda x:int(x,16),r)) for r in R['quadratic']],R['compressed_equations'])
    s,source,_=get();J0=[tuple(lowwords(f) for f in t) for t in F]
    A=int(os.getenv('KM_ALPHABET','2'));assert A in (2,3)
    ops=read(base+'_mod4.json').get('ops',[])
    J=list(jacobian(J0,s))
    rng=random.Random(151828)
    if len(C)<=16:yvals=range(1<<len(C))
    else:yvals=itertools.chain((0,), (rng.getrandbits(len(C)) for _ in range(5000)))
    # Exact alphabet test for mod4 point: signs of its only even-nonzero entries.
    found8=0; bounded8=0; exact_tests=0; max_kernel=0
    for yi,y in enumerate(yvals):
        if yi>=65536:break
        if P.value(y):continue
        found8+=1
        G=toggle(F,o^xor_words(C[i] for i in bits(y)));xs=[]
        for i,row in enumerate(G):
            for j,f in enumerate(row):
                for k,v in enumerate(f):
                    g=v%4
                    if g and (g==2 or A==3):xs.append(48*i+16*j+k)
                    f[k]=g if g!=3 else -1
        L=[J[i] for i in xs];h=solve(system(L),mod8_residual(G,T))
        if h is None:continue
        bounded8+=1
        K=kernel(L)
        max_kernel=max(max_kernel,len(K))
        if bounded8<=5: print('bounded mod8',y,'kernel',len(K),flush=True)
        for t in range(1<<min(5,len(K))):
            z=h^xor_words(K[i] for i in bits(t));H=add_digit(G,2,sum(1<<xs[i] for i in bits(z)))
            H=[[[v if v<4 else v-8 for v in f] for f in row] for row in H]
            assert all(-A<=v<=A for row in H for f in row for v in f)
            exact_tests+=1
            if sparse_counts(H)!=T:continue
            a,b=full_tensors(H)
            assert a==b
            if ops:
                from sparse_gauge import restore
                H=restore(H,ops)
                assert full_tensors(H)[0]==b
            assert [tuple(lowwords(f) for f in r) for r in H[:47]]==source
            assert all(not a*b*c for a,b,c in (tuple(lowwords(f) for f in r) for r in H[47:]))
            out={'terms':H,'nonzero':sum(bool(v) for row in H for f in row for v in f),'sparse_basis_operations':ops,'equations_exact':len(a),'anchored_seed':os.getenv('FMM_ANCHOR_NAME','Kauers–Moosbauer rank 47 mod2'),'parameter_point':y,'sign_change_mask':hex(z)}
            write(f'km{n}_integer_factors.json',out)
            lines=[]
            for row in H:
                vals=[1,1]
                for f in row:
                    pairs=[(i,x) for i,x in enumerate(f) if x]
                    vals += [len(pairs),*[v for pair in pairs for v in pair]]
                lines.append(' '.join(map(str,vals)))
            data=f'FMMQ1 4 4 4 {n}\n'+'\n'.join(lines)+'\n'
            (home/f'km{n}_integer_FMMQ1.txt.gz').write_bytes(gzip.compress(data.encode(),mtime=0))
            out.pop('terms');out['ascii_sha256']=hashlib.sha256(data.encode()).hexdigest();return out
    write(base+f'_bounded{A}_counts.json',{'parameter_dim':len(C),'unrestricted_mod8_count_in_pass':found8,'bounded_mod8_count_in_pass':bounded8,'alphabet':A,'complete_parameter_traversal':len(C)<=16,'max_sign_kernel':max_kernel,'full_integer_candidates_tested':exact_tests,'complete_sign_expansion':max_kernel<=5})
    return None

if __name__=='__main__':
    if len(sys.argv)>1 and sys.argv[1]=='prepare':
        prepare(home/'km47_seed.npz',home/'km47_two_slice_wide_results.txt',str(home/'km47_rankone_rescue_wide'))
    else:
        s,ts,T=get();R=residual(ts,s,T);J=list(jacobian(ts,s));Q=BinaryQuotient.build(J,4096,R)
        for i,extra in enumerate(triple_test(Q,s,ts,R,J),1):
            F,T=construct(extra,i)
            got=lift(F,T,i)
            if got:
                print('integer completion',got);break
            if len(sys.argv)>1 and i>=int(sys.argv[1]):break

"""Find short-support directions in the genuine 104D mixed quotient of the global fixed-W tangent."""
from binary312_A255_fixedW_global_binary_kernel_audit import *
from binary312_all_pair_segre import Linear
from pysat.card import CardEnc,EncType
import subprocess
def rel(C,n):
    X={};R=[]
    for i,c in enumerate(C):
        b=1<<i
        while c:
            j=c.bit_length()-1;q=X.get(j)
            if q is None:X[j]=(c,b);break
            c^=q[0];b^=q[1]
        else:R.append(b)
    return R
def par(Q,part=None):
    R=[]
    for z in Q:
        t=0
        for j,(u,v)in z.items():
            if part is None or (j<275)==(part==0):
                t|=(u|(v<<49))<<(112*j)
        R.append(t)
    return R
def work(opt):
    T=load_all()[0];assert exact(T)==target
    Q,sha=fetch('binary312_A255_fixedW_global_2_rankstats.txt.kernel')
    N=len(Q);raw=par(Q);E=rel(par(Q,0),N)+rel(par(Q,1),N)
    assert len(Linear(E).p)==199
    W=defaultdict(list)
    for i,t in enumerate(T):W[t[2]].append(i)
    modes=0;e0=len(Linear(E).p)
    D0=Quotient(raw);known=[]
    for W0,I in W.items():
        for i,j in product(I,I):
            if i==j or (i<275)==(j<275):continue
            u,v=T[j][0],T[i][1]
            D={i:[u,0],j:[0,v]}
            for k,(a,b)in D.items():
                p=(T[k][0]&-T[k][0])
                if a&p:D[k]=[a^T[k][0],b^T[k][1]]
            rem,k=D0.reduce(par([D])[0]);assert not rem
            E.append(k);known.append((i,j,k));modes+=1
    Z=Linear(E)
    assert all(not line(T,z)for z in Q)
    annih=[v for v in Z.null(N)]
    print('genuine mixed',N-len(Z.p),'removed standard cross tangent',len(Z.p)-e0,'gauge candidates',modes,flush=True)
    by=[[[0]*d for d in (49,63)]for _ in range(313)]
    for i,z in enumerate(Q):
        for j,v in z.items():
            for h,a in enumerate(v):
                for b in bits(a):by[j][h][b]|=1<<i
    forms=[list(Linear(v for row in J for v in row if v).p.values())for J in by]
    slots=[i for i,G in enumerate(forms)if G]
    n=N;X=[];C=[];sym={}
    def lit(bits0):
        nonlocal n
        if bits0.bit_count()==1:return bits0.bit_length()
        if bits0 not in sym:
            n+=1;sym[bits0]=n;X.append([i+1 for i in bits(bits0)]+[n])
        return sym[bits0]
    C.append([lit(z)for z in annih])
    tags={}
    for i in slots:
        n+=1;p=n;tags[i]=p
        for v in forms[i]:C.append([-lit(v),p])
    if opt.exact:
        quad={};eq=defaultdict(set)
        for i in slots:
            U,V=by[i]
            w=list(bits(T[i][2]))
            for a,x in enumerate(U):
                if not x:continue
                g=lit(x)
                for b,y in enumerate(V):
                    if not y:continue
                    h=lit(y)
                    if g==h:z=g
                    else:
                        q=(min(g,h),max(g,h))
                        z=quad.get(q)
                        if z is None:
                           n+=1;z=n;quad[q]=z
                           C.extend([[-z,g],[-z,h],[z,-g,-h]])
                    for c in w:k=(a*63+b)*63+c;eq[k].symmetric_difference_update((z,))
        c0=len(X);c1=len(C);dedup=set()
        for v in eq.values():
            if not v:continue
            k=tuple(sorted(v))
            if k in dedup:continue
            dedup.add(k)
            if len(k)==1:C.append([-k[0]])
            else:X.append(k)
        print('exact quadratics products',len(quad),'raw rows',len(eq),'unique pure xor',len(X)-c0,'linear zero gates',len(C)-c1,flush=True)
    card=CardEnc.atmost(lits=list(tags.values()),bound=opt.slots,top_id=n,encoding=EncType.seqcounter)
    n=max(n,card.nv);C.extend(card.clauses)
    if opt.fixed:
        for i in opt.fixed:
            if i in tags:C.append([-tags[i]])
    print('SAT at most',opt.slots,'eligible slots',len(slots),'variables',n,'clauses',len(C),'xors',len(X),flush=True)
    enc=['x-'+str(z[0])+' '+' '.join(str(x)for x in z[1:])+' 0\n'for z in X]
    fn=opt.output.with_suffix('.xcnf');S=opt.output.with_suffix('.solver.log');M=[];stat=None
    for m in range(opt.models):
        with fn.open('w')as f:
            print('p cnf',n,len(C)+len(X),file=f)
            for x in C:print(*x,0,file=f)
            f.writelines(enc)
        with S.open('w')as f:
            try:r=subprocess.run(['../astra-F/sat-local/cms/build/cryptominisat5','--verb','0','--maxtime',str(opt.limit),str(fn)],stdout=f,stderr=f,timeout=opt.limit+8)
            except subprocess.TimeoutExpired:r=None
        if r is None or r.returncode!=10:
            stat=False if r and r.returncode==20 else None
            print('stop',m,'status',r.returncode if r else None,flush=True);break
        V={int(x)for l in S.read_text().splitlines()if l.startswith('v ') for x in l.split()[1:]if int(x)>0}
        u=sum(1<<(i-1)for i in V if i<=N)
        assert not all((u&a).bit_count()%2==0 for a in annih)
        D={}
        for i in bits(u):D=mergeD(D,Q[i])
        assert len(D)<=opt.slots and not line(T,D)
        q=tail(T,D);assert not opt.exact or not q;log=dict(point=hex(u),slots=sorted(D),quad_nonzero=q.bit_count(),exact=not q)
        print(m,log,flush=True)
        M.append(log)
        if not q:
            Z0=list(T)
            for i,(a,b)in D.items():
                p,g,w=T[i];Z0[i]=(p^a,g^b,w)
            assert exact(Z0)==target
            R=reduce(Z0);ans=pair_drop(Z0)
            log.update(new_states=Z0,after_reduce=len(R),pair_drop=ans is not None)
            if len(R)<313 or ans:
                if ans:R=ans[-1]
                assert exact(R)==target
                log.update(new_rank=len(R),witness=sorted(R));print('verified rank',len(R),flush=True)
                break
        if opt.unique_support:
            C.append([-tags[i]for i in D])
        else:C.append([-i if i in V else i for i in range(1,N+1)])
    opt.output.write_text(json.dumps(dict(lattice_sha=sha,slots=opt.slots,active_slots=len(slots),genuine_mixed=N-len(Z.p),exact_quadratics=opt.exact,standard_cross_rebase_rank=len(Z.p)-e0,models=M,exhausted=stat is False),indent=2))
if __name__=='__main__':
    P=argparse.ArgumentParser()
    P.add_argument('output',type=Path);P.add_argument('--slots',type=int,required=True);P.add_argument('--models',type=int,default=5)
    P.add_argument('--limit',type=int,default=30);P.add_argument('--fixed',type=int,nargs='*',default=[]);P.add_argument('--unique-support',action='store_true');P.add_argument('--exact',action='store_true')
    work(P.parse_args())

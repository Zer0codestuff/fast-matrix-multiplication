#!/usr/bin/env python3
"""A single affine mod4 correction must make ALL three exterior pencils low rank."""
from pair49_shrink import *
from local_outer_joint_mod4 import affine
sys.path.insert(0,str(P))
from residual_sat import CNF
from itertools import product

def bound_data(S,R,J,budget):
    U=affine(S,R,J)
    if U is None:return
    IX=set(bits(J));rr,T,D,F,E1=U;V=[]
    for m in range(3):
        a,b=(m+1)%3,(m+2)%3;d=16-rr[m]
        def mat(a0,b0):return sum(b0<<(rr[b]*j) for j in bits(a0))
        L=system_cols(xor_words(mat(T[i][a],T[i][b]) for i in IX if T[i][m]>>k&1) for k in range(rr[m]))
        assert len(L)==rr[m]
        piv=sorted(L,reverse=True)
        def reduce(x):
            for j in piv:
                if x>>j&1:x^=L[j]
            return x
        M=[]
        for k in range(rr[m],16):
            p=[]
            for j,l in product(range(rr[a]),range(rr[b])):
                Q=[0]*3;Q[a]=j;Q[b]=l;Q[m]=k
                p.append((Q[0]*16+Q[1])*16+Q[2])
            M.append(tuple(p))
        def unpack(x):
            return tuple(reduce(sum(((x>>h)&1)<<i for i,h in enumerate(L))) for L in M)
        F0=unpack(F);D0=[unpack(x) for x in D]
        E={}
        for x in [*F0,*(u for s in D0 for u in s)]:
            k=0
            while x:
                j=x.bit_length()-1
                if j not in E:E[j]=(x,1<<len(E));break
                y,z=E[j];x^=y;k^=z
        e=len(E)
        def coords(x):
            u=0
            while x:
                j=x.bit_length()-1;y,z=E[j];x^=y;u^=z
            return u
        # Apply the same injective row-coordinate map to every affine matrix
        # in this mode. This cannot affect its rank.
        pack=lambda t:sum(coords(x)<<(e*i) for i,x in enumerate(t))
        V.append((m,d,e,budget-rr[m],pack(F0),list(map(pack,D0))))
    k=sum(d*e for m,d,e,q,f,h in V);all0=[0]*len(D);rhs=0;sh=0;cnt=0
    for m,d,e,q,f,h in V:
        cnt+=len(system_cols(h))
        rhs|=f<<sh
        for i,v in enumerate(h):all0[i]|=v<<sh
        sh+=d*e
    assert sh==k
    Y=sorted(system_cols(all0).values());delta=cnt-len(Y);assert delta>=0
    return V,Y,rhs,delta

def cnf_data(data,native):
    V,D,F,delta=data;Q=CNF(native=native)
    c=[Q.new() for x in D];sh=0;aux=[]
    for m,d,e,q,_,_ in V:
        A=[[Q.new() for k in range(q)] for i in range(d)]
        B=[[Q.new() for j in range(e)] for k in range(q)]
        aux.append([A,B])
        for i,j in product(range(d),range(e)):
            h=sh+i*e+j
            W=[u for u,v in zip(c,D) if v>>h&1]
            W+=[Q.AND(A[i][k],B[k][j]) for k in range(q)]
            Q.assert_parity(W,bool(F>>h&1))
        sh+=d*e
    return Q,c,aux

def eval_solution(vs,c,data):
    V,D,F,delta=data
    H0=F^xor_words(v for t,v in zip(c,D) if t in vs);sh=0;R=[]
    for m,d,e,q,_,_ in V:
        out=[(H0>>(sh+e*i))&((1<<e)-1) for i in range(d)]
        r=len(system_cols(out));assert r<=q,(m,r,q);R.append(r);sh+=d*e
    return R

def solve_data(key,data,secs,keep):
    V,D,F,delta=data
    Q,c,aux=cnf_data(data,True)
    p=H/f'joint_three_{key}.xcnf.tmp'
    L=[' '.join(map(str,row+[0])) for row in Q.clauses]
    L+=['x'+' '.join(map(str,([R[0] if b else -R[0]]+R[1:]+[0]))) for R,b in Q.xors]
    p.write_text(f'p cnf {Q.n} {len(L)}'+chr(10)+chr(10).join(L)+chr(10))
    bs=[p for p in (H.parent.parent/'sat-local/cms/build').rglob('cryptominisat5') if p.is_file()]
    assert len(bs)==1
    try:
        g=subprocess.run([str(bs[0]),'--verb=0','--threads=1','--maxtime='+str(secs),str(p)],encoding='utf-8',capture_output=True,timeout=secs+20)
        R=g.stdout+g.stderr
    except subprocess.TimeoutExpired as e:
        R=(e.stdout or b'').decode() if not isinstance(e.stdout,str) else e.stdout
    a=True if 's SATISFIABLE' in R else False if 's UNSATISFIABLE' in R else None
    chk=None
    if a:
        vs={int(x) for l in R.splitlines() if l.startswith('v ') for x in l.split()[1:] if int(x)>0}
        chk=eval_solution(vs,c,data)
    if keep or a is False:
        p.replace(p.with_suffix(''));p.with_suffix('.log').write_text(R)
    else:p.unlink()
    return a,chk,(Q.n,len(Q.clauses),len(Q.xors))

def main(args):
    F=H/args.file
    J=json.loads(F.read_text())['not_blocked']
    if args.isotopes:
        from local_outer_mod4_obstruction import orbits
        W,_=orbits(J,args.name)
    else:W=[(j,(j,)) for j in J]
    if args.sample:W=Random(args.seed).sample(W,min(args.sample,len(W)))
    S=read(args.name);R=residual(S,shape,goal)
    room=H/f'joint_three_{args.name}_{args.budget}_{args.sample}_{args.seed}.jsonl';done={}
    if room.exists():
        for l in room.read_text().splitlines():
            try:u=json.loads(l)
            except json.JSONDecodeError:continue
            done[u['mask']]=u
    t=time.monotonic();ct=Counter()
    for j,O in W:
        if j in done:continue
        X=bound_data(S,R,j,args.budget)
        assert X is not None, 'expected exterior-two survivors only'
        V,D,F0,delta=X
        if not delta and not args.zero:
            a,chk,stats=None,None,None
        else:a,chk,stats=solve_data(f'{args.name}_{args.budget}_{j}',X,args.seconds,args.keep)
        u={'mask':j,'orbit':O,'rank_coupling':delta,'shared_affine_dim':len(D),'coordinates':[(d,e,q) for m,d,e,q,f,h in V],'solution':a,'witness_rank':chk,'encoding':stats}
        with room.open('a') as f:print(json.dumps(u,separators=(',',':')),file=f,flush=True)
        ct['uncoupled' if not delta else 'coupled']+=len(O)
        ct[str(a)]+=len(O)
        print(j,len(O),delta,len(D),u['coordinates'],a,chk,dict(ct),round(time.monotonic()-t,1),flush=True)

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('file');a.add_argument('--name',default='AT47');a.add_argument('--budget',type=int,default=10)
    a.add_argument('--sample',type=int,default=0);a.add_argument('--seed',type=int,default=202619)
    a.add_argument('--seconds',type=int,default=20);a.add_argument('--isotopes',action='store_true');a.add_argument('--zero',action='store_true');a.add_argument('--keep',action='store_true')
    main(a.parse_args())

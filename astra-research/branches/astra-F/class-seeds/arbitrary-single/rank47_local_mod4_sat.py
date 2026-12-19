#!/usr/bin/env python3
"""Actual ambient modulo-four completion, with old low bits fixed and high bits free."""
from pair49_shrink import *
from local_outer_mod4_obstruction import basis2,apply
from itertools import product
sys.path.insert(0,str(P))
from residual_sat import CNF
from random import Random

def goal4(U=None):
    columns=[[(1<<i) for i in range(16)] for _ in range(3)] if U is None else U
    x=[0]*4096
    for i,j,k in product(range(4),repeat=3):
        a,b,c=i*4+j,j*4+k,k*4+i
        for p,q,r in product(bits(columns[0][a]),bits(columns[1][b]),bits(columns[2][c])):
            q0=(p*16+q)*16+r;x[q0]=(x[q0]+1)&3
    return x

def verify(AA,goal):
    X=[0]*4096
    for a,b,c in AA:
        for i,j,k in product((i for i in range(16) if a[i]),(i for i in range(16) if b[i]),(i for i in range(16) if c[i])):
            p=(i*16+j)*16+k;X[p]=(X[p]+a[i]*b[j]*c[k])&3
    return X==goal

def inverse4(U):
    A=[[(U[j]>>i)&1 for j in range(16)]+[int(i==j) for j in range(16)] for i in range(16)]
    for j in range(16):
        k=next(k for k in range(j,16) if A[k][j]&1)
        A[j],A[k]=A[k],A[j];v=A[j][j];A[j]=[(v*x)&3 for x in A[j]]
        for k in range(16):
            if k!=j and A[k][j]:
                v=A[k][j];A[k]=[(x-v*y)&3 for x,y in zip(A[k],A[j])]
    assert all(A[i][j]==(i==j) for i,j in product(range(16),repeat=2))
    return [v[16:] for v in A]

def iso4(U,t):
    return [sum(t[j] for j in range(16) if U[j]>>i&1)&3 for i in range(16)]

def encode(S,removed,rank,plant=None,disjoint=True):
    stay=[i for i in range(len(S)) if i not in removed];Z=[]
    R,U=zip(*(basis2([S[i][m] for i in sorted(removed)]) for m in range(3)))
    Old=[tuple(apply(U[m],t[m]) for m in range(3)) for t in S]
    goal=goal4(U)
    C=CNF(native=True);X=[];Y=[]
    for i in stay:
        X.append([[bool(Old[i][m]>>j&1) for j in range(16)] for m in range(3)])
        Y.append([[C.new() for j in range(16)] for m in range(3)])
    for i in range(rank):
        X.append([[C.new() if j<R[m] else False for j in range(16)] for m in range(3)])
        Y.append([[C.new() for j in range(16)] for m in range(3)])
    for x in X[len(stay):]:
      for w in x:C.add(*w)
      if disjoint:
       for j in removed:C.add(*[C.NEG(v) if Old[j][m]>>i&1 else v for m,row in enumerate(x) for i,v in enumerate(row)])
    if plant is not None:
        for i,t in enumerate(plant):
            for m in range(3):
                for j,v in enumerate(iso4(U[m],t[m])):
                    C.add(X[i][m][j] if v&1 else C.NEG(X[i][m][j]))
                    C.add(Y[i][m][j] if v&2 else C.NEG(Y[i][m][j]))
    for i,j,k in product(range(16),repeat=3):
        h=(i*16+j)*16+k
        fixed=0;high=[];lo=[];pos=(i,j,k)
        for t,y in zip(X,Y):
            a,b,c=(t[m][z] for m,z in enumerate(pos))
            p=C.AND(C.AND(a,b),c)
            if p is True:fixed+=1
            elif p is not False:lo.append(p)
            h0,h1,h2=(y[m][z] for m,z in enumerate(pos))
            high+=[C.AND(C.AND(b,c),h0),C.AND(C.AND(a,c),h1),C.AND(C.AND(a,b),h2)]
        carry=bool(fixed&2);bit=bool(fixed&1)
        for q in lo:
            carry=C.XOR(carry,C.AND(bit,q));bit=C.XOR(bit,q)
        C.assert_parity([bit],bool(goal[h]&1))
        C.assert_parity([carry,*high],bool(goal[h]&2))
    return C,X,Y,U,R,goal

def run(args):
    control=args.control
    if control:
        F=json.loads((H/'strassen_nested_seed49_5081.json').read_text())[0]
        S=F['terms_mod2'];zz=F['factors_Z']
        assert verify(zz,goal4())
        mask0=lambda t:tuple(sum((v&1)<<j for j,v in enumerate(y)) for y in t)
        P={mask0(t):t for t in zz}
        assert len(P)==len(S) and set(P)==set(map(tuple,S))
        removed={0,1,6,9,12,17,28,37,48}
        rank=len(removed);name='control_nested49'
        I=[i for i in range(len(S)) if i not in removed]+sorted(removed)
        plant=[P[tuple(S[i])] for i in I]
    else:
        S=read(args.name);removed=set(bits(args.mask));assert len(removed)==args.radius
        rank=args.radius+1;plant=None;name=f'{args.name}_n{args.radius}_{args.mask}'
    C,X,Y,U,R,goal=encode(S,removed,rank,plant,not control)
    print('encoding',name,R,C.n,len(C.clauses),len(C.xors),flush=True)
    file=H/f'rank47_local_mod4_{name}'
    L=[' '.join(map(str,row+[0])) for row in C.clauses]
    L+=['x'+' '.join(map(str,([R[0] if b else -R[0]]+R[1:]+[0]))) for R,b in C.xors]
    f=file.with_suffix('.xcnf');f.write_text(f'p cnf {C.n} {len(L)}'+chr(10)+chr(10).join(L)+chr(10))
    bs=[p for p in (H.parent.parent/'sat-local/cms/build').rglob('cryptominisat5') if p.is_file()]
    assert len(bs)==1
    try:
        g=subprocess.run([str(bs[0]),'--verb=0','--threads=1','--maxtime='+str(args.seconds),str(f)],encoding='utf-8',capture_output=True,timeout=args.seconds+20)
        R0=g.stdout+g.stderr
    except subprocess.TimeoutExpired as e:
        R0=(e.stdout or b'').decode() if not isinstance(e.stdout,str) else e.stdout
    file.with_suffix('.solver.log').write_text(R0)
    ans=True if 's SATISFIABLE' in R0 else False if 's UNSATISFIABLE' in R0 else None
    sol=None
    if ans:
        V={int(x) for l in R0.splitlines() if l.startswith('v ') for x in l.split()[1:] if int(x)>0}
        def fetch(q):return int(q is True) if type(q) is bool else int(q in V if q>0 else -q not in V)
        w=[[[fetch(a)+2*fetch(b) for a,b in zip(u,v)] for u,v in zip(x,y)] for x,y in zip(X,Y)]
        assert verify(w,goal)
        UU=[inverse4(q) for q in U]
        sol=[[[sum(a*b for a,b in zip(row,t[m]))&3 for row in UU[m]] for m in range(3)] for t in w]
        assert verify(sol,goal4())
    file.with_suffix('.json').write_text(json.dumps({'control':control,'case':name,'result':ans,'terms_mod4':sol},separators=(',',':'))+chr(10))
    print('result',name,ans,flush=True)
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--control',action='store_true');a.add_argument('--name',default='C3')
    a.add_argument('--mask',type=int);a.add_argument('--radius',type=int,default=9);a.add_argument('--seconds',type=int,default=180)
    run(a.parse_args())

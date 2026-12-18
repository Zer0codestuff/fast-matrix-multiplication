"""Small symbolic circuit search: any rational vertex, arbitrary one-arc precomputes."""
import itertools,json,sys,time
from pathlib import Path
from fractions import Fraction as F
from e12_cube_steiner import targets
sys.path.insert(0,str(Path('_deps').resolve()))
import z3

N=12
def vec(y):
    V=[0]*N
    for j,u in enumerate(y):
        if u:V[4*j+abs(u)-1]=1 if u>0 else -1
    return tuple(V)

def run(H=6,seconds=75,integral=False,cases='all'):
    Z=[vec(t) for t in targets(0)];r=len(Z);n=H+r
    int_or_real=z3.Int if integral else z3.Real
    D=[[int_or_real(f'x_{i}_{k}') for k in range(N)] for i in range(H)]+[[z3.RealVal(a) for a in v] for v in Z]
    D0=[[0]*N for _ in range(H)]+Z
    DEP=[z3.Int(f'd_{i}') for i in range(n)]
    S=z3.Solver();S.set(timeout=seconds*1000)
    S.add(*(z3.And(a>=1,a<=n) for a in DEP))
    S.add(*(DEP[i]<DEP[i+1] for i in range(H-1)))
    def target(i):return i>=H
    Zt={};ns=[]
    for i in range(H):
        S.add(z3.Or(*[z3.And(D[i][j]>0,*[a==0 for a in D[i][:j]]) for j in range(N)]))
        if integral:S.add(*(z3.And(u>=-2,u<=2) for u in D[i]))
    for i in range(n):
        X=D[i];A=[];K=[]
        def opt(desc,children,eq):
            k=z3.Bool(f'pick_{i}_{len(A)}');A.append(k);K.append(desc)
            S.add(z3.Implies(k,z3.And(DEP[i]>=len(children),*(DEP[i]>DEP[j] for j in children),*eq)))
        if not target(i):
            for h in range(3):opt(('free',h),(),[X[4*h+a]==0 for a in range(4)])
        P=list(range(i)) + list(range(H,n)) if not target(i) else [j for j in range(n) if j!=i]
        for j in P:
            if target(i) and target(j):continue
            for b in (-1,1):
                for h in range(3):
                    opt(('arc',j,b,h),(j,),[X[a]==b*D[j][a] for a in range(N) if a//4!=h])
        if cases!='arc':
            for j,k in itertools.combinations(P,2):
                if target(i) and target(j) and target(k):continue
                for a,b in itertools.product((-1,1),repeat=2):
                    opt(('sum',j,k,a,b),(j,k),[q==a*u+b*v for q,u,v in zip(X,D[j],D[k],strict=True)])
        S.add(z3.Or(*A));ns.append(len(A));Zt[i]=list(zip(A,K))
    print('helpers',H,'gates',sum(ns),'integral',integral,'cases',cases,flush=True)
    t0=time.monotonic();state=S.check()
    out=dict(helpers=H,variables=H*N,gate_choices=sum(ns),integral=integral,cases=cases,status=str(state),elapsed=time.monotonic()-t0)
    if state==z3.sat:
        M=S.model()
        def f(q):
            a=M.eval(q,model_completion=True)
            return F(a.numerator_as_long(),a.denominator_as_long()) if hasattr(a,'numerator_as_long') else F(a.as_long())
        X=[[f(q) for q in x] for x in D];order=sorted(range(n),key=lambda j:M.eval(DEP[j]).as_long());assert len(order)==n
        check=set();steps=[];cost=0
        for i in order:
            ways=[desc for k,desc in Zt[i] if z3.is_true(M.eval(k,model_completion=True))]
            assert ways
            op,*args=ways[0]
            if op=='free':
                h,=args;assert all(not X[i][k] for k in range(4*h,4*h+4))
            elif op=='arc':
                j,s,h=args;assert j in check and all(X[i][k]==s*X[j][k] for k in range(N) if k//4!=h)
            else:
                j,k,a,b=args;assert {j,k}<=check and X[i]==[a*x+b*y for x,y in zip(X[j],X[k],strict=True)]
            check.add(i);cost+=1;steps.append(dict(node=i,signal=list(map(str,X[i])),op=op,args=args))
        out.update(paid_gates=cost,verified_program=steps)
    print({k:v for k,v in out.items() if k!='verified_program'},flush=True)
    Path(f'E12-CUBE-SYMBOLIC-SMT-{H}-{int(integral)}-{cases}.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 6,int(sys.argv[2]) if len(sys.argv)>2 else 75,'--integer' in sys.argv,'arc' if '--arc-only' in sys.argv else 'all')

"""Exact F2 decomp SAT of the twelve-product nonpeelable core of A255's communication packet."""
from binary312_small_rank_packets_complete6_replay import *
import subprocess
class CNF:
    def __init__(self):self.n=0;self.cl=[];self.xor=[]
    def new(self):self.n+=1;return self.n
    def add(self,*a):self.cl.append(list(a))
    def and_(self,a,b):
        g=self.new();self.add(-g,a);self.add(-g,b);self.add(g,-a,-b);return g
    def same(self,a,b):
        g=self.new();self.add(a,b,g);self.add(-a,-b,g);self.add(-a,b,-g);self.add(a,-b,-g);return g
    def ord(self,AA,BB):
        c=None
        for a,b in zip(AA,BB):
           self.add(-a,b)if c is None else self.add(-c,-a,b)
           z=self.same(a,b)
           c=z if c is None else self.and_(c,z)
    def write(self,p):
        with p.open('w')as f:
            print('p cnf',self.n,len(self.cl)+len(self.xor),file=f)
            for c in self.cl:print(*c,0,file=f)
            for z,r in self.xor:print('x'+str(z[0] if r else -z[0]),*z[1:],0,file=f)
def run(opt):
    A=load_all()[0];assert exact(A)==target
    U=[22,39,125,128,140,142,167,172,178,187,188,235,239,250,252,268]
    P=[A[i]for i in U];Q,n,_=peel(P);dim,V,R=compress(Q);T=exact(V)
    slots=[U[i]for i,t in enumerate(P)if t in Q]
    assert len(slots)==12 and n==4
    M=CNF();X=[[ [M.new() for k in range(d)] for d in dim]for _ in range(opt.rank)]
    for i in range(len(X)-1):
        M.ord(list(chain.from_iterable(X[i])),list(chain.from_iterable(X[i+1])))
    def vv(t):return [z>>i&1 for z,d in zip(t,dim)for i in range(d)]
    PL=sorted(V,key=vv)
    if opt.planted:
        assert len(PL)==opt.rank
        for t,k in zip(PL,X):
            for q,v in zip(vv(t),chain.from_iterable(k)):M.add(v if q else -v)
    ABS=[[[M.and_(a,b)for b in v]for a in u]for u,v,w in X]
    for i,j,k in product(*map(range,dim)):
        F=[M.and_(B[i][j],t[2][k])for B,t in zip(ABS,X)]
        M.xor.append((F,int((i,j,k)in T)))
    fn=opt.output.with_suffix('.xcnf');M.write(fn)
    print('shape',dim,'k',opt.rank,'original',len(T),'vars',M.n,'clauses',len(M.cl),'xors',len(M.xor),'planted',opt.planted,flush=True)
    sl=opt.output.with_suffix('.solver.log');r=None
    with sl.open('w')as f:
        try:
            q=subprocess.run(['../astra-F/sat-local/cms/build/cryptominisat5','--verb','0','--maxtime',str(opt.limit),str(fn)],stdout=f,stderr=f,timeout=opt.limit+8)
            r=True if q.returncode==10 else False if q.returncode==20 else None
        except subprocess.TimeoutExpired:pass
    O=dict(packet_slots=U,peeled_slots=[j for j in U if j not in slots],core_slots=slots,dim=dim,upper=opt.rank,planted=opt.planted,result=r)
    if r:
        m={int(x)for l in sl.read_text().splitlines()if l.startswith('v ')for x in l.split()[1:]if int(x)>0}
        Y=[tuple(sum((v in m)<<i for i,v in enumerate(t))for t in y)for y in X]
        assert exact(Y)==T
        if opt.planted:assert Y==PL
        else:
            B=reduce([t for i,t in enumerate(A) if i not in slots]+expand(Y,R))
            assert exact(B)==target and len(B)<313
            print('VERIFIED BINARY rank',len(B),flush=True);O.update(new_rank=len(B),scheme=sorted(B),replacement=Y)
    print({k:v for k,v in O.items()if k not in ('scheme','replacement')},flush=True)
    opt.output.write_text(json.dumps(O,indent=2))
if __name__=='__main__':
    from itertools import chain
    P=argparse.ArgumentParser()
    P.add_argument('output',type=Path);P.add_argument('--rank',type=int,default=11);P.add_argument('--planted',action='store_true');P.add_argument('--limit',type=int,default=180);run(P.parse_args())

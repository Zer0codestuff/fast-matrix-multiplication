#!/usr/bin/env python3
'''Exact binary search in the 13-fixed projected triples cell of the hard-five release.'''
from residual_sat import CNF,Cadical195
from residual_structure import xor_words
from itertools import product
import argparse,json,subprocess,time
from pathlib import Path
D=Path(__file__).resolve().parent

def main(args):
    n='4x4x4_48_201';J=json.loads((D/(n+'_release5_core13_screen.json')).read_text());Q=J['tensor'];F=J['configurations'][args.cell]
    plant=F['seed22_in_rebase'] if args.plant else None
    X0=F['seed22_in_rebase'][:13];assert sorted(tuple(v>>5 for v in x) for x in X0)==sorted(tuple(t) for t in F['core_triples'])
    N=22 if plant else 21
    C=CNF(native=not plant);X=[]
    for i in range(N):
        x=[[C.new() if i>=13 or j<5 else bool(X0[i][k]>>j&1) for j in range(11)] for k in range(3)];X.append(x)
        for p in x:C.add(*p)
    def chain_or(L):
        y=False
        for x in L:y=C.OR(x,y)
        return y
    Z=[[C.NEG(chain_or(f[5:])) for f in t] for t in X[13:]]
    if not args.cancel_core:
        for p in Z:C.add(*p)
        for i in range(3):C.add(*(C.AND(t[i],C.AND(C.NEG(t[(i+1)%3]),C.NEG(t[(i+2)%3]))) for t in Z))
    for i in range(13,N-1):
        if plant:break
        eq=True
        for a,b in reversed(list(zip(X[i][0],X[i+1][0]))):
            C.add(C.NEG(eq),C.NEG(a),b);eq=C.AND(eq,C.NEG(C.XOR(a,b)))
    if plant:
        for T,t in zip(X,plant):
            for i,f in enumerate(T):
                for j,v in enumerate(f):C.add(v if t[i]>>j&1 else C.NEG(v))
    AB=[[[C.AND(a[i],b[j]) for j in range(11)] for i in range(11)] for a,b,c in X]
    for i,j,k in product(range(11),repeat=3):
        C.assert_parity([C.AND(m[i][j],x[2][k]) for m,x in zip(AB,X)],bool(Q[(i*11+j)*11+k]))
    p=D/f'residual_release5_core13_cell{args.cell}_{"plant" if plant else "cancel" if args.cancel_core else "tight"}'
    print('cell',args.cell,'target rank',N,'vars',C.n,'clauses',len(C.clauses),'xors',len(C.xors),flush=True)
    start=time.monotonic()
    if plant:
        S=Cadical195(bootstrap_with=C.clauses);r=S.solve();V={v for v in S.get_model() if v>0} if r else set()
        assert r
    else:
        B=[p for p in (D.parent/'sat-local/cms/build').rglob('cryptominisat5') if p.is_file()];assert len(B)==1
        L=[' '.join(map(str,row+[0])) for row in C.clauses]+['x'+' '.join(map(str,([R[0] if b else -R[0]]+R[1:]+[0]))) for R,b in C.xors]
        f=p.with_suffix('.xcnf');f.write_text('p cnf %s %s\n'%(C.n,len(L))+'\n'.join(L)+'\n')
        R=subprocess.run([str(B[0]),'--verb=0','--threads=1','--maxtime='+str(args.seconds),str(f)],capture_output=True,text=True,timeout=args.seconds+60)
        p.with_suffix('.solver.log').write_text(R.stdout+R.stderr)
        r=True if 's SATISFIABLE' in R.stdout else False if 's UNSATISFIABLE' in R.stdout else None
        V={int(v) for l in R.stdout.splitlines() if l.startswith('v ') for v in l.split()[1:] if int(v)>0} if r else set()
    Y=None
    if r:
        V0={i:i in V for i in range(1,C.n+1)}
        Y=[tuple(sum(C.val(v,V0)<<j for j,v in enumerate(f)) for f in row) for row in X]
        assert all(all(x) for x in Y)
        assert [xor_words((a>>i&1)*(b>>j&1)*(c>>k&1) for a,b,c in Y) for i,j,k in product(range(11),repeat=3)]==Q
        if plant:assert Y==[tuple(x) for x in plant]
        print('VERIFIED compressed rank',N,'factors',Y,flush=True)
    p.with_suffix('.json').write_text(json.dumps({'cell':args.cell,'rank':N,'plant':bool(plant),'result':r,'factors':Y,'elapsed':time.monotonic()-start},separators=(',',':'))+'\n')
    print('result',r,'elapsed',round(time.monotonic()-start,1),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('cell',type=int);p.add_argument('--seconds',type=int,default=300);p.add_argument('--plant',action='store_true');p.add_argument('--cancel-core',action='store_true');main(p.parse_args())

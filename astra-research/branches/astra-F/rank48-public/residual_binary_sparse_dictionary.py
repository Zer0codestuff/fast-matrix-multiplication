#!/usr/bin/env python3
"""Pool rank-one directions from verified schemes; exact binary minimum-support queries."""
from residual_rank17_population_lift import decode,D,make_terms
from residual_binary_rank_lift import evaluate as ev
from residual_sat import CNF
from collections import Counter
import itertools,json,sys,random,subprocess
from pathlib import Path
import numpy as np
def pop(name):
    R=json.loads((D/(name+'_residual_8cube.json')).read_text());Q=[x%2 for x in R['residual']]
    S=set()
    for f in ('residual_binary_flip_population_201.log','residual_binary_flip_201.log'):
        for s,C in decode(D/f):S.add(tuple(sorted(C)))
    for m in range(3):
        q=D/f'residual_greedy_binary_upper_201_mode{m}.log'
        for s,C in decode(q):
            R0=[]
            for row in C:
                t=[0,0,0]
                for i,x in zip(((m+1)%3,(m+2)%3,m),row):t[i]=x
                R0.append(tuple(t))
            if len(R0)<=19:S.add(tuple(sorted(R0)))
    for X in S:assert [x%2 for x in ev(make_terms(X))]==Q
    return Q,sorted(S,key=lambda t:(len(t),t))
def tab(Q,X):
    K=sorted(set(itertools.chain(*X)));U={v:i for i,v in enumerate(K)}
    M=[]
    for T in X:
        w=0
        for t in T:w^=1<<U[t]
        M.append(w)
    return K,U,M
def tri(Q,K,M,path):
    best=999;H=None;P=set(M)
    def out(a,why):
        A=[t for i,t in enumerate(K) if a>>i&1]
        assert [x%2 for x in ev(make_terms(A))]==Q
        if len(A)<17:
            O={'rank':len(A),'masks':A,'reason':why}
            path.write_text(json.dumps(O,separators=(',',':'))+'\n')
        print('exact combination rank',len(A),why,flush=True)
    for i,a in enumerate(M):
        for j,b in enumerate(M[:i]):
            u=a^b
            for k,c in enumerate(M[:j]):
                y=u^c;n=y.bit_count()
                if n<best:
                    best=n;H=y;out(y,(i,j,k))
    return best
def xcnf(Q,K,M,p,r,secs):
    C=CNF(native=True);X=[C.new() for t in K]
    A=[[] for i in range(512)]
    for s,(a,b,c) in zip(X,K):
        for i,j,k in itertools.product(range(8),repeat=3):
            if a>>i&1 and b>>j&1 and c>>k&1:A[64*i+8*j+k].append(s)
    for x,z in zip(A,Q):C.assert_parity(x,z)
    C.add(C.NEG(C.tally(X,r+1)))
    lines=[' '.join(map(str,row+[0])) for row in C.clauses]
    lines+=['x'+' '.join(map(str,([R[0] if b else -R[0]]+R[1:]+[0]))) for R,b in C.xors]
    f=p.with_suffix('.xcnf');f.write_text('p cnf %s %s\n'%(C.n,len(lines))+'\n'.join(lines)+'\n')
    print('dictionary SAT',len(K),'columns',C.n,'gates',len(C.xors),'parities',len(C.clauses),'ordinary clauses',flush=True)
    B=[q for q in (D.parent/'sat-local/cms/build').rglob('cryptominisat5') if q.is_file()];assert len(B)==1
    R=subprocess.run([str(B[0]),'--verb=0','--threads=1','--maxtime='+str(secs),str(f)],capture_output=True,text=True,timeout=secs+90)
    (D/(p.name+'_cms_stdout.log')).write_text(R.stdout+R.stderr)
    print('result',R.stdout[:90],R.returncode,flush=True)
    if 's SATISFIABLE' in R.stdout:
        U={int(v) for l in R.stdout.splitlines() if l.startswith('v ') for v in l.split()[1:] if int(v)>0}
        V=[t for i,t in zip(X,K) if i in U]
        assert len(V)<=r and [x%2 for x in ev(make_terms(V))]==Q
        print('VERIFIED binary rank',len(V),'from sparse dictionary',flush=True)
        p.with_suffix('.json').write_text(json.dumps({'rank':len(V),'masks':V,'reason':'verified CMS selection in pooled dictionary'},separators=(',',':'))+'\n')
def main(name,r,secs):
    Q,X=pop(name);K,U,M=tab(Q,X)
    print('pool sizes',len(X),Counter(map(len,X)),'rank1 directions',len(K),flush=True)
    path=D/(name+'_residual_rank16_binary_verified_pool_dictionary')
    best=tri(Q,K,M,path.with_suffix('.json'))
    print('all affine triple combinations exact minimum (within trial class)',best,flush=True)
    if best>r:xcnf(Q,K,M,path,r,secs)
if __name__=='__main__':main(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))

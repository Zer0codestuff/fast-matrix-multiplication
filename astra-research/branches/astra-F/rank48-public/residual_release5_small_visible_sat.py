#!/usr/bin/env python3
"""Static exact no-five-projection cuts for the hard-five exterior C pencil."""
from pathlib import Path
from itertools import product,combinations
from residual_sat import CNF,Cadical195,system
from residual_release5_general_projection_cegis import policies
from residual_structure import rank,xor_words
from shutil import copyfileobj
import pysolvers
import sys,json,time,gzip
D=Path(__file__).resolve().parent
N='4x4x4_48_201'

def main(m,limit,profile='any'):
    assert profile in ('any','singleton','wide')
    tag='' if profile=='any' else '_'+profile
    J=json.loads((D/(N+'_release5_hard_embedding.json')).read_text());A=J['outer_factors']
    C=CNF();X=[[[C.new() for k in range(d)] for d in (11,11,3)] for i in range(m)]
    def fold(f,x,v=False):
        for u in x:v=f(v,u)
        return v
    def parity(x):return fold(C.XOR,x)
    def OR(x):return fold(C.OR,x)
    for T in X:
        for v in T:C.add(*v)
    for i,j in combinations(range(m),2):
        C.add(OR(C.XOR(a,b) for k in (0,1) for a,b in zip(X[i][k],X[j][k])))
    for i in range(m-1):
        eq=True
        for a,b in reversed(list(zip(sum(X[i],[]),sum(X[i+1],[])))):
            C.add(C.NEG(eq),C.NEG(a),b);eq=C.AND(eq,C.NEG(C.XOR(a,b)))
        C.add(C.NEG(eq))
    for i,j,k in product(range(11),range(11),range(3)):
        bit=sum((a>>i&1)*(b>>j&1)*(c>>(8+k)&1) for a,b,c in A)%2
        C.assert_parity([C.AND(C.AND(a[i],b[j]),c[k]) for a,b,c in X],bool(bit))
    # Exact row/column-span tests for contractions where the support count meets the matrix rank.
    for q in range(1,8):
        rows=[xor_words(b for a,b,c in A if a>>i&1 and ((c>>8)&q).bit_count()%2) for i in range(11)]
        cols=[sum((u>>j&1)<<i for i,u in enumerate(rows)) for j in range(11)]
        r=rank(rows)
        active=[parity(c[j] for j in range(3) if q>>j&1) for a,b,c in X]
        C.add(C.tally(active,r));over=C.tally(active,r+1)
        if q==4 and profile!='any':
            assert r==1
            if profile=='singleton':C.add(C.NEG(over))
            else:C.add(C.tally(active,5))
        if over is True:continue
        for V,k in ((cols,0),(rows,1)):
            null=[]
            for w in range(1,2048):
                if all(not (w&v).bit_count()%2 for v in V) and rank(null+[w])>len(null):null.append(w)
                if len(null)==11-r:break
            for w in null:
                for a,t in zip(active,X):C.add(over,C.NEG(a),C.NEG(parity(t[k][i] for i in range(11) if w>>i&1)))
    def span(W):
        R={0}
        for u in W:R|={u^v for v in R}
        return tuple(sorted(R))
    O={tuple(span(t[k] for j,t in zip(J0,A) if k==j) for k in (0,1)) for J0 in policies(A).values()}
    WC={};RC={};CC={}
    def wbad(k,J,v):
        key=k,J,v
        if key in RC:return RC[key]
        g=k,J
        if g not in WC:WC[g]=[parity(X[i][k][j] for i in J) for j in range(11)]
        W=WC[g]
        a=C.NEG(OR(W[i] if not(v>>i&1) else C.NEG(W[i]) for i in range(8,11)))
        b=OR(W[i] if not(v>>i&1) else C.NEG(W[i]) for i in range(8))
        RC[key]=C.AND(a,b)
        return RC[key]
    def inc(k,F,V):
        if not F:return False
        key=k,F,V
        if key not in CC:CC[key]=OR(wbad(k,J,h) for q in range(1,len(F)+1) for J in combinations(F,q) for h in V)
        return CC[key]
    K=0
    for A0,B0 in sorted(O):
        for I in combinations(range(m),5):
            for mask in range(32):
                P=tuple(j for i,j in enumerate(I) if mask>>i&1);Q=tuple(j for i,j in enumerate(I) if not(mask>>i&1))
                C.add(inc(0,P,A0),inc(1,Q,B0));K+=1
    print('visible',m,'profile',profile,'policies',len(O),'projection clauses',K,'vars',C.n,'clauses',len(C.clauses),flush=True)
    t0=time.monotonic();S=Cadical195(bootstrap_with=C.clauses,with_proof=True);S.conf_budget(limit);r=S.solve_limited()
    out={'visible':m,'profile':profile,'status':r,'stats':S.accum_stats(),'clauses':len(C.clauses),'elapsed':time.monotonic()-t0}
    p=D/f'residual_release5_small_visible_{m}{tag}'
    print('result',r,out['stats'],'elapsed',round(out['elapsed'],2),flush=True)
    if r is False:
        b=D/'proofs'/f'hard5_small_visible_C_{m}{tag}'
        with gzip.open(str(b)+'.cnf.gz','wt',compresslevel=3) as f:
            f.write(f'p cnf {C.n} {len(C.clauses)}\n')
            for row in C.clauses:f.write(' '.join(map(str,row+[0]))+'\n')
        pysolvers.flushpr(S.prfp);S.prfile.seek(0)
        with gzip.open(str(b)+'.bdrat.gz','wb',compresslevel=3) as f:copyfileobj(S.prfile,f)
    if r:
        V={i for i in S.get_model() if i>0};T=[[sum((a in V)<<j for j,a in enumerate(l)) for l in t] for t in X]
        for i,j,k in product(range(11),range(11),range(3)):
            assert sum((a>>i&1)*(b>>j&1)*(c>>k&1) for a,b,c in T)%2==sum((a>>i&1)*(b>>j&1)*(c>>(8+k)&1) for a,b,c in A)%2
        out['outer_only_model']=T
        print('visible only; not a full-tensor solution',T,flush=True)
    p.with_suffix('.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main(int(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else 2000000,sys.argv[3] if len(sys.argv)>3 else 'any')

#!/usr/bin/env python3
"""Rank16 search with exactly four terms supporting the rank4 mask 160."""
from residual_sat import *
from prepare_fano_coverage import get,D
from residual_structure import slices,choose_comb,mat_trans,rank
from lift_core import bits,xor_words
from find_rank3_completion import system,solve
from pathlib import Path
import tempfile
def mix(A,x):return xor_words(A[i] for i in bits(x))
def ext(A):
    B=list(A)
    for i in range(8):
        if len(system(B+[1<<i]))>len(B):B.append(1<<i)
    assert len(B)==8
    return B
def transform(T):
    M=choose_comb(slices(T,2),160);assert rank(M)==4
    cols=mat_trans(M);S=system(cols);assert len(S)==4
    A=[v for v,a in S.values()]
    L=system(A)
    B=[sum(((a>>j)&1)<<i for i,a in enumerate([solve(L,v) for v in cols])) for j in range(4)]
    assert [xor_words(B[j] for j in range(4) if (A[j]>>i)&1) for i in range(8)]==M
    A=ext(A);B=ext(B);CA=system(A);CB=system(B)
    # First three forms are the tight rank4 slice and equations for the two 6D windows.
    C=ext([160,127,4]);Cmap=mat_trans(C);CC=system(Cmap)
    E=[[solve(CA,1<<i) for i in range(8)],[solve(CB,1<<i) for i in range(8)],Cmap]
    T0=[0]*512
    for a,b,c in itertools.product(range(8),repeat=3):
        if T[64*a+8*b+c]:
            for i,j,k in itertools.product(*(list(bits(E[m][a0])) for m,a0 in enumerate((a,b,c)))):
                T0[64*i+8*j+k]^=1
    assert all(T0[64*i+8*j]==int(i==j and i<4) for i,j in itertools.product(range(8),repeat=2))
    return T0,lambda u:(mix(A,u[0]),mix(B,u[1]),solve(CC,u[2]))
def model(T,restrict,native=False):
    c=CNF(native=native);X=[]
    for i in range(16):
        Z=[[c.new() if i>=4 or j<4 else False for j in range(8)] for m in range(2)]
        Z.append([i<4]+[c.new() for j in range(7)])
        if restrict and i>=4:c.add(-Z[2][1],-Z[2][2])
        X.append(Z)
    for i in range(15):
        if i==3:continue
        aa,bb=X[i][0],X[i+1][0];eq=True
        for a,b in reversed(list(zip(aa,bb))):
            if a is False:assert b is False;continue
            c.add(c.NEG(eq),c.NEG(a),b)
            eq=c.AND(eq,c.NEG(c.XOR(a,b)))
    for i,j in itertools.product(range(4),repeat=2):
        c.assert_parity([c.AND(u,v) for u,v in zip(X[i][0][:4],X[j][1][:4])],i==j)
    Cs=[[] for i in range(512)]
    for A,B,C in X:
        AB=[[c.AND(a,b) for b in B] for a in A]
        for i,j,k in itertools.product(range(8),repeat=3):Cs[64*i+8*j+k].append(c.AND(AB[i][j],C[k]))
    for y,v in zip(Cs,T):c.assert_parity(y,v)
    return c,X
def main(name,restrict=True,budget=150000):
    D0=json.loads((D/(name+'_residual_8cube.json')).read_text());Q=[x%2 for x in D0['residual']]
    T,f=transform(Q);c,X=model(T,restrict)
    s=Cadical195(bootstrap_with=c.clauses,with_proof=True);s.conf_budget(budget)
    t=time.monotonic();R=s.solve_limited();S=s.accum_stats()
    print('window restricted',restrict,'sat',R,'elapsed',round(time.monotonic()-t,3),'stats',S,'variables',c.n,'clauses',len(c.clauses),flush=True)
    b=D/(name+'_residual_rank16_tight160_'+('windows' if restrict else 'free'))
    if R is False:
        A=s.get_proof();cnf='p cnf %s %s\n'%(c.n,len(c.clauses))+'\n'.join(' '.join(map(str,L))+' 0' for L in c.clauses)+'\n'
        proof='\n'.join(A)+'\n'
        with gzip.open(str(b)+'.cnf.gz','wt') as f0:f0.write(cnf)
        with gzip.open(str(b)+'.drat.gz','wt') as f0:f0.write(proof)
    if R is True:
        S={x for x in s.get_model() if x>0};M=[f(tuple(sum((c.val(y,{a:a in S for a in range(1,c.n+1)})<<i) for i,y in enumerate(u)) for u in row)) for row in X]
        assert [sum((a>>i&1)*(b>>j&1)*(c0>>k&1) for a,b,c0 in M)%2 for i,j,k in itertools.product(range(8),repeat=3)]==Q
        assert sum((160&c).bit_count()%2 for a,b,c in M)==4
        if restrict:assert all((160&c).bit_count()%2 or not (127&c).bit_count()%2 or not (4&c).bit_count()%2 for a,b,c in M)
        print('VERIFIED binary rank16',M,flush=True)
        Path(str(b)+'.json').write_text(json.dumps({'rank':16,'masks':M},separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201',bool(int(sys.argv[2])) if len(sys.argv)>2 else True,int(sys.argv[3]) if len(sys.argv)>3 else 750000)

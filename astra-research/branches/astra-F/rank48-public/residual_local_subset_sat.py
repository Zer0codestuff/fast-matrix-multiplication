#!/usr/bin/env python3
"""Exact candidate rank reduction on local subsets of the integral rank17 residual cell."""
from residual_sat import CNF
from residual_rank17_subset_search import *
from pysat.solvers import Cadical195
from pathlib import Path
import gzip
def encode(T,ds,r,cuts=True):
    C=CNF();X=[[[C.new() for j in range(d)] for d in ds] for i in range(r)]
    a,b,c=ds
    Q=[]
    for A,B,H in X:
        AB=[[C.AND(u,v) for v in B] for u in A]
        Q.append([C.AND(AB[i][j],H[k]) for i,j,k in itertools.product(range(a),range(b),range(c))])
    for y,z in zip(zip(*Q),T):C.assert_parity(y,z)
    for i in range(r-1):
        eq=True
        for a,b in reversed(list(zip(X[i][0],X[i+1][0]))):
            C.add(C.NEG(eq),C.NEG(a),b);eq=C.AND(eq,C.NEG(C.XOR(a,b)))
    if cuts:
        for m in range(3):
            u,v=(m+1)%3,(m+2)%3
            S=[]
            for w in range(ds[m]):
                Q0=[]
                for x in range(ds[u]):
                    z=0
                    for y in range(ds[v]):
                        i=[0]*3
                        for q,j in ((m,w),(u,x),(v,y)):i[q]=j
                        z|=T[ds[1]*ds[2]*i[0]+ds[2]*i[1]+i[2]]<<y
                    Q0.append(z)
                S.append(Q0)
            for x in range(1,1<<ds[m]):
                rk=rank([xor_words(q[i] for j,q in enumerate(S) if x>>j&1) for i in range(ds[u])])
                if rk<3:continue
                P=[]
                for z in X:
                    y=False
                    for j,v in enumerate(z[m]):
                        if x>>j&1:y=C.XOR(y,v)
                    P.append(y)
                C.add(C.tally(P,rk))
    return C,X
def test(X,S,budget,cuts=True):
    F=[[X[i][m] for i in S] for m in range(3)]
    A=[[v for v,a in system(x).values()] for x in F]
    ds=list(map(len,A));N=[system(x) for x in A]
    U=[[solve(s,x) for x in t] for s,t in zip(N,F)]
    T=[sum((x>>i&1)*(y>>j&1)*(z>>k&1) for x,y,z in zip(*U))%2 for i,j,k in itertools.product(*(range(d) for d in ds))]
    c,X0=encode(T,ds,len(S)-1,cuts=cuts)
    t=time.monotonic();s=Cadical195(bootstrap_with=c.clauses,with_proof=True);s.conf_budget(budget)
    r=s.solve_limited();stats=s.accum_stats();elapsed=time.monotonic()-t
    if r is True:
        J=set(x for x in s.get_model() if x>0)
        U=[[sum((x in J)<<i for i,x in enumerate(f)) for f in t] for t in X0]
        M=[[xor_words(v for j,v in enumerate(a) if k>>j&1) for a,k in zip(A,t)] for t in U]
        assert all(sum((u>>i&1)*(v>>j&1)*(w>>k&1) for u,v,w in M)%2==sum((u>>i&1)*(v>>j&1)*(w>>k&1) for u,v,w in (X[a] for a in S))%2 for i,j,k in itertools.product(*(range(max(t[m].bit_length() for t in X)) for m in range(3))))
        return r,stats,elapsed,M,None
    if r is False:
        cnf='p cnf %s %s\n'%(c.n,len(c.clauses))+'\n'.join(' '.join(map(str,L))+' 0' for L in c.clauses)+'\n'
        proof='\n'.join(s.get_proof())+'\n'
        return r,stats,elapsed,None,(cnf,proof)
    return r,stats,elapsed,None,None
def main(name,path,lo,hi,budget):
    R=json.loads(path.read_text());X=R['masks']
    data=json.loads((D/(name+'_rank17_saturated_pencil_'+str(lo)+'_'+str(hi)+'.json')).read_text())
    for z in data:
        if z['subset_size']>7:continue
        for v in z['survivors']:
            if v['result']!='not a saturated pencil':continue
            S=v['subset']
            r,st,t,M,P=test(X,S,budget);print('subset',S,v['dims'],'result',r,'conflicts',st['conflicts'],'sec',round(t,3),flush=True)
            if M:
                X0=[a for i,a in enumerate(X) if i not in S]+M
                print('VERIFIED RANK16 from local replacement',S,X0,flush=True)
                (D/(name+'_residual_rank16_binary_verified_subset.json')).write_text(json.dumps({'rank':16,'masks':X0,'local_subset':S},separators=(',',':'))+'\n')
                return
            if P:
                pref=(D/'proofs'/(name+'_rank17_local_sat_'+'_'.join(map(str,S))))
                with gzip.open(str(pref)+'.cnf.gz','wt') as f:f.write(P[0])
                with gzip.open(str(pref)+'.drat.gz','wt') as f:f.write(P[1])
if __name__=='__main__':main(sys.argv[1],Path(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]))

"""Exact determinant test for the two remaining pure-grade patterns in the 8-term prefix."""
import json
from itertools import product
from pathlib import Path
import sympy as sp
from fmm_v4_eight_gradezero_seed import seed,G,ALL,TARGET,cgrade
C=(2,1,3)
g=lambda u: tuple((u[f]*C[f])^(u[(f+1)%3]*C[(f+1)%3]) for f in range(3))

def run(extra,pivot,tau=1):
    rows,rat,_=seed(extra,pivot,tau)
    out={}
    for a in (2,3):
        j=C.index(a)
        pp=g(tuple(int(j==f) for f in range(3)));assert sorted(pp)==[0,a,a]
        f0=pp.index(0);fx,fy=(f0+1)%3,(f0+2)%3
        J=[s for s,X in enumerate(rows) if all(any(X[3][f]&(G[f]==p)) for f,p in enumerate(pp))]
        L=sp.Matrix([[rat[s][f0][int(i)] for s in J] for i in (G[f0]==0).nonzero()[0]])
        assert L.rank()==4 and L.cols==5
        K=L.nullspace()[0]
        uids=[int(i) for i in (G[fx]==a).nonzero()[0]]; vids=[int(i) for i in (G[fy]==a).nonzero()[0]]
        wids=[int(i) for i in (G[f0]==0).nonzero()[0]]
        assert len(uids)==len(vids)==2
        Ms=[sp.zeros(2) for _ in J]
        for U,V in product(range(2),repeat=2):
            c=[0]*3;c[fx]=uids[U];c[fy]=vids[V]
            tgt=[]
            for w in wids:
                c[f0]=w
                x,y,z=c
                tgt.append(int(x%3==y//3 and y%3==z//3 and z%3==x//3))
            val,z0=L.gauss_jordan_solve(sp.Matrix(tgt));val=val.subs(z0[0],0)
            for ii,z in enumerate(val):Ms[ii][U,V]=z
        z=sp.symbols('a:5');H=sp.Matrix(2,2,z[:4])
        eqs=[sp.expand(M.det()+k*sp.trace(M.adjugate()*H)+(k**2)*z[4]) for M,k in zip(Ms,K)]
        eq=sp.linsolve(eqs,z)
        out[a]=dict(J=J,K=list(K),Ms=[list(M) for M in Ms],linear=str(eq))
        if isinstance(tau,sp.Symbol):
            extra_ranks=[]
            LL,bb=sp.linear_eq_to_matrix(eqs,z)
            for N in (L,LL):
                ir=N.rref()[1]
                q=N[:,ir]
                ir2=q.T.rref()[1]
                extra_ranks.append(sp.factor(q[list(ir2),:].det()))
            out[a]['rank_minors']=tuple(extra_ranks)
        if not eq:
            out[a]['possible']=False;continue
        L0=next(iter(eq));Ps=sorted(set().union(*(t.free_symbols for t in L0)) - ({tau} if isinstance(tau,sp.Symbol) else set()),key=str)
        deteq=sp.expand((z[4]-H.det()).subs(dict(zip(z,L0)),simultaneous=True))
        out[a]['det']=str(deteq);out[a]['params']=list(map(str,Ps))
        out[a]['possible']=not(deteq.is_number and deteq!=0)
        out[a]['models'] = tuple(M+k*H.subs(dict(zip(z,L0)),simultaneous=True) for M,k in zip(Ms,K))
        out[a]['det_symbolic']=deteq
        out[a]['param_symbolic']=Ps
    return out

if __name__=="__main__":
    O=[]
    for e,s in product(((0,3),(1,2)),range(4)):
        o=run(e,s)
        O.append(dict(extra=e,pivot=s,result=o))
        print(e,s,[(a,b['possible'],b.get('params'),b.get('det')) for a,b in o.items()])
    Path('C-FMM-55-threefree-exact-pure-result.json').write_text(json.dumps(O,indent=2,default=str))

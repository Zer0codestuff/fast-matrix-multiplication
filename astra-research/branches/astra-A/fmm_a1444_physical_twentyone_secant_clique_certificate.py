"""Small exact proof of rank 21 for the 12-packet physical core, via exterior dyad differences."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1441_independent_nineteen_core_and_small_static import cp,tensor
from fmm_a1409_physical_core_quadratic_rank_two_clique_certificate import solve
def main():
 H=next(A for A in json.loads(Path('FMM-A1431-physical-thirteen-packet-cores-result.json').read_text())if A['packet_count']==12)
 X=tensor(H['tensor'])
 assert len(H['stock'])==21 and cp(H['stock'])==cp(H['seed'])==X
 for R in H['peels']:
    B=[{int(i):sp.Rational(v)for i,v in R['factors'][str(h)].items()}for h in range(3)]
    Y=dict(X)
    for t in it.product(*(W.keys()for W in B)):
        z=Y.get(t,0)-sp.prod(B[h][t[h]]for h in range(3))
        if z:Y[t]=z
        else:Y.pop(t,None)
    assert len({h for h,u in R['rows']})==2
    for h,u in R['rows']:
        a={int(i):sp.Rational(z)for i,z in u.items()}
        assert sum(z*a.get(i,0)for i,z in B[h].items())
        D={}
        for t,z in Y.items():
            w=(*t[:h],*t[h+1:]);D[w]=D.get(w,0)+z*a.get(t[h],0)
        assert not any(D.values())
    P=[{j:k for k,j in enumerate(W)}for W in R['indices']]
    X={tuple(P[h][t[h]]for h in range(3)):z for t,z in Y.items()if all(t[h]in P[h]for h in range(3))}
 assert X==tensor(H['peeled']) and len(H['peels'])==5
 x=sp.symbols('x:14');M=sp.zeros(11,7);A=sp.zeros(14,77)
 for (h,i,j),z in X.items():M[i,j]+=x[h]*z;A[h,7*i+j]=z
 assert A.rank()==14
 a=x[1]+x[7];b=x[10]-x[4]
 assert sp.Matrix([[l.diff(t)for t in x]for l in (a,b)]).rank()==2
 Q2=solve(M,x,2,[a*a,b*b])
 Cub=json.loads(Path('FMM-A1443-rank-two-projected-quadrics-result.json').read_text())['cubic']
 Q3=[dict(U,order=3)for U in Cub if sp.expand(sp.sympify(U['polynomial'])-a*a*b)==0 or sp.expand(sp.sympify(U['polynomial'])-a*b*b)==0]
 assert len(Q3)==2
 for C in Q2+Q3:
    v=sum(sp.Rational(u['coefficient'])*M.extract(u['rows'],u['cols']).det(method='berkowitz') for u in C['minors'])
    assert not sp.expand(v-sp.sympify(C['polynomial']))
 with Path('FMM-A1444-physical-twentyone-secant-clique-certificate-result.json').open('x')as file:json.dump(dict(active_slots=H['origin'],peels=5,exact_residual_rank=16,exact_active_rank=21,projection=[str(a),str(b)],degree2=Q2,degree3=Q3),file,indent=2)
 print('exact twenty-one: two squares, two cubics, five peels, stock and alternate tensor replay',flush=True)
if __name__=='__main__':main()

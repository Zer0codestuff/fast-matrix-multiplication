"""Automatic exact crossed-pair obstructions over a univariate HK extension chart."""
import argparse,glob,json
from itertools import product,combinations
from pathlib import Path
from sympy import Matrix,Poly,QQ,symbols,expand,cancel,sympify
T=symbols('tau')

def polynomial(x):
    p,q=cancel(x).as_numer_denom()
    return Poly(expand(p*q),T,domain=QQ)

def roots(g):
    if g.is_zero:return None
    return set(tuple(map(str,f.monic().all_coeffs()[::-1])) for f,m in g.factor_list()[1])

def vector_witness(P,S):
    N=Matrix([p for j,p in enumerate(P) if j not in S]).nullspace()
    if not N:return []
    O=N+[sum((k**i * v for i,v in enumerate(N)),start=Matrix.zeros(6,1)) for k in (1,2,-1,-2,3,4,5)]
    out=[]
    for a in O:
        d=Matrix([P[j] for j in S])*a
        f=roots(polynomial(d[0]*d[1]))
        if f is None:continue
        X=a.reshape(3,2)
        H=[roots(polynomial(X.extract(list(i),(0,1)).det())) for i in combinations(range(3),2)]
        if any(v is not None for v in H):
            for h in H:
                if h is not None:out.append((2,X,f|h))
        else:
            for j in range(2):
                U=X[:,j]
                for x in U:
                    h=roots(polynomial(x))
                    if h is not None:out.append((1,U,f|h))
    return out

def test(X,Z,J,fix,t):
    pairs=[i for i in range(12) if i not in fix]
    J0=set(J)
    dead=set()
    for i in J:
        G=roots(polynomial(t[i]))
        if G is None:return dict(impossible='paired t vanishes identically; odd slice has ≤2 products',exceptions=[])
        dead.update(G)
    dead.add(('0','1'))
    A=[X[i] for i in pairs];C=[Z[i] for i in pairs]
    cand=[]
    for i,j,k in [(i,j,k) for k in J for i,j in (tuple(sorted(J0-{k})),tuple(sorted(J0-{k},reverse=True)))]:
        S,R=[tuple(pairs.index(v) for v in L) for L in ((i,k),(j,k))]
        I=vector_witness(A,S);H=vector_witness(C,R)
        for (r,q,E),(s,p,F) in product(I,H):
            if max(r,s)>=2:extra=set()
            else:
                extra=roots(polynomial((q.T*p)[0]))
                if extra is None:continue
            bad=(E|F|extra)-dead
            cand.append((bad,i,j,k,r,s))
    if not cand:return dict(impossible=False)
    intersect=set.intersection(*(b for b,*_ in cand))
    best=min(cand,key=lambda j:len(j[0]))
    return dict(impossible=not bool(intersect),exceptions=sorted(intersect),alternatives=len(cand),best_witness=list(best[1:]))

def apply(r,g,d):
    L=[q for q in r['rows'] if q['potential']]
    A0=[[sympify(x) for x in z] for z in d['A']]
    C0=[[sympify(x) for x in z] for z in d['C']]
    I,J=r['Aindices'],r['Cindices']
    assert len(I)==1 or len(J)==1,(I,J)
    U=sum(((1,T)[k]*Matrix([list(map(sympify,g['A'][i]))]) for k,i in enumerate(I)),Matrix.zeros(1,6))
    V=sum(((1,T)[k]*Matrix([list(map(sympify,g['C'][i]))]) for k,i in enumerate(J)),Matrix.zeros(1,6))
    A=A0+[list(U)];C=C0+[list(V)]
    C=[[v[3*b+a] for a,b in product(range(3),range(2))] for v in C]
    tau=sum(((1,T)[j+l]*Matrix([list(map(sympify,g['coeffs'][len(g['C'])*i+k]))])
             for j,i in enumerate(I) for l,k in enumerate(J)), Matrix.zeros(1,11))
    t=list(tau)+[-1]
    out=[]
    for z in L:
        if len(set(r['possible_relation_support'])-set(z['fix']))!=3:continue
        for b in sorted(set(tuple(q['basis']) for q in z['potential'])):
            v=test(A,C,b,z['fix'],t)
            out.append(dict(fix=z['fix'],basis=b,result=v))
    return out

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--input',required=True);a=P.parse_args()
    base=json.loads(Path('C-FMM-78-HK-coalescence-exact-seeds.json').read_text())
    segre={}
    for f in sorted(glob.glob('C-FMM-78-HK-coalescence-segre-*.json')):
        for q in json.loads(Path(f).read_text()):segre[q['id']]=q
    O=[]
    for r in json.loads(Path(a.input).read_text()):
        id,rect=r['id'],r['rect'];g=segre[id]['rectangles'][rect]
        for s in r['rows']:
            v=apply(s,g,base[id])
            if not v:continue
            print(id,rect,len(v),sum(x['result']['impossible'] is True for x in v),flush=True)
            O.append(dict(id=id,rect=rect,case=s['possible_relation_support'],profiles=v))
            Path(a.out).write_text(json.dumps(O,indent=2))

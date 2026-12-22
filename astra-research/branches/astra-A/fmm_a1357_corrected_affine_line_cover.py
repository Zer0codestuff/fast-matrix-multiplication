"""Complete every one-parameter leaf of corrected cover with exact gcds and point checks."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1350_single_exception_line_and_rank_budget import det

def leaves(C):
 if C['status']=='open':yield C
 for A in C.get('children',[]):yield from leaves(A)
 if 'child'in C:yield from leaves(C['child'])

def solve_trace(trace,x):
 S={}
 for k,v in trace:
    k=sp.Symbol(k);v=sp.sympify(v)
    S={a:b.subs(k,v)for a,b in S.items()}
    S[k]=v
 return {k:S.get(k,k)for k in x}

def sample(M,z,u,n):
 A=M.subs(u,z);I=list(A.T.rref()[1])[:n]
 if len(I)<n:return None,A.rank()
 J=list(A[I,:].rref()[1]);assert len(J)==n
 p=det(M,I,J,u);assert p.eval(z)
 return dict(rows=I,cols=J,poly=str(p.as_expr())),p

def main():
 H=json.loads(Path('FMM-A1345-normalized-chart-stabilizer-elimination-result.json').read_text())
 R=next(r for r in H if (r['h'],*r['ab'])==(2,0,0))
 T=json.loads(Path('FMM-A1356-normalized-chart-affine-cover-result-200.json').read_text())['certificate']
 B=sp.zeros(*R['size'])
 for i,j,z in R['residual']:B[i,j]=sp.sympify(z)
 n=46-R['pivots'];x=sp.symbols(' '.join(R['x']));L=[];P=set();W=False
 for C in leaves(T):
    S=solve_trace(C['trace'],x)
    Y=sorted(set().union(*(v.free_symbols for v in S.values())),key=str)
    if not Y:
        M=B.subs(S,simultaneous=True);d=M.rank();r=dict(trace=C['trace'],point=list(map(str,S.values())),point_rank=d)
        if d<n:P.add(tuple(S.values()))
        else:
            I=list(M.T.rref()[1])[:n];J=list(M[I,:].rref()[1])
            r['minor']=dict(rows=I,cols=J,det=str(M.extract(I,J).det()))
        L.append(r)
        continue
    assert len(Y)==1, Y
    u=Y[0];g=sp.Poly(0,u);Z=[];M=B.subs(S,simultaneous=True).applyfunc(sp.expand)
    for z in [0,1,-1,2,-2,sp.Rational(1,2),-sp.Rational(1,2),3]:
        q,p=sample(M,z,u,n)
        if q:
            g=sp.gcd(g,p);Z.append(q)
            if g.degree()==0:break
    for z in g.ground_roots():
        q,p=sample(M,z,u,n)
        if q:
            g=sp.gcd(g,p);Z.append(q)
    roots=g.ground_roots()
    good=sum(roots.values())==g.degree()
    W|=not good
    actual=[]
    for z in roots:
        Q=tuple(a.subs(u,z)for a in S.values());P.add(Q);actual.append([str(z),list(map(str,Q))])
    print(C['trace'],'gcd',sp.factor(g.as_expr()),'roots',actual,'nonlinear',not good,flush=True)
    L.append(dict(trace=C['trace'],affine=list(map(str,S.values())),var=str(u),minors=Z,gcd=str(g.as_expr()),roots=actual,complete=good))
 print('TOTAL',len(P),sorted(P),'unknown',W,flush=True)
 F=dict(unknown=W,candidates=[list(map(str,p))for p in sorted(P)],leaves=L)
 with Path('FMM-A1357-corrected-affine-line-cover-result.json').open('x')as file:json.dump(F,file,indent=2);file.write('\n')
if __name__=='__main__':main()

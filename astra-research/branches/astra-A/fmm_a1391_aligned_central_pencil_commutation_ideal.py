"""Small exact commutator ideals across all completions of the aligned 3-slice pencils."""
from pathlib import Path
import itertools as it,json,time
import sympy as sp
from fmm_a1390_central_rank_character_stack_certificates import load_mats

def main():
 H=json.loads(Path('FMM-A1389-aligned-seven-core-central-pencils-result.json').read_text());R=[]
 y=sp.symbols('y:6');t=sp.symbols('t:2')
 for A in H['central']:
    h=A['h'];M=load_mats(A['matrices']);Y=load_mats(A['offset_directions'])
    W=[B+y[2*i]*Y[0]+y[2*i+1]*Y[1]for i,B in enumerate(M)]
    P=set();E=[];G=None
    for v in [(1,1,1),(1,2,3),(2,1,-1),(0,1,2),(1,0,1),(1,1,0),(1,0,0),(0,1,0),(0,0,1)]:
        Q=sum((a*B for a,B in zip(v,M)),sp.zeros(7))
        def get(a,b):return (Q+a*Y[0]+b*Y[1]).adjugate()
        A0=get(0,0);A1=get(1,0)-A0;A2=get(0,1)-A0;A3=get(1,1)-A0-A1-A2
        a,b=[sum(v[i]*y[2*i+j]for i in range(3))for j in range(2)]
        U=A0+a*A1+b*A2+a*b*A3
        for i,j in it.combinations(range(3),2):
            B=(W[i]*U*W[j]-W[j]*U*W[i]).applyfunc(sp.expand)
            for x in B:
                if not x:continue
                q=sp.Poly(x,*y).monic().as_expr()
                if q not in P:P.add(q);E.append(dict(reference=v,pair=[i,j],polynomial=str(q)))
        G=sp.groebner(sorted(P,key=str),*y,domain=sp.QQ,order='grevlex')
        print(h,v,'polys',len(P),'ideal',list(map(str,G.exprs)),flush=True)
        if G.exprs==[1]:break
    R.append(dict(h=h,polynomials=E,ideal=list(map(str,G.exprs))))
 with Path('FMM-A1391-aligned-central-pencil-commutation-ideal-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()

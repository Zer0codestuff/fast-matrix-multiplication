"""Find the linear hull of the native rank-one locus by complete projective chart elimination."""
from pathlib import Path
import itertools as it,json,time,sys
import sympy as sp

def main():
 H=json.loads(Path('FMM-A1439-physical-core-secant-obstruction-result.json').read_text())[1]
 x=sp.symbols('x:14');y=sp.symbols('y')
 E=[sp.sympify(Z['monic'])for Z in H['degree2']];L=[]
 for i,p in enumerate(x):
    ev={a:0 for a in x[:i]};ev[p]=1
    F0=[r.subs(ev,simultaneous=True)for r in E]
    if i+1==len(x): G=[] if not any(F0) else [sp.Integer(1)]
    else:G=sp.groebner(F0,*x[i+1:],domain=sp.QQ,order='grevlex').exprs
    if G==[1]:print(i,'empty',flush=True);continue
    print(i,'size',len(G),'basis',G,flush=True)
    F=[]
    # Radical linear-unit sieve: every listed affine linear squarefree factor must vanish.
    for q in G:
        g=sp.sqf_part(q)
        if sp.Poly(g,*x).total_degree()==1:
            F.append(g)
    L.append(dict(chart=i,groebner=list(map(str,G)),linear=list(map(str,F))))
 F=[]
 for i,X in enumerate(L):
    j=X['chart'];a=list(x[j+1:]);Q=[sp.sympify(z)for z in X['linear']]
    if a:
        S=sp.linsolve(Q,a) if Q else [tuple(a)]
        if S==sp.EmptySet:continue
        row=next(iter(S))
    else:row=[]
    b=sp.Matrix([*([0]*j),1,*row]);k=tuple(sorted(set(b.free_symbols),key=str));F.append(b.subs(dict.fromkeys(k,0)))
    F.extend(b.diff(c)for c in k)
 W=sp.Matrix.hstack(*F);N=[sum(x[i]*q[i]for i in range(len(x)))for q in W.T.nullspace()]
 print('HULL upper dim',W.rank(),'quotient forms',N,flush=True)
 with Path('FMM-A1442-physical-twelve-projective-native-hull-result.json').open('x')as file:json.dump(dict(hull_upper=W.rank(),quotient=list(map(str,N)),charts=L),file,indent=2)
if __name__=='__main__':main()

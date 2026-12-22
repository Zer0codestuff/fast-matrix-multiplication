"""Exact projected Segre quadrics: functions of the paired quotient coordinates."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,collections as co,json
import sympy as sp
from flint import fmpq_mat
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1789_binary_paired_quotient_planes import cfg
def sublist(n,k):return list(it.combinations_with_replacement(range(n),k))
def main():
 S,_,_,_=frame();E=json.loads(Path('FMM-A1788-independent-six-two-anchor-checks-result.json').read_text())['forms']
 W=json.loads(Path('FMM-A1780-six-minimal-interface-targets-result.json').read_text());R=[]
 for j in (0,3):
    A=E[j];I=[i for i in W[j]['full_I']if i not in A['I']]
    a={i:Q(q)for i,q in enumerate(A['within_a'])if Q(q)}
    K,M,b,c,n,m=cfg(S,I,A['axis'],a,*A['ordered'])
    D=sp.Matrix([[sp.Rational(V.get(i,0))for i in range(n*m)]for V in K]);L=D.nullspace();d=len(L);assert d==17
    X=[dict(((k//m,k%m),c)for k,c in enumerate(V)if c)for V in L]
    ij=sublist(d,2);J={z:j for j,z in enumerate(it.product(sublist(n,2),sublist(m,2)))}
    F=[]
    for i,j in ij:
       q=co.defaultdict(lambda:sp.Rational(0))
       for ((u,v),x),((r,s),y)in it.product(X[i].items(),X[j].items()):
          q[J[(tuple(sorted((u,r))),tuple(sorted((v,s))))]]+=x*y
       F.append([q[k]for k in range(len(J))])
    Q0=sp.Matrix(F).T.nullspace();z=sp.symbols('z:'+str(d))
    polys=[str(sum(c*z[i]*z[j]for c,(i,j)in zip(U,ij)if c)) for U in Q0]
    print(A['I'],'quotient',d,'quadrics',len(Q0),flush=True)
    for f in polys:print(' ',f,flush=True)
    R.append(dict(I=A['I'],quotient=[[[i,str(c)]for i,c in enumerate(V)if c]for V in L],quadrics=polys))
 with Path('FMM-A1798-image-segre-quadratic-ideal-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()

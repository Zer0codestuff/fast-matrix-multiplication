"""Grow a universal constant determinant by multi-entry constant row/column operations."""
from pathlib import Path
import itertools as it,json
import sympy as sp

def unit(M,I,J,x):
 C={};zero=(0,)*len(x)
 for mode in (0,1):
    for i in (I if not mode else J):
        D=[];ids=[];mons=set()
        for j in (J if not mode else I):
            f=M[i][j]if not mode else M[j][i]
            if not f:continue
            if f not in C:C[f]=dict(sp.Poly(f,*x).terms())
            a=C[f];D.append(a);mons.update(a);ids.append(j)
        if zero not in mons:continue
        L=sorted(mons-{zero})
        P=sp.Matrix([[a.get(k,0)for a in D]for k in L]+[[a.get(zero,0)for a in D]])
        Y=sp.zeros(P.rows,1);Y[-1]=1
        try:v,p=P.gauss_jordan_solve(Y)
        except ValueError:continue
        v=v.subs(dict.fromkeys(p,0))
        return mode,i,[(j,a)for j,a in zip(ids,v)if a]
 return None

def reduce(M,x,target):
 M=[list(M.row(i))for i in range(M.rows)]
 I=list(range(len(M)));J=list(range(len(M[0])));p=[]
 for _ in range(2*target+20):
    if not I or not J or sum(z[0]=='pivot'for z in p)>=target:break
    ic={i:sum(bool(M[i][j])for j in J)for i in I};jc={j:sum(bool(M[i][j])for i in I)for j in J}
    choices=[(ic[i]*jc[j],i,j)for i,j in it.product(I,J)if M[i][j].is_Rational and M[i][j]]
    if not choices:
        S=unit(M,I,J,x)
        if S is None:break
        mode,i,W=S;j,c=W[0]
        p.append(['operation',mode,i,j,[[k,str(t)]for k,t in W]])
        if not mode:
            for a in I:M[a][j]=sp.expand(sum(t*M[a][k]for k,t in W))
        else:
            for a in J:M[j][a]=sp.expand(sum(t*M[k][a]for k,t in W))
        continue
    _,i,j=min(choices);c=M[i][j]
    J.remove(j);I.remove(i);p.append(['pivot',i,j,str(c)])
    for k in I:
        if M[k][j]:
            t=M[k][j]/c
            for l in J:
                if M[i][l]:M[k][l]=sp.expand(M[k][l]-t*M[i][l])
 return p,sp.Matrix([[M[i][j]for j in J]for i in I]),I,J

def main():
 H=json.loads(Path('FMM-A1340-symbolic-affine-unit-elimination-result.json').read_text())
 R=[]
 for row in H:
    M=sp.zeros(*row['size']);x=sp.symbols(' '.join(row['x']));n=row['pivots']
    for i,j,z in row['residual']:M[i,j]=sp.sympify(z)
    p,V,I,J=reduce(M,x,46-n)
    d=n+sum(z[0]=='pivot'for z in p)
    print(row['h'],'pivots',d,'extra ops',len(p),'residual',V.shape,'nonzeros',sum(bool(v)for v in V),flush=True)
    R.append(dict(h=row['h'],pivots=d,operations=p,residual=[[i,j,str(V[i,j])]for i,j in it.product(range(V.rows),range(V.cols))if V[i,j]],size=V.shape,x=list(map(str,x)),ell=row['ell']))
 with Path('FMM-A1343-projector-multientry-unit-combinations-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()

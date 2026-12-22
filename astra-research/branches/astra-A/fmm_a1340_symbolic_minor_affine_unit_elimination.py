"""Elementary polynomial elimination: exploit complements such as x and 1−x."""
import collections as co,itertools as it,json
from pathlib import Path
import sympy as sp

def normalize(f,x):
 c=f.subs(dict.fromkeys(x,0));g=f-c
 if g==0:return None
 w=next(iter(sp.Poly(g,*x).coeffs()))
 return sp.expand(g/w),c/w,w

def choose_linear_combination(M,I,J,x):
 memo={};C=[]
 for mode in (0,1):
    for i in (I if not mode else J):
        D={}
        for j in (J if not mode else I):
            f=M[i][j]if not mode else M[j][i]
            if not f or f.is_Rational:continue
            if f not in memo:memo[f]=normalize(f,x)
            if memo[f] is None:continue
            g,c,w=memo[f]
            if g in D:
                k,C0,W=D[g]
                if C0!=c: return mode,i,j,k,w/W
            D[g]=(j,c,w)
 return None

def reduce(M,x,target):
 M=[list(M.row(i))for i in range(M.rows)]
 I=list(range(len(M)));J=list(range(len(M[0])));p=[]
 while I and J and sum(z[0]=='pivot'for z in p)<target:
    ic={i:sum(bool(M[i][j])for j in J)for i in I};jc={j:sum(bool(M[i][j])for i in I)for j in J}
    choices=[(ic[i]*jc[j],i,j)for i,j in it.product(I,J)if M[i][j].is_Rational and M[i][j]]
    if not choices:
        S=choose_linear_combination(M,I,J,x)
        if S is None:break
        mode,i,j,k,c=S
        p.append(['operation',mode,i,j,k,str(c)])
        if not mode:
            for a in I:M[a][j]=sp.expand(M[a][j]-c*M[a][k])
        else:
            for a in J:M[j][a]=sp.expand(M[j][a]-c*M[k][a])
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
 H=json.loads(Path('FMM-A1339-width12-symbolic-hyperplane-projectors-result.json').read_text())
 R=[]
 for row in H:
    M=sp.zeros(*row['size']);x=sp.symbols(' '.join(row['x']));n=len(row['pivots'])
    for i,j,z in row['residual']:M[i,j]=sp.sympify(z)
    p,V,I,J=reduce(M,x,46-n)
    d=n+sum(z[0]=='pivot'for z in p)
    print(row['h'],'pivots',d,'extra ops',len(p),'residual',V.shape,'nonzeros',sum(bool(v)for v in V),flush=True)
    R.append(dict(h=row['h'],pivots=d,operations=p,residual=[[i,j,str(V[i,j])]for i,j in it.product(range(V.rows),range(V.cols))if V[i,j]],size=V.shape,x=list(map(str,x)),ell=row['ell']))
 with Path('FMM-A1340-symbolic-affine-unit-elimination-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()

"""Global projection obstruction via constant pivots in a six-parameter Koszul matrix."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fmm_a1334_independent_spectral_pin_replay import readtensor

def wedge(X,d,h,p,reverse=False):
 b,c=(h+1)%3,(h+2)%3
 if reverse:b,c=c,b
 W=list(it.combinations(range(d[h]),p));Z={t:i for i,t in enumerate(it.combinations(range(d[h]),p+1))}
 D=co.defaultdict(list)
 for t,z in X.items():D[t[b]].append((t[h],t[c],z))
 Y=sp.zeros(len(Z)*d[c],len(W)*d[b])
 for j,(w,B) in enumerate(it.product(W,range(d[b]))):
    for i,k,z in D[B]:
        if i not in w:
            row=Z[tuple(sorted((*w,i)))]*d[c]+k
            Y[row,j]+=(-1)**sum(a<i for a in w)*z
 return Y

def project(X,d,h,ell):
 i=next(i for i,v in enumerate(ell)if v==1);J=[k for k in range(d[h])if k!=i]
 x=sp.symbols('u:'+str(d[h]-1))
 Z=co.defaultdict(lambda:sp.Integer(0))
 for t,v in X.items():
    c=t[h]
    for j,k in enumerate(J):
        Z[(*t[:h],j,*t[h+1:])]+=v*(int(k==c)-ell[c]*x[j])
 return {t:sp.expand(z)for t,z in Z.items()if z},x,J

def constant_eliminate(M):
 M=[list(M.row(i))for i in range(M.rows)]
 I=list(range(len(M)));J=list(range(len(M[0])));p=[]
 while I and J:
    ic={i:sum(bool(M[i][j])for j in J)for i in I};jc={j:sum(bool(M[i][j])for i in I)for j in J}
    choices=[(ic[i]*jc[j],i,j)for i,j in it.product(I,J)if M[i][j].is_Rational and M[i][j]]
    if not choices:break
    _,i,j=min(choices);c=M[i][j]
    J.remove(j);I.remove(i);p.append([i,j,str(c)])
    for k in I:
        if M[k][j]:
            t=M[k][j]/c
            for l in J:
                if M[i][l]:M[k][l]=sp.expand(M[k][l]-t*M[i][l])
 return p,sp.Matrix([[M[i][j]for j in J]for i in I]),I,J

def main():
 H=json.loads(Path('FMM-A1336-common-line-substitution-result.json').read_text())['51'][0]
 d=H['residual_shape']; X=readtensor(H['residual']);out=[]
 for h,ell in ((1,[0,0,0,1,-1,0,1]),(2,[-1,0,0,0,-1,1,0])):
    Y,x,J=project(X,d,h,ell); D=list(d);D[h]-=1
    # Degree one, swapped A and other side if needed to minimize matrix size.
    M=wedge(Y,D,h,1,reverse=h==1)
    if M.cols>M.rows:M=M.T
    ps,R,I,K=constant_eliminate(M)
    print('h',h,'size',M.shape,'constant pivots',len(ps),'residual',R.shape,'nonzeros',sum(bool(v)for v in R),flush=True)
    names=list(dict.fromkeys(str(v)for v in R if v))
    print('residual expressions count',len(names),'prefix',names[:18],flush=True)
    out.append(dict(h=h,ell=ell,pivots=ps,indices=[I,K],x=list(map(str,x)),labels=J,residual=[[i,j,str(R[i,j])]for i,j in it.product(range(R.rows),range(R.cols))if R[i,j]],size=R.shape))
 with Path('FMM-A1339-width12-symbolic-hyperplane-projectors-result.json').open('x')as file:json.dump(out,file)
if __name__=='__main__':main()

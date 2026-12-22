"""Combine one-sided flag pinning with exact rank-saturated triple projections across all axes."""
import itertools as it,json,collections as co
from pathlib import Path
import sympy as sp
from fmm_a1336_common_line_substitution import square_slices,eigenlines
from fmm_a1334_independent_spectral_pin_replay import readtensor,comm
def norm(a):
 a=list(a);q=next(v for v in a if v)
 return tuple(v/q for v in a)
def tables():
 H=json.loads(Path('FMM-A1376-two-plus-core-scalar-structures-result.json').read_text())[0];D=H['shape'];X=readtensor(H['residual']);R=[]
 for h in range(3):
    n=D[(h+1)%3];M=square_slices(X,D,h)
    W=next(T for seed in range(1,8)if (T:=sum(((1+(seed+i)**2+2**i)*V for i,V in enumerate(M)),sp.zeros(n))).det())
    Y=[A*W.inv()for A in M];C=[comm(A,B)for A,B in it.combinations(Y,2)]
    K=sp.Matrix.vstack(*C).nullspace();L=sp.Matrix.hstack(*C).T.nullspace()
    l=eigenlines(K,Y);r=eigenlines(L,[A.T for A in Y]);assert len(l)==len(r)==2
    R.append([(norm(a),(h+1)%3,norm(v[0]))for a,v in l.items()]+[(norm(a),(h+2)%3,norm(W.T*v[0]))for a,v in r.items()])
 return R
def solve(R,J):
 A=[[R[h][j][0]for j in range(4)if j!=J[h]]for h in range(3)]
 P=[sp.Matrix.hstack(*(sp.Matrix(w)for w in B))for B in A]
 assert all(B.rank()==3 for B in P)
 Q=[]
 for h,k in enumerate(J):
    for i,(a,g,b)in enumerate(R[h]):
        if i==k:continue
        if b not in A[g] and sp.Matrix.hstack(P[g],sp.Matrix(b)).rank()==3:
            return False,dict(reason='forbidden-other-character',edge=[h,i,g],other_missing=J[g])
        row=[None]*3;row[h]=a;row[g]=b;Q.append(row)
 C=[list(z)for z in Q];E=[]
 while True:
    end=False
    for i,j in it.combinations(range(len(C)),2):
        u,v=C[i],C[j]
        if not any(a==b and a in A[h]for h,(a,b)in enumerate(zip(u,v))):continue
        if any(a and b and a!=b for a,b in zip(u,v)):
            return False,dict(reason='incompatible unique slot',left=i,right=j)
        w=[a if a else b for a,b in zip(u,v)]
        C[i]=w;C.pop(j);end=True
        break
    if not end:break
 return True,dict(reason='survives',mandatory_distinct=len(C),rows=C)
def main():
 R=tables();P=[];H=co.Counter()
 for J in it.product(range(4),repeat=3):
    ok,W=solve(R,J);H[W['reason']]+=1
    P.append(dict(missing=J,possible=ok,details=W))
 print('counts:',H)
 for h,A in enumerate(R):
    print('mode',h)
    for i,(a,g,b)in enumerate(A):print(i,[j for j,z in enumerate(a)if z],g,[j for j,z in enumerate(b)if z])
 print('surviving:',[p['missing']for p in P if p['possible']])
 with Path('FMM-A1380-odd-saturation-cyclic-profile-csp-result.json').open('x')as file:
    json.dump(dict(tables=R,profiles=P,counts=H),file,default=str,indent=2);file.write('\n')
if __name__=='__main__':main()

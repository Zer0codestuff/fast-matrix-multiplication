#!/usr/bin/env python3
"""Find an exact physical/S3 isotopy between public Li base and accurate DPS."""
from itertools import permutations
from pathlib import Path
from fractions import Fraction as Q
import hashlib,json,numpy as np
from flint import nmod_mat
from sympy import Matrix
from audit_D876_LiWangHu_public_arc_palette import parse
from verify_D823_DPS48_stochastic_rounding_variance import load

P=1009
def nr(a):return nmod_mat(*a.shape,a.reshape(-1).tolist(),P)
def norm(xs):
    a=xs.reshape(-1)
    i=next((k for k,u in enumerate(a)if u%P),None)
    if i is None:return tuple(np.zeros_like(a).tolist())
    return tuple((a*pow(int(a[i]),-1,P)%P).tolist())
def FR(z):
    z=Q(z);return z.numerator*pow(z.denominator,-1,P)%P
def tomod(z):return np.array([FR(x)for x in z.flat],np.int64).reshape(z.shape)
def inv(x):
    return np.array(list(map(int,nr(x).inv().entries()))).reshape(4,4)
def lines(A,columns):
    out={}
    for M in A:
        A0=tomod(M)
        if nr(A0).rank()!=1:continue
        X=A0.T if columns else A0
        Y=M.T if columns else M
        i=next(j for j,r in enumerate(X)if np.any(r))
        out[norm(X[i])]=Y[i].tolist()
    L=sorted(out);return L,[out[x]for x in L]

def findmaps(U0,U1,Left0,Left1):
    a,aQ=lines(U0,True);b,bQ=lines(U1,True)
    R0,_=lines(Left0,False);R1,_=lines(Left1,False)
    assert len(a)==len(b) and len(R0)==len(R1)
    A=np.array(a,np.int64).T;B=np.array(b,np.int64).T
    for z in permutations(range(len(a)),5):
        S=A[:,list(z[:4])]
        if nr(S).rank()!=4:continue
        S1=inv(S);f=S1@A[:,z[4]]%P
        if not np.all(f):continue
        break
    else:raise ValueError('No source frame')
    f0=np.array([pow(int(x),-1,P)for x in f])
    sols=[]
    for y in permutations(range(len(b)),4):
        T=B[:,list(y)]
        if nr(T).rank()!=4:continue
        Ti=inv(T)
        for j in range(len(b)):
            if j in y:continue
            g=Ti@B[:,j]%P
            if not np.all(g):continue
            G=(T*(g*f0%P))@S1%P
            if {norm(v)for v in (G@A).T}!=set(b):continue
            J=inv(G)
            if {norm(np.array(v,np.int64)@J%P)for v in R0}!=set(R1):continue
            src=Matrix([aQ[i]for i in z[:4]]).T;dst=Matrix([bQ[i]for i in y]).T
            aa=src.inv()*Matrix(aQ[z[4]]);bb=dst.inv()*Matrix(bQ[j])
            GX=dst*Matrix.diag(*[b1/a1 for a1,b1 in zip(aa,bb)])*src.inv()
            sols.append((G,J,GX))
    return sols

def read():
    t,T=parse();Y=[]
    for q in T:Y.append([[Q(str(x.subs(t,Q(1,4)))) for x in z]for z in q])
    L=np.array(Y,dtype=object).reshape(48,3,4,4).transpose(1,0,2,3)
    A=np.array(load(),dtype=object).reshape(48,3,4,4).transpose(1,0,2,3)
    return L,A

def main():
    L,A=read()
    for refl in (False,True):
        for off in range(3):
            # Dependency profiles single out the leg with 16 collinear triples.
            pick=[(off+j)%3 for j in range(3)]if not refl else [(off-j)%3 for j in range(3)]
            if pick[2]!=0:continue
            D=L[pick] if not refl else L[pick].transpose(0,1,3,2)
            maps=[]
            for j in range(3):maps.append(findmaps(D[j],A[j],D[(j-1)%3],A[(j-1)%3]))
            print('orientation',pick,refl,'candidate maps',list(map(len,maps)),flush=True)
            fixed=[]
            for j in range(3):
                U=tomod(D[j]);A1=tomod(A[j])
                DD={norm(x):k for k,x in enumerate(A1)};assert len(DD)==48
                out={}
                for a,(G,J,GQ) in enumerate(maps[j]):
                    X=G@U
                    for b,(H,K,HQ) in enumerate(maps[(j+1)%3]):
                        Y=(X@K)%P
                        z=tuple(DD.get(norm(x),-1)for x in Y)
                        if -1 not in z:out.setdefault(z,[]).append((a,b))
                fixed.append(out)
            for x in set(fixed[0])&set(fixed[1])&set(fixed[2]):
                for a,b in fixed[0][x]:
                    for c,f in fixed[1][x]:
                        if c!=b or (f,a) not in fixed[2][x]:continue
                        GX=[maps[k][i][2]for k,i in enumerate((a,b,f))];IX=[x0.inv()for x0 in GX]
                        ratios=[]
                        for i,j in enumerate(x):
                            r=[]
                            for k in range(3):
                                y=GX[k]*Matrix(D[k,i])*IX[(k+1)%3]
                                z=Matrix(A[k,j])
                                h=next(l for l,v in enumerate(z)if v)
                                q=y[h]/z[h]
                                if y!=q*z:break
                                r.append(q)
                            if len(r)!=3 or r[0]*r[1]*r[2]!=1:break
                            ratios.append(r)
                        if len(ratios)!=48:continue
                        doc=dict(orientation=pick,transpose_each=refl,base_Li_parameter='1/4',
                                 term_permutation=x,physical_gauges=[list(map(str,g))for g in GX],
                                 atom_factor_ratios=[list(map(str,r))for r in ratios],exact='yes')
                        d=json.dumps(doc,indent=2)+'\n';Path('audit-D876-LiWangHu-accurate-orbit-match.json').write_text(d)
                        print(hashlib.sha256(d.encode()).hexdigest(),pick,refl,flush=True)
                        return
    print('No exact match',flush=True)
if __name__=='__main__':main()

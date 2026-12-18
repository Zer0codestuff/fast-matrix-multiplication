"""Leading-degree Koszul flattening obstruction to arbitrary 3-defective-term packet."""
from pathlib import Path
from itertools import product, permutations
import contextlib,io,json,math
with contextlib.redirect_stdout(io.StringIO()):
 from packet_principal_rank2 import Q, items, h, IDS
def mat(T,axis):
    b,c=(axis+1)%3,(axis+2)%3
    K=[[0]*9 for _ in range(9)]
    wedge=[(0,1),(0,2),(1,2)]
    for aa in product(range(3),repeat=3):
        q=T[aa]
        if q:
            for j in range(3):
                if j==aa[axis]:continue
                pair=tuple(sorted((j,aa[axis])))
                s=1 if aa[axis]<j else -1
                K[3*wedge.index(pair)+aa[c]][3*j+aa[b]]+=s*q
    return K
C=list(product(range(3),repeat=3))
def xtensor(j,m=1):
 return {a:m*Q[0][j][a[0]]*Q[1][j][a[1]]*Q[2][j][a[2]] for a in C}
P=xtensor(0,int(9*items[0][0]))
R={a:0 for a in C}
for j in range(1,4):
 x=xtensor(j,int(3*items[j][0]))
 for a in C:R[a]+=x[a]
def rref(M):
    M=[[v%3 for v in x] for x in M];k=0;piv=[];ri=list(range(len(M)))
    for i in range(len(M[0])):
        ind=next((j for j in range(k,len(M)) if M[j][i]),None)
        if ind is None:continue
        M[ind],M[k]=M[k],M[ind];ri[ind],ri[k]=ri[k],ri[ind]
        g=M[k][i]
        M[k]=[g*z%3 for z in M[k]]
        for j in range(k+1,len(M)):
            x=M[j][i]
            M[j]=[(a-x*b)%3 for a,b in zip(M[j],M[k])]
        k+=1;piv.append(i)
    return dict(rank=k,basis_rows=ri[:k],basis_cols=piv)
def det(M):
    n=len(M)
    return sum((-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
        * math.prod(M[i][p[i]] for i in range(n)) for p in permutations(range(n)))
rows=[]
for ax in range(3):
    K=mat(P,ax);L=mat(R,ax)
    row=[i for i in range(9) if not any(K[i])]
    col=[j for j in range(9) if not any(z[j] for z in K)]
    assert len(row)==len(col)==7
    A=[[L[i][j] for j in col] for i in row]
    s=rref(A)
    r0=[i for i in range(9) if i not in row]
    c0=[j for j in range(9) if j not in col]
    ru=[row[i] for i in s['basis_rows']];cu=[col[i] for i in s['basis_cols']]
    rr,cc=r0+ru,c0+cu
    p0=det([[K[i][j] for j in c0] for i in r0]);assert p0%3
    d0=det([[L[i][j] for j in cu] for i in ru]);assert d0%3
    d1=det([[K[i][j]+3*L[i][j] for j in cc] for i in rr])
    g=len(ru)
    # This quotient modulo 3 is unchanged by any perturbation 9*H.
    assert d1//3**g%3==p0*d0%3 and d1%3**g==0
    rows.append(dict(axis=ax,zero_base_rows=row,zero_base_cols=col,leading_rank=s['rank'],
        leading_basis_rows=ru,leading_basis_cols=cu,subleading=A,
        full_minor_rows=rr,full_minor_cols=cc,example_det=d1,division_order=g,unit_mod_3=d1//3**g%3))
out=dict(packet=IDS,sha=h,rows=rows)
Path('packet_koszul_result.json').write_text(json.dumps(out,indent=2)+'\n')
print(out)

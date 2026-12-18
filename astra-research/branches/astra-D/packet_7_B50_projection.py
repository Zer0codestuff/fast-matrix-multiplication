"""Can the seven-packet expose the only next V50 line without additional products?"""
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as Q
import contextlib,io,json,math
from verify_tensor import read
from invariant_gauge import val3,norm
with contextlib.redirect_stdout(io.StringIO()):
 from packet_external_lines import span,decompose
from sympy import Matrix, Rational
F=Path('FMM-D13-313-35-dirty-scheme.json');_,data,_,_,h=read(F)
I=[65,117,147,306,287,270,71];T=[norm(f,w) for w,*f in data]
def coordinate(A,V):
    return [Rational(A.get(i,'0')) for i in range(len(V))]
A=[];K=[]
for j in range(3):
    _,r=span([T[i][1][j] for i in I])
    G=[T[I[i]][1][j] for i in r];R=span(G)[0]
    A.append([coordinate(decompose(T[i][1][j],R),G) for i in I])
    K.append((G,R))
line=coordinate(decompose([(50,1)],K[1][1]),K[1][0])
Q0=Matrix.hstack(*Matrix([line]).nullspace()).T
A[1]=[list(Q0*Matrix(q)) for q in A[1]]
D=list(map(lambda x:len(x[0]),A))
O={z:sum(Rational(T[j][0])*A[0][i][z[0]]*A[1][i][z[1]]*A[2][i][z[2]] for i,j in enumerate(I)) for z in product(*(range(d) for d in D))}
P=65521
def unit(x):
    return int(x.p)*pow(int(x.q),-1,P)%P
def rankp(A):
    B=[list(map(unit,u)) for u in A];N=len(B[0]);j0=0;rows=list(range(len(B)));cols=[]
    for i in range(N):
        j=next((k for k in range(j0,len(B)) if B[k][i]),None)
        if j is None:continue
        B[j],B[j0]=B[j0],B[j];rows[j],rows[j0]=rows[j0],rows[j]
        z=pow(B[j0][i],-1,P)
        for k in range(j0+1,len(B)):
            if not B[k][i]:continue
            u=B[k][i]*z%P
            B[k][i:]=[(b-u*a)%P for a,b in zip(B[j0][i:],B[k][i:])]
        cols.append(i);j0+=1
        if j0==len(B):break
    return j0,rows[:j0],cols
out=[]
for ax,n in enumerate(D):
    b,c=(ax+1)%3,(ax+2)%3
    for p in range(n):
        U=list(combinations(range(n),p))
        V={a:i for i,a in enumerate(combinations(range(n),p+1))}
        A0=[[Rational(0)]*(len(U)*D[b]) for _ in range(len(V)*D[c])]
        for t,w in O.items():
            if w:
                for j,u in enumerate(U):
                    if t[ax] in u:continue
                    v=V[tuple(sorted((*u,t[ax])))];sgn=(-1)**sum(x<t[ax] for x in u)
                    A0[v*D[c]+t[c]][j*D[b]+t[b]]=sgn*w
        rank,r,cols=rankp(A0);d0=math.comb(n-1,p)
        out.append(dict(axis=ax,wedge=p,rank_mod_prime=rank,prime=P,per_atom=d0,
            lower=math.ceil(rank/d0),minor_rows=r,minor_cols=cols))
Q1=dict(sha=h,packet=I,axis=1,removed_basis_vector_index=50, removed_coordinates=list(map(str,line)),local_shape=D,rows=out)
Path('packet_7_B50_projection_result.json').write_text(json.dumps(Q1,indent=2)+'\n')
print(D,[(x['axis'],x['wedge'],x['rank_mod_prime'],x['lower']) for x in out])

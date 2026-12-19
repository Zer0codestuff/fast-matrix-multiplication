"""Read-only incidence/rank check on E's exact F42 high channels (no F42 writes)."""
from pathlib import Path
from itertools import product,accumulate
from fractions import Fraction as F
import json,sys,time
from sympy import Matrix
from flint import fmpq_mat
HERE=Path(__file__).resolve().parent
E=HERE.parent/'astra-E';sys.path.insert(0,str(E))
from F33_p7_pencil_atlas import source,C
from F35_p7_pencil_uneven_ab import native_axes

def run(name):
    t0=time.monotonic();J=json.loads(Path(name).read_text());z=min(J['results'],key=lambda t:t['rank'])
    q,f,N,Q,W,_=source();r=J['axis_cut'];Z=J['widths'];shape=tuple(J['shape']);base=shape[2]//7;O=[list(accumulate((0,*U)))for U in Z]
    G=[C(Matrix(g).tolist())for g in (*J['axes'],z['gauge'])];I=[g.inv()for g in G]
    T=[(I[0]*A*G[1],I[1]*B*G[2],I[2]*V*G[0])for A,B,V in N]
    axes=native_axes([*J['axes'],z['gauge']],N,Q,Z);ans=[]
    for (i,j),(a,b),(B0,C0),d0 in zip(Q,axes,z['factorization'],z['new_ranks'],strict=True):
        F0=C(B0);S0=C(C0)if d0 else fmpq_mat(0,r*2)
        A0=T[i][0]/W[i];assert T[j][0]/W[j]==A0
        B1=[I[1]*C([[F0[x*r+y,h]for y in range(r)]for x in range(4)])for h in range(d0)]
        C1=[C([[S0[h,2*y+x]for x in range(2)]for y in range(r)])*G[0]for h in range(d0)]
        def emb(k,M,x,y,s=1):
            t=(k+1)%3
            return tuple(sorted((((O[k][a]+x)*shape[t]+O[t][b]+y,F(str(M[a,b]))*s)for a,b in product(range(M.nrows()),range(M.ncols()))if M[a,b] and x<Z[k][a] and y<Z[t][b])))
        H=a,b,2*base+d0; B=[];D=[]
        for h in (i,j):
            for y in range(base):
                B.append([emb(1,T[h][1],x,y)for x in range(b)]);D.append([emb(2,T[h][2],y,x,F(str(W[h])))for x in range(a)])
        for X,Y in zip(B1,C1,strict=True):
            B.append([emb(1,X,x,base)for x in range(b)]);D.append([emb(2,Y,base,x)for x in range(a)])
        V=(tuple(emb(0,A0,x,y)for x,y in product(range(a),range(b))),tuple(B[h][x]for x,h in product(range(b),range(H[2]))),tuple(D[h][x]for h,x in product(range(H[2]),range(a))))
        R=[]
        for k,M in enumerate(V):
            p,q=H[k],H[(k+1)%3]
            Rs=[]
            for side in range(2):
                count=p if side==0 else q
                total=q if side==0 else p
                profiles=[]
                for x in range(count):
                    Y=[dict(M[x*q+y]if side==0 else M[y*q+x])for y in range(total)]
                    U=sorted({i for K in Y for i in K})
                    K=C([[K.get(u,0)for u in U]for K in Y]) if U else fmpq_mat(total,0)
                    rc=K.rank();z0=sum(not Y0 for Y0 in Y)
                    if rc<total:profiles.append(dict(axis_index=x,ambient=total,rank=rc,structural_zero=z0))
                Rs.append(profiles)
            R.append(Rs)
        ans.append(dict(group=[i,j],shape=H,high_rank=d0,empty_coefficients=[sum(not Y for Y in S)for S in V],row_col_kernel_profiles=R))
    out=dict(source=z.get('basis'),shape=shape,groups=ans,relevant=[U for U in ans if U['shape'][0]%2 and sorted(U['shape'])[:2]==[22,22]or sorted(U['shape'])==[22,23,23]],secs=time.monotonic()-t0)
    (HERE/'B-E35-F42-ROW-COLUMN-INCIDENCE-AUDIT.json').write_text(json.dumps(out,indent=2)+'\n')
    print([(w['group'],w['shape'],w['empty_coefficients'],sum(len(q)for Q in w['row_col_kernel_profiles']for q in Q))for w in out['relevant']],flush=True)
if __name__=='__main__':run(sys.argv[1])

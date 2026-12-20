"""One-variable jets of small F37 packets on exact five-chart points."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from flint import nmod_mat
import numpy as np
from scout_DPS48_five_chart_residual_transport import choose
from scout_DPS48_five_chart_arithmetic import A,B,C,evaluate
from scout_DPS48_mixed_intertwiner import load
from scout_DPS48_F37_curve_arithmetic import ref,values
from construct_DPS48_partial_projector_curve import term
import json,time,sys
def fm(z,p):u=F(z);return u.numerator*pow(u.denominator,-1,p)%p
def R0(p,n,o):
    H=json.loads(Path('DPS48-FIVE-PARAMETER-CHART-EXACT.json').read_bytes());Q=H['samples'][n];s=tuple(map(F,Q['parameters']))
    V=[evaluate(M,s[:4],s[4],a)for a,M in enumerate((A,B,C))]
    out=[];tt=time.monotonic();base=[term(W)for W in zip(*ref,strict=True)]
    for j,(name,W) in enumerate(list(load())[:4]):
        Z=values(W,F(2,7));L=[i for i,R in enumerate(zip(*Z,strict=True))if term(R)!=base[i]]
        co=[choose([V[a][j]for j in L])for a in range(3)];D=[len(Y)for Y in co];fr=[[[fm(V[a][j][k],p)for k in co[a]]for j in L]for a in range(3)]
        M=sum(len(L)*v for v in D);row=list(product(*(range(d)for d in D)));G=np.zeros((len(row),M),dtype=np.int64)
        idx=[i for i,d in enumerate(D)]
        begin=(0,D[0]*len(L),(D[0]+D[1])*len(L));I=lambda a,r,i:begin[a]+D[a]*r+i
        for ell,t in enumerate(row):
            for r in range(len(L)):
                x,y,z=[fr[a][r][t[a]]for a in range(3)]
                G[ell,I(0,r,t[0])]=y*z%p;G[ell,I(1,r,t[1])]=x*z%p;G[ell,I(2,r,t[2])]=x*y%p
        fixed=set(I(a,r,next(i for i,v in enumerate(R)if v))for a in range(2)for r,R in enumerate(fr[a]));C0=[i for i in range(M)if i not in fixed]
        X=G[:,C0];R,k=nmod_mat(X.tolist(),p).rref();assert len(C0)-k==1
        pc=[next(j0 for j0 in range(len(C0))if R[i,j0])for i in range(k)]
        fr0=next(i for i in range(len(C0))if i not in pc);T1=np.zeros(M,dtype=np.int64);T1[C0[fr0]]=1
        for i,k0 in enumerate(pc):T1[C0[k0]]=(-int(R[i,fr0]))%p
        cc=[C0[j0]for j0 in pc];J1=G[:,cc];R,u=nmod_mat(J1.T.tolist(),p).rref();assert u==k
        rr=[next(j0 for j0 in range(len(row))if R[i,j0])for i in range(k)];U=np.asarray(nmod_mat(J1[rr].tolist(),p).inv().tolist(),dtype=np.int64)
        V0=[np.asarray(z,dtype=np.int64)for z in fr]
        def split(W):return [W[begin[a]:begin[a]+D[a]*len(L)].reshape((len(L),D[a]))for a in range(3)]
        V1=split(T1);T=[V0,V1];O=[]
        for d in range(2,o+1):
            H0=np.zeros(D,dtype=np.int64)
            for x in range(d):
                for y in range(d-x+1):
                    z=d-x-y
                    if max(x,y,z)>=d:continue
                    H0=(H0+np.einsum('ri,rj,rk->ijk',T[x][0],T[y][1],T[z][2],optimize=True))%p
            rhs=(-H0.ravel())%p
            b0=U@rhs[rr]%p
            if np.any((J1@b0-rhs)%p):break
            W0=np.zeros(M,dtype=np.int64);W0[cc]=b0;T.append(split(W0))
        for V0 in T:O.append(np.concatenate([Q.ravel()for Q in V0]).tolist())
        E=dict(packet=j,slots=L,mode_dims=D,projected_coords=co,center=str(s),chart_free=C0[fr0],series=O,degree=len(O)-1)
        out.append(E);print(j,len(L),D,len(O)-1,time.monotonic()-tt,flush=True)
        Path(f'DPS48-FIVE-CHART-F37-GENERIC-FORMAL-s{n}-p{p}-d{o}.json').write_text(json.dumps(out,separators=(',',':'))+chr(10))
if __name__=='__main__':R0(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]))

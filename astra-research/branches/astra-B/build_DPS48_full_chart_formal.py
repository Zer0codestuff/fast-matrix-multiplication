"""Formal DPS rank48 curves through full tangent chart axes, checking all 4096 rows per grade."""
from pathlib import Path
from itertools import product
from flint import nmod_mat
from fractions import Fraction as F
import numpy as np
import sys,time,json
from reconstruct_DPS48_full_tangent import get_data,physical,mod_pivot

def run(name,prime,maxdeg,count=10,custom=None):
    J=json.loads(Path(f'DPS48-FULL-TANGENT-{name}-EXACT-QUOTIENT.json').read_bytes());K=[]
    F0,D=get_data(name);assert D==J['reference_common_denominator'];A,G,place=physical(F0);A=np.array(A,dtype=np.int64)%prime
    fixed=set(J['chart_fixed_indices']);cols=[i for i in range(2304)if i not in fixed];d=len(J['vectors'])
    for S in J['vectors']:
        v=[0]*2304
        for i,x in S:v[i]=int(x)%prime
        K.append(np.array(v,dtype=np.int64).reshape((3,48,16)))
    C0=Path(f'DPS48-FULL-JACOBIAN-INVERSE-{name}-p{prime}.npz')
    if C0.exists():
        I=np.load(C0);co=I['cols'].tolist();pr=I['rows'].tolist();inv=I['inverse'].astype(np.int64)
        M=A[:,co];n0=len(co)
    else:
        V0,n0,pc=mod_pivot(A[:,cols].tolist(),prime);del V0;assert n0==len(cols)-d
        co=[cols[i]for i in pc];V0,n1,pr=mod_pivot(A[:,co].T.tolist(),prime);del V0;assert n1==n0
        M=A[:,co];B=nmod_mat(M[pr].tolist(),prime).inv();inv=np.array(B.tolist(),dtype=np.int64);del B
        np.savez_compressed(C0,cols=np.asarray(co,dtype=np.uint16),rows=np.asarray(pr,dtype=np.uint16),inverse=inv.astype(np.uint16))
    del A
    print('inverse ready',name,prime,'rank',n0,flush=True)
    F0=np.array(F0,dtype=np.int64);U=tuple(co);carray=np.array(co,dtype=np.int64);rarray=np.array(pr,dtype=np.int64);F0%=prime
    coords=[tuple(int(i==j)for i in range(d))for j in range(d)]
    if custom:
        D=json.loads(Path(custom).read_bytes());coords=[tuple(map(int,v['coords']))for v in D['top']if v['changed_frozen']>0]
    K0=[sum(k*V for k,V in zip(q,K,strict=True))%prime for q in coords]
    name0=name+('-custom'if custom else '')
    def tensor(U):return np.einsum('ri,rj,rk->ijk',*U,optimize=True)
    all_axes=[];t0=time.monotonic()
    for a,S in enumerate(K0[:count]):
        V=[F0,S];first_failure=None;counts=[]
        for n in range(2,maxdeg+1):
            b=np.zeros((16,16,16),dtype=np.int64)
            for x in range(n):
                for y in range(n-x+1):
                    z=n-x-y
                    if max(x,y,z)>=n:continue
                    b+=tensor((V[x][0],V[y][1],V[z][2]));b%=prime
            b=(-b.reshape(4096))%prime
            w=(inv@b[rarray])%prime
            r=(M@w-b)%prime
            err=int(np.count_nonzero(r));print('axis',a,'order',n,'residual',err,'secs',time.monotonic()-t0,flush=True)
            if err:
                first_failure=dict(order=n,count=err,first_ten=[(int(i),int(r[i]))for i in np.flatnonzero(r)[:10]]);break
            W=np.zeros(2304,dtype=np.int64);W[carray]=w;V.append(W.reshape((3,48,16)));counts.append(int(np.count_nonzero(w)))
        all_axes.append(dict(axis=a,tangent_coords=coords[a],orders=len(V)-1,term_count=counts,failure=first_failure,series=[[(int(i),int(w[i]))for i in np.flatnonzero(w)]for w in (A0.reshape(2304)for A0 in V)]))
        O=dict(name=name,prime=prime,chart_pivots=co,chart_rows=pr,axes=all_axes,scope='formal series in fixed full chart setting all other pivot-free coordinate series to zero; failed axes may still integrate after curving in other free directions')
        Path(f'DPS48-FULL-CHART-FORMAL-{name0}-p{prime}-order{maxdeg}-count{count}.json').write_text(json.dumps(O,separators=(',',':'))+'\n')
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])if len(sys.argv)>4 else 10,sys.argv[5]if len(sys.argv)>5 else None)

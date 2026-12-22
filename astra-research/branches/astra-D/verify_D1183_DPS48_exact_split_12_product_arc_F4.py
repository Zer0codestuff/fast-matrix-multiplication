#!/usr/bin/env python3
"""Exact char2 split twelve-leaf arc by primitive specialization at the unramified prime."""
from pathlib import Path
src=Path('scout_D1182_DPS48_split_arc_F4_primitive_reduction.py').read_text()
exec(src[:src.index('D=[]')])
from flint import fq_default_ctx,fq_default_poly_ctx
from itertools import product
ctx=fq_default_ctx(2,2,'z')
pol=fq_default_poly_ctx(ctx)
z=ctx.gen();assert z*z+z+1==0
pot=lambda a:ctx(a&1)+(a>>1)*z
N=[];D=[];B=[];M=[]
for h,label in enumerate(Y['W']):
  vsum=0;ysum=0;scales=[]
  for a in range(3):
    f=Y['factors'][3*h+a]
    vals=primo(sum(f['num'],[])),primo(f['den'])
    vd=[cv(z,-vals[1])for z in f['den']]
    vn=[[cv(z,-vals[0])for z in row]for row in f['num']]
    on=min(ord0(z)for z in vn if any(z))
    od=ord0(vd)
    vsum+=vals[0]-vals[1];ysum+=on-od
    coef=lambda i,j: vn[i][j]if j<len(vn[i])else 0
    z0=[coef(i,on)for i in range(16)]
    r0=[cv(row[0])for row in f['num']]
    j=next(i for i,z in enumerate(z0)if z)
    moved=any(mm(z0[i],coef(j,s))!=mm(coef(i,s),z0[j])for i in range(16)for s in range(max(map(len,vn))))
    if moved:M.append((label,a))
    assert ref(z0)==ref(r0)
    dq=pot(vd[od]);assert dq
    fq=pot(z0[j])/pot(r0[j])/dq
    scales.append(fq)
    dn1=(0,1,3,2)[vd[od]]
    n=[[mm(x,dn1)for x in r[on:]]for r in vn]
    d=[mm(x,dn1)for x in vd[od:]]
    assert d[0]==1
    N.append(n);D.append(d);B.append(r0)
  assert vsum==ysum==0
  assert scales[0]*scales[1]*scales[2]==1
assert set(h for h,a in M)==set(Y['W'])
def pol0(L):return pol([pot(x)for x in L])
def mp(X):
 a=pol([1])
 for b in X:a*=b
 return a
L=[pol0(x)for x in D]
Q=mp(L)
A=[mp(L[i]for i in range(36)if i//3!=h)for h in range(12)]
U=[[pol0(z)for z in v]for v in N]
K=0
for i,j,k in product(range(16),repeat=3):
    z0=pol([0]);q0=0
    for h in range(12):
       v0,v1,v2=3*h,3*h+1,3*h+2
       z0+=A[h]*U[v0][i]*U[v1][j]*U[v2][k]
       q0^=mm(mm(B[v0][i],B[v1][j]),B[v2][k])
    assert z0==Q*pot(q0)
    K+=1
O=dict(field='F4, z²+z+1',encoding='a+2b represents a+bz',source_sha=sha256(p.read_bytes()).hexdigest(),
       W=Y['W'],norm_den=D,norm_num=N,old_factor_coeffs=B,moving_factors=M,all_polynomial_identities_exact=K,
       common_den_degree=Q.degree())
s=json.dumps(O,separators=(',',':'))+'\n';p=Path('verify-D1183-DPS48-exact-split-12-product-arc-F4.json');p.write_text(s)
print('split F4 exact',K,'max cleared degree',Q.degree(),'moving factor lines',len(M),sha256(s.encode()).hexdigest())

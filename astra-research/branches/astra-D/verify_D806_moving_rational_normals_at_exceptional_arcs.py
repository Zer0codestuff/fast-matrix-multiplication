#!/usr/bin/env python3
"""Verify exact moving normal covectors on D797 mixed and split-cycle pure arcs."""
from pathlib import Path
src=Path('verify_D795_Jacobian_and_conditional_gauges.py').read_text().split('X=modes')[0]
exec(src)
d=json.loads(Path('verify-D805-common-rotation-normal-split.json').read_text())
YY=[F(z) for z in d['all_common_invariant_base_Y']]
YS=[F(z) for z in d['special_common_invariant_base_Y']]
YE,YO=[[F(x) for x in z] for z in d['cycle_common_invariant_base_Y']]
YR=[a+b for a,b in zip(YE,YO)]
E12=((-1,-2),(2,1))
I=[[F(1),F(0)],[F(0),F(1)]]
def add(x,y):return [[a+b for a,b in zip(r,s)] for r,s in zip(x,y)]
def scale(a,c):return [[c*x for x in row] for row in a]
def rot(t):return mm(add(I,scale(E12,t)),inv(add(I,scale(E12,-t))))
def ts(a):return list(zip(*a))
def kr(a,b):return [x*y for x in a for y in b] # coefficient tensor of size4x4 in digit order
def gdo(T,G):
 return [flat(mm(mm(G[j],M(T[j])),inv(G[(j+1)%3]))) for j in range(3)]
def ctr(Y,G):
    bases=[]
    for j in range(3):
        q0=ts(inv(G[j]));q1=ts(G[(j+1)%3])
        bases.append([flat(mm(mm(q0,M([int(k==j0) for k in range(4)])),q1)) for j0 in range(4)])
    out=[F(0)]*64
    for a,b,c in product(range(4),repeat=3):
        if not Y[16*a+4*b+c]:continue
        for i,j,k in product(range(4),repeat=3):
            out[16*i+4*j+k]+=Y[16*a+4*b+c]*bases[0][a][i]*bases[1][b][j]*bases[2][c][k]
    return out
S=[[F(1),F(1,2)],[F(1,2),F(1)]]
Si=inv(S)
def coeff_grad(tt,j):
    U=[flat(mm(mm(S,M(t)),Si)) for t in tt]
    r=[sum(a*b for a,b in zip(u,t)) for u,t in zip(U,tt)]
    return [x*r[(j+1)%3]*r[(j+2)%3] for x in U[j]]
def contract(Y,tt,j):
    out=[F(0)]*4
    a,b=(j+1)%3,(j+2)%3
    for z in product(range(4),repeat=3):
        out[z[j]]+=Y[16*z[0]+4*z[1]+z[2]]*tt[a][z[a]]*tt[b][z[b]]
    return out

h0=[rot(F(1,7)),rot(F(-1,11)),rot(F(4,17))]
h1=[rot(F(-2,9)),rot(F(1,17)),rot(F(5,31))]
h2=[rot(F(3,10)),rot(F(8,19)),rot(F(-1,13))]
hr=[rot(F(-1,8))]*3
coh=[0,1,1,2,2,2,1]
NN=0
for cas in ['split-cycle pure','mixed-I','mixed-III']:
    def in_g(i):
        d=[rot(F(i+1,19))]*3
        if cas=='split-cycle pure':
            return [mm(a,b) for a,b in zip([h0,h1,h2][coh[i]],d)]
        if cas=='mixed-III' and i==0:return h0
        return d
    def out_g(j):
        if j==0 and cas=='mixed-I':return h1
        if j==0 and cas=='mixed-III':return hr
        return [I]*3
    mapping=[(Y,ctr(YY,H)) for Y,H in zip([YS,YE,YO],[h0,h1,h2])] if cas=='split-cycle pure' else (
                [(YY,YR),(ctr(YY,h1),YS)] if cas=='mixed-I' else [(YR,YY),(YS,ctr(YY,h0))])
    outs=[gdo(B[i],out_g(j)) for i,j in product(range(7),repeat=2)]
    ins=[gdo(B[j],in_g(i)) for i,j in product(range(7),repeat=2)]
    for (a,b),mode in product(zip(outs,ins),range(3)):
        pairs=[(contract(A,a,mode),contract(B0,b,mode)) for A,B0 in mapping]
        lhs,rhs=coeff_grad(a,mode),coeff_grad(b,mode)
        for t in range(16):
            outer,inner=divmod(t,4)
            assert sum(A[outer]*B0[inner] for A,B0 in pairs)==lhs[outer]*rhs[inner]
            NN+=1
out=dict(certified_exact_moving_normal_cases=['pure with common rotations and split balanced-cycle cosets','mixed I','mixed III'],
         coefficient_derivative_checks=NN,
         scope='These exact families and symmetric digit-swapped analogues. No claim for general unbalanced pure conditional rotations.')
Path('verify-D806-moving-rational-normals-at-exceptional-arcs.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))

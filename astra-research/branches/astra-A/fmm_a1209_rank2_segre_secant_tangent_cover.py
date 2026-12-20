"""Rank-2 mod-two points of L23 and exact rational two-ruling linear families."""
import collections,itertools,json,math
from pathlib import Path
import numpy as np
import sympy as sp
from flint import nmod_mat
G=json.load(open('FMM-A1162-saturated-segre-1-a.json'))
F=json.load(open('FMM-A1173-complete-rational-segre-family-arrangement.json'))
L=G['lattice_basis'];n=len(L);d,e=15,11
B=sp.Matrix(L).T
I=list(B.T.rref()[1]);Bi=B[I,:].inv()
def dy(u,v):return (sp.Matrix(u)*sp.Matrix(v).T).reshape(d*e,1)
def cc(V):return sp.Matrix.hstack(*V)
def mb(V):return sum(1<<j for j,t in enumerate(V)if int(t)&1)
def bits(x):
    while x:
        a=x&-x;yield a.bit_length()-1;x^=a
def bt(V):
    Z=[0]
    for v in V:Z+=[x^v for x in Z]
    return Z
def sat(M):
    def prim(x):
        D=math.lcm(*(int(t.q)for t in x));u=[int(t*D)for t in x]
        g=math.gcd(*u);assert g
        return [v//g for v in u]
    D=[prim(M[:,j])for j in M.rref()[1]]
    while nmod_mat(D,2).rank()<len(D):
        N,k=nmod_mat(D,2).transpose().nullspace();assert k
        J=[j for j in range(len(D))if int(N[j,0])]
        rt=tuple(sum(D[j][w]for j in J)for w in range(M.rows))
        assert any(rt)and not any(x%2 for x in rt)
        D[J[-1]]=[x//2 for x in rt]
    return D
V=[cc([dy(u,v)if k==0 else dy(v,u)for v in D])for k,u,D in F['families']]
V += [dy(u,v)for u,v in F['isolated']]
MV=[Bi*T[I,:]for T in V]
D={}
cover=collections.defaultdict(list)
for i,j in itertools.combinations_with_replacement(range(len(MV)),2):
    H=sat(MV[i].row_join(MV[j]))
    assert len(H)<=6
    D[i,j]=H
    for z in bt(list(map(mb,H)))[1:]:cover[z].append((i,j,len(H)))
print('binary coverage from all rational secant ruling sums',len(cover),flush=True)
B2=np.array(L,dtype=np.int64).reshape(n,d,e)%2
I0=list(itertools.combinations(range(d),2));J0=list(itertools.combinations(range(e),2))
O=[];cnt=collections.Counter()
for row in open('FMM-A1176-binary-rank2-raw.txt'):
    z,k=map(int,row.split())
    if k!=2:continue
    M=B2[list(bits(z))].sum(axis=0)%2
    ij=next((i,j)for i,j in itertools.product(I0,J0)if int(M[i[0],j[0]]*M[i[1],j[1]]-M[i[0],j[1]]*M[i[1],j[0]])&1)
    i,j=map(list,ij);i0=[h for h in range(d)if h not in i];j0=[h for h in range(e)if h not in j]
    P=M[np.ix_(i,j)]
    A=np.array([[P[1,1],P[0,1]],[P[1,0],P[0,0]]],dtype=np.int64)
    U=M[np.ix_(i0,j)]@A%2
    V=A@M[np.ix_(i,j0)]%2
    assert not np.any((M[np.ix_(i0,j0)]-U@M[np.ix_(i,j0)])%2)
    dM=(B2[:,i0][:,:,j0]+B2[:,i0][:,:,j]@V+U@B2[:,i][:,:,j0]+U@B2[:,i][:,:,j]@V)%2
    K=n-nmod_mat(dM.reshape(n,-1).tolist(),2).rank()
    C=sorted(cover.get(z,[]),key=lambda t:(-t[-1],t[:2]))
    v=C[0][-1] if C else 0
    assert v<=K
    ok=v==K
    cnt[K,v]+=1
    O.append(dict(mask=z,tangent=K,covered_dim=v,pure_secant_complete=ok,best=C[:1],all=C))
print('tangent dimension, best rational secant dimension',sorted(cnt.items()),flush=True)
print('complete local linear families',sum(x['pure_secant_complete']for x in O),
      'outside all binary secants',sum(not x['covered_dim']for x in O),flush=True)
with Path('FMM-A1209-rank2-rational-secant-tangent-cover.json').open('x')as file:
    json.dump(dict(stats=[[list(k),v]for k,v in sorted(cnt.items())],
                   rank2_residues=O,secant_lattices=[[list(k),v]for k,v in D.items()]),file,separators=(',',':'));file.write('\n')

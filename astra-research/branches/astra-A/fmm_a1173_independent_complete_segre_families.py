"""Independent exact replay using FLINT row matrices and enumeration of right
codewords (A1162 used Gray-code enumeration on the left). Output the exact
projective family arrangement over Q; classifies Q2-points as well."""
import itertools,json,math
from pathlib import Path
from flint import fmpz_mat,nmod_mat
G=json.load(open('FMM-A1162-saturated-segre-1-a.json'))
F=json.load(open('FMM-A1172-all-center-pure-family-certificate.json'))
Z=json.load(open('FMM-A1163-merged-saturated-segre-bank-1.json'))
L=G['lattice_basis']; original=Z['bank'][:Z['old_bank_size']]
def out(u,v):return [a*b for a in u for b in v]
def vbit(m,k):return [m>>j&1 for j in range(k)]
def mb(v):return sum(1<<j for j,x in enumerate(v)if int(x)%2)
d,e=map(len,F['fibres'][0]['center']);n=d*e
def rank(V,m=None):
    if not len(V):return 0
    return nmod_mat(V,m).rank() if m else fmpz_mat(V).rank()
Lrank=len(L)
assert rank(L+ [out(u,v)for u,v in original])==Lrank==rank([out(u,v)for u,v in original])
A=nmod_mat(L,2)
N,c=A.nullspace()
assert c==n-Lrank
Q=[[int(N[i,j])for i in range(n)]for j in range(c)]
Qz=G['annihilator']
assert fmpz_mat(Qz)*fmpz_mat(L).transpose()==fmpz_mat(c,Lrank)
assert rank(Qz)==c
I=[[[z[i*e+j]for i in range(d)]for z in Q] for j in range(e)]
def add(X,Y):
    return [[x^y for x,y in zip(a,b)]for a,b in zip(X,Y)]
def exact_family(a,b):
    return [out(a,f)for f in b]
def contraction(N,u,v):
    assert (u is None)!=(v is None)
    if u is not None:
        return [[sum(x[i*e+j]*u[i]for i in range(d))for j in range(e)]for x in N]
    return [[sum(x[i*e+j]*v[j]for j in range(e))for i in range(d)]for x in N]
def projcan(x):
    g=math.gcd(*x)
    if next(u for u in x if u)<0:g=-g
    return tuple(int(y)//g for y in x)
def binary_nonzero(B):
    K=[0]
    for v in B: K += [w^v for w in K]
    return K[1:]
def rational_null(N):
    J,k=fmpz_mat(N).nullspace()
    return [projcan([J[i,j]for i in range(J.nrows())]) for j in range(k)]
def d2(N,X):
    M=nmod_mat(N,2)
    return list(M*nmod_mat(len(X),1,X,2))
r0=[]
g0=0
X0=[[0]*d for _ in Q]
for x in range(1,1<<e):
    g=x^(x>>1)
    j=(g^g0).bit_length()-1;g0=g
    X0=add(X0,I[j])
    N,c0=nmod_mat(X0,2).nullspace()
    if not c0:continue
    for m in binary_nonzero([mb([N[i,j]for i in range(d)])for j in range(c0)]):r0.append((m,g))
assert len(r0)==42==len(set(r0)) and set(r0)=={tuple(a['residue'])for a in F['fibres']}
D={};S=set();dims={}
for seed in F['fibres']:
    u,v=seed['center'];i,j=seed['pivots']
    assert [mb(u),mb(v)]==seed['residue'] and u[i]%2 and v[j]%2
    assert not any(sum(a*b for a,b in zip(row,out(u,v)))for row in Qz)
    Pa,Pb=seed['left_pure_basis'],seed['right_pure_basis']
    Qa=contraction(Qz,None,v);Qb=contraction(Qz,u,None)
    assert all(not x[i]for x in Pa)and all(not y[j]for y in Pb)
    assert not any(sum(a*b for a,b in zip(row,x))for row in Qa for x in Pa)
    assert not any(sum(a*b for a,b in zip(row,x))for row in Qb for x in Pb)
    pa,pb=len(Pa),len(Pb)
    assert rank([u]+Pa,2)==pa+1==d-rank(Qa)
    assert rank([v]+Pb,2)==pb+1==e-rank(Qb)
    J=[r[:i]+r[i+1:]+s[:j]+s[j+1:] for r,s in zip(contraction(Q,None,v),contraction(Q,u,None))]
    Jt=list(zip(*J))
    r=rank(J,2)
    assert d+e-2-r==pa+pb
    Xs=binary_nonzero(list(map(mb,Pa)));Ys=binary_nonzero(list(map(mb,Pb)))
    for q,t in itertools.product(Xs,Ys):
        Y=d2(Q,out(vbit(q,d),vbit(t,e)))
        assert rank([*Jt,Y],2)==r+1
    for side,fix,Vary in [(0,u,contraction(Qz,u,None)),(1,v,contraction(Qz,None,v))]:
        fix=projcan(fix);key=(side,fix)
        V=rational_null(Vary)
        assert len(V)==(pb if side==0 else pa)+1
        if key in D:assert D[key]==V
        elif len(V)>1:D[key]=V
    S.add((projcan(u),projcan(v)))
    dims[(pa,pb)]=dims.get((pa,pb),0)+1
def covered(u,v):
    return any(fix==(u if side==0 else v)and rank(B+[v if side==0 else u])==len(B)
               for (side,fix),B in D.items())
isolated=sorted((u,v)for u,v in S if not covered(u,v))
families=sorted((side,fix,V)for(side,fix),V in D.items())
print('residues',len(r0),'dimension pattern',sorted(dims.items()),flush=True)
print('families',[(s,len(V))for s,_,V in families],'isolated',len(isolated),flush=True)
with Path('FMM-A1173-complete-rational-segre-family-arrangement.json').open('x')as file:
    json.dump(dict(Lrank=Lrank,residues=sorted(r0),families=families,isolated=isolated,
                   dimensions=[[list(k),v]for k,v in sorted(dims.items())]),file,separators=(',',':'));file.write('\n')

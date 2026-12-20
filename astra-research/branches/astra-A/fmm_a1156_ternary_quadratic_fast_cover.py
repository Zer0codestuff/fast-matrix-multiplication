"""Three missing slice directions: Veronese rank and exact commuting-pencil obstruction."""
import argparse,collections,functools,itertools,json,random,time
from pathlib import Path
import numpy as np
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--trials',type=int,default=150)
p.add_argument('--start',type=int,default=0);p.add_argument('--end',type=int,default=10000);p.add_argument('--tag',required=True);p.add_argument('--input',default='FMM-A1145-near-affine-transverse-flats-1.json');a=p.parse_args()
deadline=time.monotonic()+a.seconds
Z=json.load(open('FMM-A1111-expanded-cross-packet-bank-1.json'));B=Z['bank'];d0,d1=map(len,B[0])
X=json.load(open(a.input));C=X['candidates']
IJ=list(itertools.combinations_with_replacement(range(3),2))
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def write(M):return [[str(x)for x in r]for r in M.tolist()]
def mod(M,p=103):return np.array([[int(sp.numer(x))*pow(int(sp.denom(x))%p,-1,p)%p for x in row]for row in M.tolist()],dtype=np.int64)
def rankM(T):return flint.nmod_mat((T%103).tolist(),103).rank()
@functools.lru_cache(maxsize=6000)
def ann(side,J):
    M=flint.fmpz_mat([B[j][side]for j in J]);U,r=M.nullspace()
    Q=[[int(U[i,j])for i in range(U.nrows())]for j in range(r)]
    return Q,np.array([[x%103 for x in row]for row in Q],dtype=np.int64).reshape(r,(d0,d1)[side])
def coeff(G,i,j,k,l):
    row=[]
    for a,b in IJ:
        t=G[a][i,k]*G[b][j,l]-G[a][i,l]*G[b][j,k]
        if a!=b:t+=G[b][i,k]*G[a][j,l]-G[b][i,l]*G[a][j,k]
        row.append(t)
    return row
def exact(G,P,Q,positions):
    i,j,k,l=positions;P=sp.Matrix([P[i],P[j]]);Q=sp.Matrix([Q[k],Q[l]])
    return sp.Matrix(1,6,coeff([P*v*Q.T for v in G],0,1,0,1))
def pencil(rows):
    T=sp.Matrix.vstack(*rows);N=T.nullspace();assert len(N)==3
    K=[]
    for b in N:
        X=sp.zeros(3)
        for k,(i,j) in enumerate(IJ):X[i,j]=X[j,i]=b[k]
        K.append(X)
    A=None;F=None
    for v in itertools.product((0,1,-1,2),repeat=3):
        q=sum((a*X for a,X in zip(v,K)if a),sp.zeros(3))
        if q.det():A=q;F=v;break
    if A is None:return dict(kind='no-invertible-symmetric-form')
    W=[B*A.inv()for B in K]
    for i,j in itertools.combinations(range(3),2):
        N=W[i]*W[j]-W[j]*W[i]
        if any(N):return dict(kind='noncommuting-symmetric-pencil',normalizer=F,pair=(i,j),commutator=write(N))
    return None
def verify(j):
    U=C[j];I=tuple(U['bank_indices']);assert len(I)==17
    V=list(map(read,(U['missing_slice'],U['second_missing_slice'],U['third_missing_slice'])));vm=list(map(mod,V))
    rng=random.Random(277173+317*j)
    actual=[];m0=[];proof=None;n=0;tested=set();rows=[];basic=[];testedpencil=False;Bmod={}
    for _ in range(a.trials):
        if time.monotonic()>deadline:break
        J=tuple(sorted(rng.sample(I,rng.choice((7,8,9,10,11,12)))));K=tuple(v for v in I if v not in J)
        if J in tested:continue
        tested.add(J);A,P=ann(0,J);D,Q=ann(1,K)
        if P.shape[0]<2 or Q.shape[0]<2:continue
        n+=1;G=[P@v@Q.T%103 for v in vm]
        if len(Bmod)==3 and n>=6 and not testedpencil:
            actual=[exact(V,a0,d0,pos)for _,a0,d0,pos in basic];proof=pencil(actual);testedpencil=True
            if proof:break
        for i,k in itertools.combinations(range(G[0].shape[0]),2):
          for a0,b in itertools.combinations(range(G[0].shape[1]),2):
            pos=(i,k,a0,b);g=np.array(coeff(G,*pos),dtype=np.int64)%103
            if not np.any(g):continue
            e=list(map(int,g))
            for z in range(6):
                if not e[z]:continue
                if z not in Bmod:
                    c=pow(e[z],-1,103);Bmod[z]=[(x*c)%103 for x in e]
                    basic.append((J,A,D,pos));break
                b0=Bmod[z];q=e[z];e=[(a-q*b)%103 for a,b in zip(e,b0)]
            if len(Bmod)==4:
                proof=dict(kind='four-independent-ternary-minors');break
          if proof:break
        if proof:break
    actual=[exact(V,a0,d0,pos)for _,a0,d0,pos in basic]
    if len(actual)==3 and proof is None:proof=pencil(actual)
    if len(actual)==4:assert sp.Matrix.vstack(*actual).rank()==4
    rows=[dict(split_A_bank_indices=J,left=A,right=D,minor=pos,quadratic=write(f))for (J,A,D,pos),f in zip(basic,actual)]
    print(j,n,len(actual),proof and proof['kind'],flush=True)
    return dict(index=j,bank_indices=I,tries=n,proof=proof,witness_rows=rows)
out=[]
for j in range(a.start,min(len(C),a.end)):
    if time.monotonic()>deadline:break
    out.append(verify(j))
with Path(f'FMM-A1156-three-slope-cover-{a.tag}.json').open('x')as file:json.dump(out,file,separators=(',',':'));file.write(chr(10))
print('TOTAL',len(out),sum(bool(z['proof'])for z in out),ann.cache_info(),flush=True)

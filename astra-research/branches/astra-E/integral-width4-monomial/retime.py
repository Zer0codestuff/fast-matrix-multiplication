#!/usr/bin/env python3
"""Try to discard the sole binomial's one monomial by retiming signed Laurent supports."""
from pathlib import Path
from itertools import product, permutations
from collections import defaultdict, Counter
import ast,json,math,sys
from fractions import Fraction
from scipy.optimize import linprog
import numpy as np
P=Path(__file__).absolute().parent
S=P.parents[1]/'astra-C'/'fmm_C982_F747_koszul_upper_replay.py'
def parse(s):
    return [tuple(map(int,t.split(",")))for t in s.split()]
def word():
    M=ast.parse(S.read_text());A={}
    for t in M.body:
        if isinstance(t,ast.Assign)and len(t.targets)==1 and isinstance(t.targets[0],ast.Name)and t.targets[0].id in ('As','Bs','Cs'):
            A[t.targets[0].id]=ast.literal_eval(t.value)
    L=[[parse(a),parse(b),[]]for a,b in zip(A['As'],A['Bs'])]
    for c,ss in A['Cs'].items():
        for r,e,s in parse(ss):L[r-1][2].append((c,e,s))
    return L
W=word()
F=[];I=[]
for r,X in enumerate(W):
    L=[]
    for a,T in enumerate(X):
        K=[]
        for i,e,s in T:
            K.append(len(F))
            F.append(dict(term=r+1,leg=a,entry=i,degree=e,sign=s))
        L.append(K)
    I.append(L)
G=defaultdict(list)
TARGET={(10*i+k,10*k+j,10*i+j)for i,j,k in product(range(1,5),range(1,3),range(1,3))}
for T in I:
    for U in product(*T):
        data=[F[u]for u in U];coord=tuple(f['entry']for f in data)
        e=sum(f['degree']for f in data);s=math.prod(f['sign']for f in data)
        G[coord,e].append((U,s))
def x(T):
    D=np.zeros(len(F),dtype=int)
    D[list(T)]=1
    return D
def exact(K,skip=()):
    Out=Counter()
    for (q,E),atoms in G.items():
        for U,s in atoms:
            if not any(i in skip for i in U):
                v=sum(K[i]for i in U)
                Out[q,v]+=s
    got={(q,E):s for (q,E),s in Out.items()if s and E<=0}
    assert got=={(q,0):1 for q in TARGET},(got.keys()-{(q,0)for q in TARGET})
    return sum(s!=0 for s in Out.values()),max(v for(q,v),s in Out.items() if s)

def attempt(skip,mode=0):
    options=[];pos=[]
    for (q,E),A in G.items():
        if E>0:
            pos.extend(x(T) for T,s in A if skip not in T)
            continue
        p=[T for T,s in A if s==1];m=[T for T,s in A if s==-1]
        g=int(q in TARGET and E==0)
        assert len(p)-len(m)==g
        L=[]
        for Q in permutations(p):
            Eq=[(x(u)-x(v))for u,v in zip(Q,m)if (skip not in u and skip not in v)]
            Po=[x(v if skip in u else u)for u,v in zip(Q,m)if (skip in u)^(skip in v)]
            if g:
                if skip in Q[-1]:continue
                Eq.append(x(Q[-1]))
            L.append((Eq,Po))
        if not L:return dict(stopped='required target singleton',group=(q,E))
        options.append(L)
    found=False;ncomb=math.prod(map(len,options));passes=Counter()
    for tup in product(*options):
        B=[u for eq,p0 in tup for u in eq];C=pos+[u for eq,p0 in tup for u in p0]
        if mode==1:C=[u for eq,p0 in tup for u in p0] # original positive terms omitted, diagnostic only
        u=linprog(np.zeros(len(F)),A_ub=-np.array(C)if C else None,b_ub=-np.ones(len(C))if C else None,A_eq=np.array(B),b_eq=np.zeros(len(B)),bounds=[(None,None)]*len(F),method='highs')
        passes[int(u.status)]+=1
        if not u.success:continue
        w=[Fraction(z).limit_denominator(10**4)for z in u.x]
        H=math.lcm(*(z.denominator for z in w));K=[int(H*z)for z in w]
        try:report=exact(K,(skip,))
        except AssertionError:continue
        H0=[[]for _ in I]
        for j,L in enumerate(I):
            H0[j]=[[(F[i]['entry'],K[i],F[i]['sign'])for i in V if i!=skip]for V in L]
        return dict(skipped=F[skip],placements=K,checks=report,word=H0,combinations=ncomb)
    return dict(skipped=F[skip],combinations=ncomb,solver=passes)
if __name__=='__main__':
    print(json.dumps(dict(old=exact([t['degree']for t in F]))))
    for k,F0 in enumerate(F):
        if F0['term']==8 and F0['leg']==0 and F0['entry']==31:
            print(json.dumps(attempt(k)),flush=True)

"""Exact coarse leakage and rank-residual audits. Standard library only."""
import runpy
from pathlib import Path
from fractions import Fraction as Q
import itertools,json,bisect
from collections import Counter
P=Path(__file__).resolve().parent
load=runpy.run_path(str(P/'replay.py'))['load']
def edges(z):return [(i,a)for i,a in enumerate(z)if a]
def parts(d,sz):return tuple(min(sz,d-i)for i in range(0,d,sz))
def begins(d):
    x=0;z=[]
    for a in d:z.append(x);x+=a
    return z
def maps(d):return [i for i,n in enumerate(d)for _ in range(n)]
q=lambda x:[Q(x).numerator,Q(x).denominator]
def verify(T,n,groups):
    m,j,p=n;A,B,C=map(len,groups);maps_=[maps(t)for t in groups];N=[m*j,j*p,p*m]
    index_l=[[(x//n[(k+1)%3],x%n[(k+1)%3])for x in range(N[k])]for k in range(3)]
    macro=[[(maps_[k][a],maps_[(k+1)%3][b])for a,b in z]for k,z in enumerate(index_l)]
    tr=list(itertools.product(range(A),range(B),range(C)));R={s:Counter()for s in tr};used=Counter();L=Counter()
    for i,k,l in itertools.product(range(m),range(j),range(p)):
        R[maps_[0][i],maps_[1][k],maps_[2][l]][i*j+k,k*p+l,l*m+i]=1
    for u,v,w in zip(*T):
        V=list(map(edges,[u,v,w]));M=[Counter(),Counter(),Counter()]
        for t in range(3):
            for x,a in V[t]:M[t][macro[t][x]]+=abs(a)
        all_tri=[]
        for ((i,j0),a),((j1,k),b),((k1,i1),c) in itertools.product(*(tuple(x.items())for x in M)):
            mass=a*b*c;S=''.join(v for v,neq in zip('ijk',(i!=i1,j0!=j1,k!=k1))if neq)
            if S:L[S]+=mass
            else:all_tri.append((mass,(i,j0,k)))
        if not all_tri:continue
        _,r=max(all_tri);used[r]+=1
        a,b,c=r;R0=R[r]
        U0=[(x,z)for x,z in V[0]if macro[0][x]==(a,b)]
        V0=[(x,z)for x,z in V[1]if macro[1][x]==(b,c)]
        W0=[(x,z)for x,z in V[2]if macro[2][x]==(c,a)]
        for (x,u),(y,v),(z,w) in itertools.product(U0,V0,W0):R0[x,y,z]-=u*v*w
    sum_mass=Q(0);sum_min=0;B=[]
    for i,j0,k in tr:
        t=(i,j0,k);a,b,c=[groups[i][g]for i,g in enumerate(t)];r=used[t]
        low=max(0,c*(a*b-r),a*(b*c-r),b*(c*a-r))
        residual=sum(map(abs,R[t].values()));assert residual>=low
        B.append([list(t),r,low,q(residual)]);sum_mass+=residual;sum_min+=low
    W=sum(v/Q(2 if len(t)==1 else 3)for t,v in L.items()if len(t)<3)
    assert W>=sum_mass>=sum_min
    strong=sum(v*(2 if len(t)==1 else 1)for t,v in L.items()if len(t)<3)
    assert strong>=4*sum_mass
    rank=len(T[0]);single={x: [q(sum(v for key,v in L.items()if x in key)),0]for x in "ijk"}
    for i,a in enumerate('ijk'):
        # Nonuniform class sizes: every projection residual has the same
        # orientation lower bound b*(mp-r_class), so the minimum class
        # size times the unweighted count also applies.
        k=len(groups[i]);b=min(groups[i]);N0=n[(i+1)%3]*n[(i+2)%3]
        low=max(0,2*b*(k*N0-rank));single[a][1]=low
        assert Q(*single[a][0])>=low
        if len(set(groups[i]))==1:assert low==2*max(0,m*j*p-b*rank)
    assert sum(L.values())>=Q(strong+sum(d[1]for d in single.values()),3)
    return {'groups':list(map(list,groups)),'directional':{k:q(v)for k,v in sorted(L.items())},
            'weighted_coarse_mass':q(W),'strong_coarse_mass':q(strong),'actual_matched_residual':q(sum_mass),'flatten_floor':sum_min,'audit':B,
            'single_axis_total_and_balanced_rank_floor':single}
if __name__=='__main__':
    out={}
    for name,T,n in load():
        sizes=[(d,e,f)for d,e,f in [(1,n[1],n[2]),(n[0],1,n[2]),(n[0],n[1],1),(2,2,2),(1,3,2),(2,1,3),(3,2,1),(3,3,3)]]
        G=[tuple(parts(d,s)for d,s in zip(n,r))for r in sizes]
        out[name]=[verify(T,n,x)for x in dict.fromkeys(G)]
        print(name,[(len(z['audit']),z['flatten_floor'],z['weighted_coarse_mass'])for z in out[name]],flush=True)
    file=P/'coarse.json'
    if '--verify' in __import__('sys').argv:assert json.loads(file.read_text())==out
    else:file.write_text(json.dumps(out,separators=(',',':'))+'\n')

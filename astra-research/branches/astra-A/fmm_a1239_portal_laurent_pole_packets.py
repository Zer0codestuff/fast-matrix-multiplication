"""Laurent valuation/constant-term packet transcriber for 12-selector portal."""
from fractions import Fraction as Q
import itertools as it, collections as co, json, math, sys
from pathlib import Path
import fmm_a1237_portal_native_shears as m
from fmm_a1238_portal_parallel_exact_rebase import dependencies
def lseries(axisvals,center6,emin=-18,emax=20):
    """For units use q_j t^{w_j}; s6=e+αt if center=±1, else q_6 t^{w_6} or zero.
    Return bank coefficient slices expanded to emax. Bounds are asserted at use."""
    mon=lambda ex: math.prod(axisvals[j][0]**h for j,h in enumerate(ex)if h and j!=6)
    exp=lambda ex: sum(j*axisvals[h][1] for h,j in enumerate(ex)if h!=6)
    r6,q6,w6=center6
    D=co.defaultdict(Q);D[0]=1
    for i,c in s6series(2,center6).items():D[i]-=c
    D={i:c for i,c in D.items()if c}; dlo=min(D); d0=D[dlo]
    ratio={u-dlo:v/d0 for u,v in D.items()if u>dlo}
    memo={}
    for e,_ in m.A['tape']:
        e=tuple(e);w=exp(e);z=mon(e)
        memo[e]={w+i:z*c for i,c in s6series(e[6],center6).items()if c and z}
    tape=[]
    for T in m.TAPE:
        L=[]
        for U in T:
            R=co.defaultdict(dict)
            for k,PE in U.items():
                N=co.defaultdict(Q)
                for e,c in PE:
                    for i,v in memo[e].items():N[i]+=c*v
                lo=min((i for i,v in N.items()if v),default=100000)-dlo
                W={}
                for j in range(lo,emax+1):
                    assert j>=emin
                    c=N.get(j+dlo,0)/d0-sum(v*W.get(j-i,0)for i,v in ratio.items())
                    if c:W[j]=c;R[j][k]=c
            assert R
            L.append(dict(R))
        tape.append(L)
    return tape
def s6series(n,center6):
    r,q,w=center6
    assert n>=0
    if not r:
        return {n*w:q**n}
    return {i*w:math.comb(n,i)*r**(n-i)*q**i for i in range(n+1)}
def addatom(T,F,alpha=1):
    for (i,a),(j,b),(k,c)in it.product(*(Y.items()for Y in F)):
        p=(i,j,k);v=T.get(p,0)+alpha*a*b*c
        if v:T[p]=v
        else:T.pop(p,None)
def rank_tensor(T,p):
    H=[co.defaultdict(dict) for _ in range(3)]
    for q,c in T.items():
        for h in range(3):
            i,j,k=q[h],q[(h+1)%3],q[(h+2)%3]
            H[h][i][36*j+k]=c
    return tuple(m.rankmod(X.values(),p)for X in H)
def pluck(T):
    n=len(T);minvs=[tuple(min(V)for V in F)for F in T]
    poles=[i for i,u in enumerate(minvs)if sum(u)<0]
    assert all(sum(u)<=0 for u in minvs)
    D={}; constant=[]; jets=[]
    for i in poles:
        A=T[i]; lo=sum(minvs[i]); C={}
        bank=[[z for z in Y if z<=-sum(minvs[i])+y]for Y,y in zip(A,minvs[i])]
        # construct within only relevant finite band
        for z in it.product(*bank):
            e=sum(z)
            if e>0:continue
            F=[A[k][v]for k,v in enumerate(z)]
            addatom(C.setdefault(e,{}),F)
            if not e:jets.append(F)
        D[i]=C
    # Link only genuinely interfering residues at *same* negative degree and tensor coordinate.
    support=co.defaultdict(list)
    for i,L in D.items():
        for e,V in L.items():
            if e<0:
                for k,v in V.items():support[e,k].append((i,v))
    rel=co.defaultdict(set)
    for L in support.values():
        assert sum(v for i,v in L)==0
        K={i for i,v in L}
        for i in K:rel[i]|=K
    U=set(poles);groups=[]
    while U:
        i=min(U);C={i};w=[i]
        while w:
            j=w.pop()
            for k in rel[j]-C:C.add(k);w.append(k)
        U-=C;groups.append(sorted(C))
    R=[]
    for K in groups:
        W={}
        for i in K:
            for k,v in D[i].get(0,{}).items():
                a=W.get(k,0)+v
                if a:W[k]=a
                else:W.pop(k,None)
        R.append(dict(indices=K,shape_bound=rank_tensor(W,m.P),entries=len(W),
                      exact_t=[[*k,str(v)]for k,v in sorted(W.items())]))
    # Independently check the full constant tensor, not just pole cancellation.
    W={}
    for a,l in zip(T,minvs):
        if not sum(l):addatom(W,[V[k]for V,k in zip(a,l)])
    for R0 in R:
        V={tuple(x[:3]):Q(x[3])for x in R0['exact_t']}
        for k,v in V.items():
            z=W.get(k,0)+v
            if z:W[k]=z
            else:W.pop(k,None)
    assert W=={(i*6+j,j*6+k,k*6+i):1 for i,j,k in it.product(range(6),repeat=3)}
    return R
def main():
    C=co.Counter(); R=[]
    base=[(Q(1),0)for _ in range(12)]
    specs=[]
    for i in range(12):
        if i!=6:
            for w in (-1,1):
                X=base.copy();X[i]=(Q(1),w);specs.append((X,(0,Q(0),0),f'u{i}^{w}'))
        else:
            specs.extend((base,(r,Q(1),w),f's6:{r},{w}') for r,w in [(0,-1),(-1,1),(1,1)])
    for s,X in enumerate(specs):
        Y,c,k=X; E=lseries(Y,c,emin=-16,emax=9)
        groups=pluck(E);print(k,[(z['indices'],z['shape_bound'])for z in groups],flush=True)
        for z in groups:C[str((len(z['indices']),tuple(z['shape_bound'])))]+=1
        R.append((k,groups))
    with Path('FMM-A1239-portal-axis-boundary-pole-packets.json').open('x')as file:
        json.dump(dict(axes=R,counts=C),file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()

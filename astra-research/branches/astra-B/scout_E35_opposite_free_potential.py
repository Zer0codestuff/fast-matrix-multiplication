"""Recenter free C potentials without disturbing the chosen opposite colour mask."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import permutations,combinations
from pathlib import Path
import json,time,sys
from replay_E35_Cstar_opposite_half_zero_core_physical import raw
from replay_E35_Cstar_nonlocal_bulk_physical import lin
from certify_E35_Cstar_opposite_half_zero_core import valid_formulas
from install_E51_column_aggregate import normalize,norm

def load(d,m,bmode):
    S,V,M,U,I,Y,tags,A,D=raw(d,m,1,bmode=bmode,return_aux=True);J=dict(zip(tags,zip(*A,strict=True),strict=True));dv=dict(zip(tags,D,strict=True))
    G,Q,W0,_=valid_formulas();same={(t,c):F(w)for t,c,w in W0}
    def v(a,X,i,j):return lin(*[(q,Y[a][2*b if a==2 else b,i,j])for b,q in X.items()])
    K={}
    for i,j in permutations(V,2):
        N=tuple(k for k in V if k!=i and k!=j)
        for t,(a,u,x,g,h)in enumerate(G[:2]):
            assert a==0
            W=lin(*[(1,v(2,g,j,z))for z in N],*[(1,v(2,h,z,i))for z in N],*[(len(N)*w,Y[2][2*k,i,j])for (q,k),w in same.items()if q==t])
            u0=v(0,u,i,j);u1=v(1,x,i,j)
            if not (u0 and u1 and W):continue
            q=('edge',(i,j),(8,0)[t]);X=J[q]
            if not (X[0] and X[1]):continue
            z=F(1)
            for P,U in zip(X[:2],(u0,u1),strict=True):
                a0,W0=normalize(P);a1,W1=normalize(U);W0,l0=norm(W0);W1,l1=norm(W1);assert W0==W1
                z*=a1*l1/(a0*l0)
            K[q]=(z,W)
    data=[]
    for q,X in J.items():
        if q[0]in ('tri','cube')and set(q[1])<=set(V):continue
        if not (X[0] and X[1]):continue
        W=X[2]
        if q in K:W=lin((1,W),K[q])
        if dv[q]:data.append((q,W,dv[q]))
    return S,V,M,data

def fp(N):return tuple(sorted(N.items()))
def sc(a,c):return tuple(sorted((i,F(u)*c)for i,u in a.items()if u and c))
def run(d,m,bmode,pair_check=1):
    t0=time.monotonic();S,V,M,D=load(d,m,bmode);vars=sorted({h for g,v,w in D for h in w});X={}
    C=[(g,W,v)for g,W,v in D];moves=[];n0=sum(bool(W)for g,W,v in C)
    def score(choices,dat):
        n1=0
        for g,W,q in dat:
            W0=lin((1,W),*[(q.get(h,0),P)for h,P in choices.items()])
            n1+=bool(W)-bool(W0)
        return n1
    for turn in range(8):
        best=(0,None)
        for j in vars:
            Q=Counter(sc(W,-1/F(v[j]))for g,W,v in C if j in v)
            for z,c in Q.most_common(5):
                if z and c-Q[()]>best[0]:best=c-Q[()],{j:dict(z)}
        if best[0]==0 and pair_check:
            for j,k in combinations(vars,2):
                U=[];Q=defaultdict(Counter)
                for g,W,v in C:
                    a,b=v.get(j,0),v.get(k,0)
                    if not (a or b):continue
                    f=-F(1,a if a else b);Q[-a*f,-b*f][sc(W,f)]+=1;U.append((g,W,v))
                oldzero=sum(R[()]for R in Q.values())
                for (p,P),(q,Q0)in combinations(Q.items(),2):
                    a,b=p;u,v=q;det=a*v-b*u
                    if not det:continue
                    top=max(P.values())+max(Q0.values())
                    # No score shortcut unless checked by actual row replay.
                    for (D0,c),(D1,e)in product(P.most_common(10),Q0.most_common(10)):
                        G,H=dict(D0),dict(D1)
                        X0=lin((v/det,G),(-b/det,H));X1=lin((-u/det,G),(a/det,H));J={j:X0,k:X1}
                        if not (X0 and X1):continue
                        n1=sum(R[fp(lin((u,X0),(v,X1)))]for (u,v),R in Q.items())-oldzero
                        if n1>best[0]:best=n1,J
        if best[0]<=0:break
        n1,J=best
        assert score(J,C)==n1
        for j,P in J.items():X[j]=lin((1,X.get(j,{})),(1,P))
        C=[(g,lin((1,W),*[(q.get(j,0),P)for j,P in J.items()]),q)for g,W,q in C]
        moves.append(dict(turn=turn,removals=n1,variables=list(J)))
        print(moves[-1],time.monotonic()-t0,flush=True)
    after=sum(bool(W)for g,W,v in C);assert n0-after==sum(z['removals']for z in moves)
    gone=[g for (g,A,v),(g0,B,q)in zip(D,C,strict=True)if A and not B];revived=[g for (g,A,v),(g0,B,q)in zip(D,C,strict=True)if not A and B]
    O=dict(shape=S,d=d,m=m,B=bmode,variables=vars,eligible=len(D),baseline_active=n0,new_active=after,ghost={j:[(i,str(w))for i,w in sorted(P.items())]for j,P in X.items()if P},moves=moves,removed=gone,revived=revived,seconds=time.monotonic()-t0,scope='same angular coefficients and physical masks; varying only Q potentials of unmarked C labels; score exact scoped raw active counts after normalized stock updates; separate physical verification required')
    Path(f'B-E35-OPPOSITE-FREE-POTENTIAL-d{d}-m{m}-B{bmode}.json').write_text(json.dumps(O,indent=2)+'\n');print({k:v for k,v in O.items()if k not in ('ghost','removed','revived')},flush=True)
if __name__=='__main__':
    from itertools import product
    run(*map(int,sys.argv[1:]))

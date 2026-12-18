"""Find a simple physical-coordinate part of a dense B60 pivot update."""
from collections import Counter,defaultdict
from itertools import product
from pathlib import Path
from fractions import Fraction as F
import gc,json,random,sys
HERE=Path(__file__).resolve().parent
E=HERE.parent/'astra-E';sys.path.insert(0,str(E))
from sympy import Matrix
from scout_B1_pair_orbit_kernels import data
from finite_e20_d13_orbit_kernel import marked,axes
from complete_fmm_crop import rows,diff

def setup(d,j):
    Q=json.load(open(E/f'E20-B1-rational-pair-kernel-certification-d{d}-from1000000007.json'))
    shape,T,O,W,tag,S=data(d)
    source={i:marked(t,d,0)[0] for i,t in zip(S,tag,strict=True)};G=defaultdict(list)
    for i,t in source.items():G[t].append(i)
    C=[{(t[0],tuple(t[1]),t[2]):F(c) for t,c in v['coefficients']} for v in Q['verified'] if v['mode']==j]
    piv=[p['old_index'] for p in Q['pivots'] if p['mode']==j];P=Matrix([[C1.get(source[k],F(0)) for k in piv] for C1 in C]).inv()
    l=0;Q0=[F(str(P[l,k])) for k in range(len(C))];u=piv[l]
    kept=set(S)-{p['old_index'] for p in Q['pivots']}
    def goal(i):
        T=source[i];return -(sum(q*h.get(T,F(0)) for q,h in zip(Q0,C))*W[u]/W[i])
    coords=axes(d);coords[0].pop(0)
    def orbit(t):
        H={}
        return tuple((a,v if v<6 else H.setdefault(v,6+len(H))) for a,v in t)
    keys=[orbit(q) for q in product(coords[j],coords[(j+1)%3])];KM={t:i for i,t in enumerate(sorted(set(keys)))}
    K=[KM[t] for t in keys];r0=rows(T[j]);M=[]
    for t,J0 in G.items():
        J=[i for i in J0 if i in kept]
        if not J:continue
        i=J[0];A=defaultdict(F)
        for k,v in r0(O[j][i]).items():A[K[k]]+=v
        exact={a:b for a,b in A.items() if b};w=goal(i)
        M.append((t,len(J),exact,w))
    return M,KM,Counter(K),r0(O[j][u])

def eliminate(M,ordering):
    Q={}
    for ix in ordering:
        t,sz,r,δ=M[ix];r=dict(r)
        while r:
            k=min(r);a=r[k]
            if k not in Q:
                Q[k]=({u:v/a for u,v in r.items()},δ/a);break
            W,b=Q[k];r=diff(r,W,a);δ-=a*b
    z={}
    for k,(A,y) in sorted(Q.items(),reverse=True):
        x=y-sum(g*z.get(h,F(0)) for h,g in A.items() if h!=k)
        if x:z[k]=x
    diff0=[]
    for i,(t,n,R,x) in enumerate(M):
        w=x-sum(q*z.get(h,F(0)) for h,q in R.items())
        if w:diff0.append((i,n,str(w)))
    return z,diff0,len(Q)

def run(d,j):
    M,K,weights,piv=setup(d,j);ret=[]
    for mode in ('degree','sparsity','target1','target0','random0','random1','random2','random3'):
        rr=random.Random(6311+ord(mode[-1]));n=len(M)
        def key(i):
            t,sz,r,δ=M[i]
            return (-sz,not δ if mode=='target1' else bool(δ) if mode=='target0' else 0,
                    len(r) if mode=='sparsity' else rr.random() if mode.startswith('random') else t)
        z,U,h=eliminate(M,sorted(range(n),key=key))
        support=sum(weights[k] for k in z);residual=sum(w for _,w,_ in U)
        remain=Counter()
        for i,k,q in U:remain[len({a for a in M[i][0][1] if a>=6})]+=k
        ret.append(dict(mode=mode,physical_support=support,unexplained_terms=residual,unexplained_by_degree=dict(remain),rank_eq=h,
                        guesses=list((t,str(z[k])) for t,k in K.items() if k in z),residuals=[(M[i][0],n,q) for i,n,q in U]))
        print(mode,support,residual,remain,h,flush=True)
    b=min(ret,key=lambda r:r['physical_support']+r['unexplained_terms'])
    O=dict(d=d,mode=j,observed_updates=sum(n for _,n,_,v in M if v),pivot_support=len(piv),best=b,variants=ret)
    Path(f'B60-PIVOT-QUOTIENT-PROJECTION-d{d}-mode{j}.json').write_text(json.dumps(O,indent=2)+'\n')

if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))

"""Prioritize removing non-triangular residues and keeping shifts support-fixed."""
from collections import Counter
from fractions import Fraction as F
import json,random,sys
from pathlib import Path
from quotient_patch_projection import setup,eliminate

def run(d,j):
    M,K,weights,piv=setup(d,j);ret=[]
    def k0(t):return len({a for a in t[1] if a>=6})
    degree={i:len({v for a,v in p if v>=6}) for p,i in K.items()}
    for c_order in ('fixed','one','all','prefer-fixed'):
        for seed in range(10):
            U=[(t,n,{k:v for k,v in R.items() if degree[k]<=({'fixed':0,'one':1}.get(c_order,2))},x) for t,n,R,x in M]
            rnd=random.Random(63191+seed)
            if c_order=='prefer-fixed':
                U.extend((('unit',(),i),1,{i:F(1)},F(0)) for i,n in degree.items() if n)
            def pri(z):
                t,w,R,x=U[z];g=k0(t)
                if t[0]=='unit':return (3 if seed%2 else 4,-degree[t[2]],rnd.random())
                if g>=2:return (0,-g,-w,rnd.random())
                if g==1 and t[0] not in ('triangle','triangle_cube'):return (2,not bool(x),len(R) if seed%2 else 0,rnd.random())
                if g==1:return (5,not bool(x),len(R) if seed%3==0 else 0,rnd.random())
                return (5 if seed%3 else 4,not bool(x),len(R) if seed%3==1 else 0,rnd.random())
            X,R,rank=eliminate(U,sorted(range(len(U)),key=pri))
            R=[q for q in R if q[0]<len(M)]
            pdeg=Counter(degree[i] for i in X);h=Counter();S=[]
            for i,n,x in R:
                t=M[i][0];g=k0(t);h[g,0 if t[0] in ('triangle','triangle_cube') else 1]+=1;S.append((t,n,x))
            if any(k>=2 and v for (k,c),v in h.items()):continue
            slope=pdeg[1]+h[1,1]
            fixed=pdeg[0]+h[0,0]+h[0,1]+h[1,0]
            vals=[(a,str(X[i])) for a,i in K.items() if i in X]
            ret.append(dict(mode=c_order,seed=seed,rank=rank,slope=slope,fixed=fixed,
                            physical_support=sum(weights[i] for i in X),unexplained_terms=sum(q[1] for q in S),
                            unexplained_by_degree={g:sum(n for T,n,x in S if k0(T)==g) for g in range(2)},
                            physical_degrees=dict(pdeg),residuals_by_types=[(g,c,n) for (g,c),n in sorted(h.items())],
                            guesses=vals,residuals=S))
    ret.sort(key=lambda q:(q['slope'],q['fixed'],q['physical_support'],q['unexplained_terms']))
    V=dict(d=d,mode=j,observed_updates=sum(n for _,n,_,v in M if v),pivot_support=len(piv),best=ret[0],variants=ret[:10])
    Path(f'B60-PIVOT-QUOTIENT-COST-PRIORITY-d{d}-mode{j}.json').write_text(json.dumps(V,indent=2)+'\n')
    print([{k:v for k,v in q.items() if k not in ('guesses','residuals')} for q in ret[:5]],flush=True)

if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))

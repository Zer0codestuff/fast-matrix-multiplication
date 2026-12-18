"""Exact parametric operation budget for Astra E's E12 five-cut family.

The algebraic construction is documented in E12-PARAMETRIC-LINEAR-BOUND.md.
This code independently checks the E12 tag histogram and the finite-overhead
arithmetic, and exercises the equivariant fill factorization over rationals.
"""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
from itertools import product
import random,math,json

E=Path('../astra-E')

def budget(d):
 assert d>=13
 n=2*d;m=d-6
 R=(n**3+9*n*n+17*n+12)//3;r=R-39*d-18
 assert R==16*math.comb(d+1,3)+12*d*(d-1)-6+26*d+10
 # shared source basis + LITA Lift preparation; three factor maps
 basis=12*d*d-8*d
 sb=8*d*d+2*d              # signed exterior entries, including their scalings
 corrections=6*d+7         # g, rho, C0 and C1
 adjusted=6*(d+1)**2
 rowcols=4*d*(d+1)+4*(d+1)
 half_sums=4*(d+1)**2
 ui=d
 source_prep=3*(basis+sb+corrections+adjusted+rowcols+half_sums+ui)
 assert source_prep==102*d*d+87*d+63
 # excess over 2 additions per source term per leg, for distinguished edge,
 # explicit boundary expressions (68d+10), and fixed centre (<=40).
 source_extra=3*(8+(68*d+10-52*d)+(40-20))
 # S_m-equivariant fill stage: global aggregates, 14 invariant 200-term
 # forms, and 2m outputs with 60 local terms plus one invariant form.
 fill_aggr=48*(m-1)+4*(2*m*(m-2)+2*(m-1))
 fill=fill_aggr+14*399+2*m*120
 assert fill==8*m*m+280*m+5530
 # E12 relation orbits with 0,1,2 ordinary names, two local merges, and
 # four cubic Y shifts costed once per ordered moving pair, not per term.
 relation_updates=375+242*m+46*m*(m-1)+2+4*m*(m-1)
 relation_scales=6+5*16
 # Scale on original source terms kept in product layer where possible.
 product_scales=16*math.comb(d,2)+26*d+10
 # Source and E12 modifications compiled in directed 2d-square form;
 # R-r appears because some source signals may be computed then discarded.
 a=6*R+source_prep+source_extra+5*fill+relation_updates+relation_scales+product_scales+(r-(2*d-5)*2*d)
 want=7*r+196*d*d+909*d+22096
 assert a==want,(d,a,want)
 return dict(d=d,N=n,rank=r,linear_upper_bound=a,residual=a-7*r,source_prep=source_prep,source_extra=source_extra,
             fill_cost_each=fill,relation_updates=relation_updates,relation_scales=relation_scales,product_scales=product_scales)

def tags():
 D=json.loads((E/'five-cut-symbolic-relations.json').read_text());ans=[]
 for x in D:
    if 'merge' in x:
        assert all(not any(a>=6 for a in tt[1]) for tt in x['merge']) and x['coeff']=='-1';continue
    q=Counter(sum(j>=6 for j in v) for ((kind,v,b),c) in x['relation']);
    coeff=Counter(str(c) for _,c in x['relation']);cub=[(term,c) for term,c in x['relation'] if sum(j>=6 for j in term[1])==3]
    assert not any(y>=6 for y in x['pivot'][1]);ans.append(dict(factor=x['factor'],degree_counts=dict(q),cubic=cub,distinct_coefficients=len(coeff)))
 assert ans[0]['degree_counts']=={0:227,1:104,2:10} and ans[0]['factor']==2 and ans[0]['distinct_coefficients']==6
 assert ans[1]['degree_counts']=={0:148,1:138,2:36,3:4} and ans[1]['factor']==0 and ans[1]['distinct_coefficients']==16
 assert {(t[0],t[2],c) for t,c in ans[1]['cubic']}=={('triangle',0,'1'),('triangle',3,'-1'),('triangle_cube',0,'-1'),('triangle_cube',3,'1')}
 return ans

def fill_demo(m,nfixed=12,trialseed=48039):
 # Abstract input coordinate colors 0,1 and fixed coordinates 0..nfixed-1.
 rng=random.Random(trialseed);fixed=[(-1,k) for k in range(nfixed)];ordinary=[(a,i) for a in range(2) for i in range(m)];I=fixed+ordinary
 X={(u,v):F(rng.randrange(-6,7),rng.randrange(1,8)) for u in I for v in I};C={}
 def coeff(a,k):
    if (a,k) not in C:C[a,k]=F(rng.randrange(-6,7),rng.randrange(1,8))
    return C[a,k]
 def signature(u,v,i):
    if u[0]==-1 and v[0]==-1:return ('ff',u[1],v[1])
    if u[0]==-1:return ('fo',u[1],v[0],v[1]==i)
    if v[0]==-1:return ('of',u[0],v[1],u[1]==i)
    a,b=u[1]==i,v[1]==i
    return ('oo',u[0],v[0],int(a and b)*4+int(not a and not b and u[1]==v[1])*3+int(a and not b)*2+int(not a and b))
 fixedsum={(i,j):X[(-1,i),(-1,j)] for i,j in product(range(nfixed),repeat=2)}
 fo={(i,b):sum(X[(-1,i),(b,j)] for j in range(m)) for i,b in product(range(nfixed),range(2))}
 of={(b,i):sum(X[(b,j),(-1,i)] for j in range(m)) for b,i in product(range(2),range(nfixed))}
 diag={(a,b):sum(X[(a,i),(b,i)] for i in range(m)) for a,b in product(range(2),repeat=2)}
 rows={(a,b,i):sum(X[(a,i),(b,j)] for j in range(m) if i!=j) for a,b,i in product(range(2),range(2),range(m))}
 cols={(a,b,i):sum(X[(a,j),(b,i)] for j in range(m) if i!=j) for a,b,i in product(range(2),range(2),range(m))}
 off={(a,b):sum(rows[a,b,i] for i in range(m)) for a,b in product(range(2),repeat=2)}
 for a in range(2):
    global0=sum(coeff(a,('ff',i,j))*x for (i,j),x in fixedsum.items())
    global0+=sum(coeff(a,('fo',i,b,False))*x for (i,b),x in fo.items())
    global0+=sum(coeff(a,('of',b,i,False))*x for (b,i),x in of.items())
    global0+=sum(coeff(a,('oo',b,c,3))*diag[b,c]+coeff(a,('oo',b,c,0))*off[b,c] for b,c in product(range(2),repeat=2))
    for i in range(m):
        got=global0
        got+=sum((coeff(a,('fo',j,b,True))-coeff(a,('fo',j,b,False)))*X[(-1,j),(b,i)] for j,b in fo)
        got+=sum((coeff(a,('of',b,j,True))-coeff(a,('of',b,j,False)))*X[(b,i),(-1,j)] for b,j in of)
        for b,c in product(range(2),repeat=2):
            c0=coeff(a,('oo',b,c,0));c1=coeff(a,('oo',b,c,1));c2=coeff(a,('oo',b,c,2));c3=coeff(a,('oo',b,c,3));c4=coeff(a,('oo',b,c,4))
            got+=(c4-c3)*X[(b,i),(c,i)]+(c2-c0)*rows[b,c,i]+(c1-c0)*cols[b,c,i]
        ref=sum(coeff(a,signature(u,v,i))*x for (u,v),x in X.items());assert got==ref
 return 2*m

def crossover(d,b):
 D=budget(d);m=2*d-5;n=2*d;p=n;C=D['linear_upper_bound'];r=D['rank']
 return (m*n*p-r)*(2*b-1) - (C-m*p*(n-1))

if __name__=='__main__':
 T=tags();cases=[budget(d) for d in (13,25,40,78,100)];checks=sum(fill_demo(m) for m in (3,7,9,13,19))
 limits={}
 for b in (2,3,4,5):
    d=next(i for i in range(13,1000) if crossover(i,b)>0)
    q=[crossover(d+i,b) for i in range(4)];prev=None if d==13 else crossover(d-1,b)
    assert prev is None or prev<=0
    # The polynomial is cubic with positive leading coefficient. Positive first/second
    # forward differences at d ensure positive sign forever after the crossing.
    dv=[q[i+1]-q[i] for i in range(3)];dd=[dv[i+1]-dv[i] for i in range(2)];assert q[0]>0 and dv[0]>0 and dd[0]>0 and dd[1]>dd[0]
    limits[b]=dict(d_min=d,previous_margin_scaled=prev,at_margin_scaled=q[0],first_diff=dv[0],second_diff=dd[0],third_diff=dd[1]-dd[0])
 out=dict(guarantee='7r(d)+196d^2+909d+22096 linear operations over Q, d>=13',examples=cases,
    tags=T,fill_demo_checks=checks,uniform_classical_leaf_crossover=limits)
 Path('E12-PARAMETRIC-LINEAR-BOUND.json').write_text(json.dumps(out,indent=2)+'\n');print(out,flush=True)

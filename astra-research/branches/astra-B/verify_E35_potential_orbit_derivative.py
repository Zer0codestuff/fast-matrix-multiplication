"""Uniform C-potentials after the E35 shared-axis A deficiency.

Generate the full rational orbital derivative on the original raw chart,
where A's synthetic upper row is expressed via the sum of all other
rows / (d-2). Affine gamma coordinates are independent in all phases.
"""
from collections import Counter,defaultdict
from pathlib import Path
from math import prod
import subprocess,sys,json,time
HERE=Path(__file__).resolve().parent;E=HERE.parent/'astra-E';sys.path.insert(0,str(E))
from verify_odd_LITA_uniform_orbit_samples import construct,ROOT,trace,canon,label,allow_gamma
M0=9

def data(d,kind,kind2=None,other_name=False):
 n=2*d+1;t0=d-2;U=construct.read_lita(ROOT/'.local/ref/lita_odd.py',odd=True);U._check_dimension=lambda n:None;allow_gamma(U);ctx=U._Coordinates(n);K=d+1
 def each(formal=True):
    V=U._View(ctx,(0,1),False);g=V.gamma-(U._Form({-1:ctx.grid})if formal else U._Form());V.gamma-=g;V.a=[x-g for x in V.a];V.b=[x+g for x in V.b];V._entries={}
    V.row_sums={b:tuple(U._sum(ctx.weight(k)*V.entry(b,i,k)for k in range(d+1))for i in range(d+1))for b in (0,3)}
    V.column_sums={b:tuple(U._sum(ctx.weight(k)*V.entry(b,k,i)for k in range(d+1))for i in range(d+1))for b in (0,3)}
    return V
 X=each();Y=each();Z=each()
 def shift(V,kind,h):
    P=[0]*(d+1);Q=P.copy()
    if kind=='common0':P[h]=Q[h]=1
    elif kind=='commonD':P[d]=Q[d]=1
    elif kind=='difference0':Q[h]=t0;Q[d]=1
    else:raise ValueError(kind)
    assert sum(P[:-1])-sum(Q[:-1])-t0*(P[-1]-Q[-1])==0
    F=V.entry
    def entry(b,i,j):
        v=(P[i]-P[j],Q[j]-P[i],P[j]-Q[i],Q[i]-Q[j])[b]
        return F(b,i,j)+U._Form({-2:ctx.grid*v})if v else F(b,i,j)
    V.entry=entry;V.row_sums={b:tuple(U._sum(ctx.weight(k)*V.entry(b,i,k)for k in range(d+1))for i in range(d+1))for b in (0,3)};V.column_sums={b:tuple(U._sum(ctx.weight(k)*V.entry(b,k,i)for k in range(d+1))for i in range(d+1))for b in (0,3)}
 shift(Z,kind,int(other_name))
 if kind2 is not None:shift(X,kind2,0)
 views=(X,Y,Z);reps={};cnt=Counter()
 for f,ts in trace(U,d):
    for tag,T in zip(ts,f(ctx,views),strict=True):
        key=canon(tag,d);cnt[key]+=1
        if key not in reps:reps[key]=(tag,T)
 def scalar(i):
    k,j=divmod(i,K)
    if j not in (0,1,d)and label(j,d)>=3+M0:return None
    return 2*label(j,d)+k
 R=[]
 for key,sz in sorted(cnt.items()):
    tag,T=reps[key];nA=len({x for x in key[1]if x>=3});sigma=3 if key[0]=='cube'and nA==3 else 1
    assert sz*sigma==prod(d-2-i for i in range(nA));active=sum(1<<(i-3)for i in {label(x,d)for x in tag[1]}if i>=3)
    h=T[2].get(-2,0);h0=T[0].get(-2,0)if kind2 is not None else 0
    if not h or kind2 is not None and not h0:continue
    A=defaultdict(int);proj=1 if kind2 is not None else 0
    for i,w in T[proj].items():
        if i>=0 and i//n==d:
            for k in range(n):
                if k!=d:A[k*n+i%n]+=w
        else:A[i]+=t0*w
    v=[];Q=((A,T[1])if kind2 is None else ({-2:h0},A))
    for F0 in Q:
        G=[]
        for h1,w in F0.items():
            if h1==-1:a=b=31
            elif h1==-2:a=b=30
            else:
                x,y=divmod(h1,n);a=scalar(x);b=scalar(y)
            if a is not None and b is not None and w:G.extend((a,b,w));assert abs(w)<2**63
        v.append(G)
    v.append([30,30,h]);assert abs(h)<2**63
    R.append((sigma,active,v))
 G=[f'{d} {ctx.grid} {len(R)}']
 for s,k,v in R:
    G.append(f'{s} {k}');G.extend(str(len(g)//3)+' '+' '.join(map(str,g))for g in v)
 return '\n'.join(G)+'\n'

def run(lo,hi):
 t0=time.monotonic();L=[]
 for d in range(lo,hi+1):
    for kind in ('common0','commonD','difference0'):
        q=subprocess.run([str(HERE/'E35_potential_orbit_derivative.run')],input=data(d,kind),text=True,capture_output=True,check=True);R=json.loads(q.stdout);assert R['violations']==0;L.append(dict(kind=kind,**R));print(L[-1],time.monotonic()-t0,flush=True)
 (HERE/f'B-E35-LOGICAL-POTENTIAL-DERIVATIVE-ORBITS-d{lo}-{hi}.json').write_text(json.dumps(dict(samples=L,scope='one-mode C potential derivative after A shared-axis row deficiency, full logical coefficients, independent formal gamma A/B',seconds=time.monotonic()-t0),indent=2)+'\n')
if __name__=='__main__':run(*map(int,sys.argv[1:3]))

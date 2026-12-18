"""Search addition topologies in the rational projective lines of public rank 48."""
from collections import defaultdict,deque,Counter
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import sys,json,hashlib,gzip,math,random
from slp_tools import parse,calc,tensor_ok

def primitive(v):
 c=math.lcm(*(x.denominator for x in v));z=[int(x*c) for x in v];g=math.gcd(*z)
 if not g:return tuple(z),F(0)
 if next(x for x in z if x)<0:g=-g
 return tuple(x//g for x in z),F(g,c)

def coeff(a,b,z):
 p=next(i for i,x in enumerate(a) if x);q=next(i for i,x in enumerate(a) if x*b[p]!=a[p]*b[i]);D=a[p]*b[q]-a[q]*b[p]
 x=z[p]*b[q]-z[q]*b[p];y=a[p]*z[q]-a[q]*z[p];assert x and y
 assert all(D*z==x*a+y*b for a,b,z in zip(a,b,z));return F(x,D),F(y,D)

def directions(name):
 p={'L':'sources/201_L.slp','R':'sources/201_R.slp','Pt':'201-Pt.slp'}[name];S=parse(p,16,48);U,T=calc(S)
 V=[];Ind={};g=[];aliases=[]
 for x in U:
    v,r=primitive(x)
    if v not in Ind:Ind[v]=len(V);V.append(v);g.append(abs(r))
 for x in T:
    v,s=primitive(x);aliases.append((Ind[v],s))
 return V,g,aliases

def rules(V):
 K=[];N=len(V)
 for i,v in enumerate(V):
    p=next(i for i,x in enumerate(v) if x);found=defaultdict(list)
    for j,w in enumerate(V):
        if i==j:continue
        z,_=primitive([F(v[p]*b-w[p]*a) for a,b in zip(v,w)]);assert any(z);found[z].append(j)
    for G in found.values():
        for j,k in combinations(G,2):
            if k>=16:
                x,y=coeff(v,V[j],V[k]);K.append((i,j,k,x,y))
            if j>=16:
                x,y=coeff(v,V[k],V[j]);K.append((i,k,j,x,y))
 return K

def closure(K,N,allowed,seed=0,mode=0,gauge=None,mandatory=None):
 live=set(range(16));out=[];seen=set(K)
 if mode:
    rng=random.Random(seed);seen=list(seen);rng.shuffle(seen)
    if mode==1:seen.sort(key=lambda t:(abs(t[3])!=1)+(abs(t[4])!=1))
    if mode==2:seen.sort(key=lambda t:(abs(t[3]*gauge[t[2]]/gauge[t[0]])!=1)+(abs(t[4]*gauge[t[2]]/gauge[t[1]])!=1))
    if mode==3:seen.sort(key=lambda t:((abs(t[3]*gauge[t[2]]/gauge[t[0]])!=1)+(abs(t[4]*gauge[t[2]]/gauge[t[1]])!=1),t[2] not in mandatory))
 else:seen=list(K)
 while True:
    before=len(live)
    for i,j,z,x,y in seen:
        if z in allowed and z not in live and i in live and j in live:
            live.add(z);out.append((z,[(i,x),(j,y)]))
    if before==len(live):return live,out

def probe(phase,max_delete=4):
 V,g,alias=directions(phase);T={i for i,f in alias};opt=[i for i in range(16,len(V)) if i not in T];L=rules(V);U=set(range(len(V)));R=[]
 print(phase,'dirs',len(V),'mandatory',len(T-set(range(16))),'helpers',len(opt),'rules',len(L),flush=True)
 for n in range(1,min(max_delete,len(opt))+1):
    out=[]
    for dd in combinations(opt,n):
        G,K=closure(L,len(V),U-set(dd));
        if T<=G:out.append(list(dd))
    R.append(dict(deleted=n,successes=out));print(n,len(out),out[:4],flush=True)
    if not out:break
 Path(f'PROJECTIVE-DELETE-{phase}.json').write_text(json.dumps(dict(phase=phase,rules=len(L),optional=opt,results=R),indent=2)+'\n')
if __name__=='__main__':probe(sys.argv[1] if len(sys.argv)>1 else 'Pt',int(sys.argv[2]) if len(sys.argv)>2 else 4)

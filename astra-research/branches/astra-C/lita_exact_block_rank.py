"""Recompress maximal proportional-factor classes by exact matrix rank.
Unlike pairwise coalescing, does not require either other factor proportional.
"""
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
import gzip, math, sys, json
BASE=Path(__file__).resolve().parent
OLD=next(w for w in BASE.parents if (w/'construct.py').exists())

def read(f):
    with gzip.open(f,'rt') as g:
        h=g.readline().split();dat=[]
        for l in g:
            vals=list(map(int,l.split()));w=F(*vals[:2]);j=2;T=[]
            for i in range(3):
                k=vals[j];j+=1;d=dict(zip(vals[j:j+2*k:2],vals[j+1:j+2*k:2]));j+=2*k
                v,s=normalize(d);T.append(v);w*=s
            dat.append((w,*T))
    assert len(dat)==int(h[4]);return tuple(map(int,h[1:4])),dat

def write(f,S,D):
    with f.open('xb') as f0,gzip.GzipFile(filename='',fileobj=f0,mode='wb',mtime=0) as g:
        g.write((' '.join(map(str,('FMMQ1',*S,len(D))))+'\n').encode())
        for w,*T in D:
            v=[w.numerator,w.denominator]
            for b in T:v.extend([len(b)//2,*b])
            g.write((' '.join(map(str,v))+'\n').encode())

def normalize(x):
    x={i:z for i,z in x.items() if z};
    if not x:return (),F(0)
    den=math.lcm(*(F(z).denominator for z in x.values()));u={i:int(z*den) for i,z in x.items()}
    div=math.gcd(*u.values());div*=1 if u[min(u)]>0 else -1
    return tuple(s for i,z in sorted(u.items()) for s in (i,z//div)),F(div,den)

def add(v,u,m):
    for i,c in u.items():
        x=v.get(i,0)+m*c
        if x:v[i]=x
        else:v.pop(i,None)

def dense(T):return dict(zip(T[::2],T[1::2]))

def chart(data):
    bas=[];out=[];piv=[]
    for s in data:
        v=s.copy();row={}
        for j,(p,b) in enumerate(zip(piv,bas)):
            c=v.get(p,0)
            if c:
                add(v,b,-c);row[j]=c
        if v:
            t=min(v);z=F(v[t]);piv.append(t);row[len(bas)]=z
            bas.append({i:F(c)/z for i,c in v.items()})
        out.append(row)
    return bas,out

def block(D,ax):
    u=(ax+1)%3;v=(ax+2)%3;B,bc=chart([dense(r[1+u]) for r in D]);C,cc=chart([dense(r[1+v]) for r in D]);
    if min(len(B),len(C))==len(D):return D
    mat=[{} for _ in B]
    for r,U,V in zip(D,bc,cc):
        for i,k in U.items():add(mat[i],V,r[0]*k)
    Y,yc=chart(mat)
    assert len(Y)<len(D)
    H=[]
    for k,W in enumerate(Y):
        q={};s={}
        for j,T in enumerate(yc):
            if k in T:add(q,B[j],T[k])
        for j,x in W.items():add(s,C[j],x)
        q,sq=normalize(q);s,ss=normalize(s);assert sq and ss
        new=[None,None,None];new[ax]=D[0][1+ax];new[u]=q;new[v]=s
        H.append((sq*ss,*new))
    return H

def compress(D):
    details=[]
    while True:
        old=len(D)
        for ax in range(3):
            g=defaultdict(list)
            for r in D:g[r[1+ax]].append(r)
            nxt=[];changes=[]
            for rows in g.values():
                Z=block(rows,ax) if len(rows)>1 else rows
                if len(Z)<len(rows):changes.append([len(rows),len(Z)])
                nxt.extend(Z)
            D=nxt
            if changes:details.append([ax,changes])
        if len(D)==old:return D,details

if __name__=='__main__':
    files=[Path(z) for z in sys.argv[1:]] or sorted((OLD/'schemes').glob('*_Q.txt.gz'))
    results=[]
    for f in files:
        S,D=read(f);R,ds=compress(D)
        if len(R)<len(D):
            name='x'.join(map(str,S))+f'_m{len(R)}_common_factor_Q.txt.gz';write(BASE/name,S,R)
            print('CANDIDATE',f.name,len(D),len(R),name,ds,flush=True)
        results.append(dict(file=f.name,old=len(D),new=len(R),reductions=ds))
    with (BASE/('C-FMM-13-exact-block-rank-'+str(len(files))+'.json')).open('x') as out:json.dump(results,out,indent=2);out.write('\n')

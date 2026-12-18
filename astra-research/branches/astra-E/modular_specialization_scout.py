"""Specialize exact rational witness, then perform exact merges in F_p."""
from collections import Counter
from itertools import product
from pathlib import Path
from time import perf_counter
import gzip,json,sys
from merge_weighted_pairs_exact import load,read
HERE=Path(__file__).resolve().parent

def canonical(U,p):
    z=[(i,x%p) for i,x in U if x%p]
    if not z:return (),0
    u=z[0][1];v=pow(u,-1,p)
    return tuple((i,a*v%p) for i,a in z),u

def reduce(D,p,a):
    h=(a+1)%3;k=(a+2)%3;G={}
    for i,w,X in D:
        t=(X[h],X[k]);V=G.get(t)
        if V is None:V=(i,{})
        j,Z=V
        for u,q in X[a]:
            z=(Z.get(u,0)+w*q)%p
            if z:Z[u]=z
            else:Z.pop(u,None)
        G[t]=V
    out=[]
    for (U,V),(i,H) in G.items():
        X=[(),(),()];X[h]=U;X[k]=V;X[a],w=canonical(sorted(H.items()),p)
        if w:out.append((i,w,tuple(X)))
    return out

def run(filename,P):
    before=perf_counter();path=HERE/filename
    with gzip.open(path,'rt') as s:shape,n=load(s);Q=list(map(read,s));assert len(Q)==n
    data=[]
    for p in P:
        actual=[i for i,(w,F) in enumerate(Q) if w.denominator%p==0]
        if actual:
            print(p,'pole terms',len(actual),flush=True);continue
        D=[];D0=[]
        for i,(w,F) in enumerate(Q):
            W=[canonical(V,p) for V in F];t=w.numerator*pow(w.denominator,-1,p)%p
            for v,s in W:t=t*s%p
            if t:D.append((i,t,tuple(v for v,s in W)))
            else:D0.append(i)
        S=[len(D)];method=[]
        while True:
            m=len(D)
            for a in range(3):
                B=reduce(D,p,a);S.append(len(B))
                if len(B)<len(D):method.append((a,len(D)-len(B)))
                D=B
            if len(D)==m:break
        row=dict(prime=p,rank=len(D),initial=n,steps=S,field_zero_terms=len(D0),merges=method)
        print(json.dumps(row),'seconds',round(perf_counter()-before,1),flush=True);data.append(row)
        tag='x'.join(map(str,shape))+f'_m{len(D)}_F{p}_specialized'
        if len(D)<n:
            with gzip.open(HERE/(tag+'.txt.gz'),'wt') as out:
                out.write(' '.join(map(str,('FMMQ1',*shape,len(D))))+'\n')
                for i,w,V in D:
                    N=[w,1]
                    for F in V:N += [len(F)]+[z for H in F for z in H]
                    out.write(' '.join(map(str,N))+'\n')
            row['file']=tag+'.txt.gz';row['source']=filename
        (HERE/(path.name.removesuffix('.txt.gz')+'-finite-field-scout.json')).write_text(json.dumps(data,indent=2))
if __name__=='__main__':run(sys.argv[1],[int(p) for p in sys.argv[2:]])

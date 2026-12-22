#!/usr/bin/env python3
from pathlib import Path
import sys
H=Path(__file__).resolve().parent
sys.path.insert(0,str(H.parent/'integral-rectangular'))
sys.path.insert(0,str(H.parent/'integral-square-next'))
from ragged_pan import *
from collections import defaultdict
H=Path(__file__).resolve().parent
def baselines(cap,data):
    D=H.parents[1]/'astra-D'
    known=[((8,8,8),336,'D1047'),((8,8,12),528,'D1070'),((8,12,12),720,'D1071'),
        ((8,16,16),1248,'D1069'),((12,16,16),1824,'D1069'),((16,16,20),2928,'D1069'),
        ((19,)*3,4033,'E ragged Pan'),((21,)*3,5312,'E ragged Pan'),((23,)*3,6801,'E ragged Pan'),((25,)*3,8605,'E ragged Pan')]
    for f in D.glob('*_Z_D*-certificate.json'):
        m=__import__('re').match(r'(\d+)x(\d+)x(\d+)_m(\d+)_Z_D(58|59|60|62|79)-',f.name)
        if m:
            a,b,c,r,d=m.groups();known.append((tuple(sorted(map(int,(a,b,c)))),int(r),f.name))
    for n in range(4,cap+1,4):
        d=n//2+1;r=2*(d**3-d)//3+2*d**3+7*d*d;known.append(((n,)*3,r,'signed Pan'))
    for n,r in [(18,3375),(22,5954),(26,9538),(28,10565),(30,12917)]:
        if n!=30:known.append(((n,)*3,r,'explicit same-scope earlier control'))
    C,K=prior(cap,data,known)
    P=[]
    for q,r in C.items():
        n=max(q)*2
        if n<=cap:
            v,o,_=pairbest(q,q)
            P.append((tuple(x*2 for x in q),r+3*v,'uniform-grain Pan with Strassen'))
    P+=[(tuple(x*4 for x in q),r*48,'ordinary D1069 with same corpus')for q,r in C.items()if max(q)*4<=cap and q.count(1)<=1]
    return prior(cap,data,known+P)
def main():
    cap=int(sys.argv[1])if len(sys.argv)>1 else 48
    data=load();C,K=baselines(cap,data)
    N={};new=[]
    for q,r in C.items():
        if max(q)*4>cap or min(q)<=1:continue
        v,o,swap=pairbest(q,q)
        n=tuple(4*k for k in q)
        R0=48*r;R=24*min(v,2*r)
        x=dict(shape=n,leaf=q,ordinary_D1069=R0,hybrid_nominal=R,matched_prior=C[n],prior_recipe=K[n],pairprice=v,overlaps=o)
        N[n]=x
        if v<2*r:
            print(q,R0,R,C[n],v,o,flush=True)
            if R<C[n]:new.append(x)
    f=H/f'uniform-price-cap{cap}.json';f.write_text(json.dumps(dict(output=list(N.values()),hits=new,source_sha=sh(CAT)),separators=(',',':'))+'\n')
    p=H/f'strong-prior-cap{cap}.json';p.write_text(json.dumps([[list(k),v,K[k]]for k,v in C.items()],separators=(',',':'))+'\n');print(h,len(new)) if False else print(f,len(new))
if __name__=='__main__':main()

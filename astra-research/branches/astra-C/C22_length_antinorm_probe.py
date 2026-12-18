"""Probe a lower bound for all C10 length schedules via concave piecewise-linear antinorms."""
from collections import defaultdict
from math import sqrt
from pathlib import Path
import json,sys
P=Path(__file__).resolve().parent

def hull(D,eps=1e-10):
    H=[]
    for (x,y),w in sorted(D.items(),key=lambda z:(z[0][0],z[0][1],len(z[1]),z[1])):
        if H and y>=H[-1][1]-eps:continue
        while len(H)>=2:
            a,b,_=H[-2];c,d,_=H[-1]
            if (d-b)*(x-c)>=(y-d)*(c-a)-eps:H.pop()
            else:break
        H.append((x,y,w))
    return H

def run(c,n):
    x=1/c;t=1+2*x;r=(x+sqrt(x*x+4*t))/2;w=t/r
    def transform(A,l):
        a,b=A
        if l=='A':return (t*a/r,(x*a+b)/r)
        return ((a+x*b)/r,t*b/r)
    Q={(w,1.):'L',(1.,w):'R'};H=hull(Q)
    hist=[]
    for i in range(n):
        D={(a,b):k for a,b,k in H}
        for a,b,k in H:
            for z in 'AB':
                v=transform((a,b),z);D.setdefault(tuple(round(d,14) for d in v),k+z)
        J=hull(D);t0=set(w for a,b,w in H);t1=set(w for a,b,w in J);hist.append([i,len(J), sorted(t1-t0)])
        H=J
        if t0==t1:break
    print(c,len(H),hist[-1], [w for a,b,w in H][:30],flush=True)
    return dict(c=c,steps=hist,facets=H)

if __name__=='__main__':
    C=[int(x) for x in sys.argv[1:]] or [3,4,5,7,10,16,25,40,64,100];Z=[run(c,900) for c in C];
    (P/'C-FMM-29-asymptotic-length-antinorm-probe.json').write_text(json.dumps(Z,indent=2)+'\n')

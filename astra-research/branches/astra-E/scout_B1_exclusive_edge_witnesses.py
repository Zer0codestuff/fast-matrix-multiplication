"""Detect the pair-exclusive C coefficient that limits kills to O(d)."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product
import os,sys,json
from scout_E28_with_B_oblique_crop import B,HERE,circuit
from finite_e20_d13_orbit_kernel import marked,axes
from complete_fmm_crop import rows

def run(d=19):
    p=HERE/'E20-B1-higher-orbit-crop-screen-d19.json';Q=json.load(open(p))['free_candidates'];cwd=os.getcwd();os.chdir(B)
    try:ra=circuit(d,variant='e20',meta=True)
    finally:os.chdir(cwd)
    S,T,O,W,sy,fr,tags=ra;a,b,c=S;C=rows(T[2]);R=axes(d);I=[{u:i for i,u in enumerate(U)} for U in R];u,v,w,z=6,7,8,9
    out=[]
    for r in Q:
        k,V,s=r['physical'];i=tags.index((k,tuple(V),s));c=C(O[2][i]);E=[]
        def f(q,j,i,k):return c.get(I[2][(q,j)]*a+I[0][(i,k)],F(0))
        for p,q in product(range(2),repeat=2):
            cb=f(p,w,q,z)
            for i,j in ((u,v),(v,u)):
                c0=f(p,i,q,j)-f(p,i,q,z)-f(p,w,q,j)+cb
                if c0:E.append([p,i,q,j,str(c0)])
        out.append(dict(term=r['tag'],exclusive=E));print(r['tag'],E,flush=True)
    (HERE/f'E20-B1-exclusive-edge-witnesses-d{d}.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':run()

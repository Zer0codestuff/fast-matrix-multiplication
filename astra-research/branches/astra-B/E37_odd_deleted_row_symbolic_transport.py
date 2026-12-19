"""Classify the deleted-row protected slice in a fixed canonical coordinate basis."""
from fractions import Fraction as F
from itertools import product
from functools import cache
from collections import Counter,defaultdict
import json,sys
from compile_E37_odd_shear import scrape
from compile_E35_odd_steiner import build_map, raw_module, rebase, explicit_completion, drops,trace,live,E,HERE,System

def run(n):
    d=n//2;P,Q=rebase(n);Fill,S=explicit_completion(n,(0,1));M=raw_module(n,False)
    meta,projection,tag_set,bad=scrape(n,(0,1));old=drops(d,(0,1),True);tags=[(k,w,h) for f,T in trace(M,d) for (k,w,h) in T if (k,w,h) not in old]
    A,U=build_map(n,0,S,Fill,P,Q,True,True,old,tuned=True,external=True,project=projection,row_ghost=True);X=meta['after'][0]*meta['after'][1];idx={t:i for i,t in enumerate(tags)}
    @cache
    def dh(i):
        if i<0:return {p:-v for p,v in dh(-i).items()}
        if i<=X:return {}
        if i<=A.n:return {i-X-1:F(1)}
        k,x,y=A.code[i];
        if k=='S':return {j:v*y for j,v in dh(x).items()}
        r=dict(dh(x))
        for p,v in dh(y).items():
            w=r.get(p,F(0))+v
            if w:r[p]=w
            else:r.pop(p,None)
        return r
    reps=[t for t,v in bad.items() if 0 in v and 2 not in v];H=System()
    for t in reps:H.add(dh(U[idx[t]]),{},t)
    E=[]
    for i,(V,_,W) in sorted(H.R.items()):
        E.append(dict(pivot=i,eq=[(j,str(v)) for j,v in sorted(V.items())],tags=[(t,str(v)) for t,v in W.items()]))
    print(n,len(E),Counter(t[0] for t in reps));print('protected',[(q['pivot'],q['eq']) for q in E]);print('pivots',[(q['pivot'],list(q['tags'])[:3]) for q in E]);
    plan=json.load(open(HERE/f'E37-ODD-ROW-COMPLETION-n{n}.json'))['selected']['pivot_tags'];S0=[]
    for k,V,w in plan:
        t=(k,tuple(V),w);S0.append((t,[(j,str(c)) for j,c in sorted(dh(U[idx[t]]).items())]))
    (HERE/f'E37-ODD-ROW-DERIVATIVE-n{n}.json').write_text(json.dumps(dict(n=n,pivots=E,all_protected=reps,selected_raw_pivot_rows=S0),indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]))

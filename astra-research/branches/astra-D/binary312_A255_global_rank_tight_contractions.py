"""Full 313-slot fixed-axis mask obstructions using exact F2 slice ranks of MM."""
from pathlib import Path
from collections import Counter
import json
from binary312_trade_census import bits,load_all,N,exact,target

def run():
  T=load_all()[0];assert exact(T)==target and len(T)==313
  result=[]
  for h in range(3):
    nr,nc=N[h],N[(h+1)%3]; remaining=N[(h+2)%3]; M=(1<<nc)-1
    result_h=dict(axis=h,sharp=[],rank1_census={},protected=[])
    C=Counter();S=[];protected=0;best=None
    for a in range(1,1<<nr):
      L=[0]*nc
      for i,t in enumerate(T):
        v=0
        for r in bits(a):v^=(t[h]>>(r*nc))&M
        for j in bits(v):L[j]|=1<<i
      b=0
      for q in range(1,1<<nc):
        e=(q&-q).bit_length()-1;b^=1<<e
        s=(S0^L[e]) if q>1 else L[e]
        S0=s
        w=s.bit_count();C[w]+=1;assert w>=remaining
        if w==remaining:
          S.append((a,b,s));protected|=s
        if best is None or w < best[0]:best=(w,a,b,s)
    result_h.update(sharp=[(a,b,list(bits(s)))for a,b,s in S],rank1_census=dict(sorted(C.items())),protected=list(bits(protected)),minimum=best[0],minimum_excess=best[0]-remaining)
    print(h,len(S),len(list(bits(protected))),best[0],dict(sorted(C.items())[:12]),flush=True)
    result.append(result_h)
  Path('binary312_A255_global_rank_tight_contractions_result.json').write_text(json.dumps(result,indent=2)+'\n')

if __name__=='__main__':run()

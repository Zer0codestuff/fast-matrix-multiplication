#!/usr/bin/env python3
"""Verify all full-support dyad switches of each known rank-47 seed."""
from split_incident_flip import *
from collections import Counter
def mr(x):return len(system_cols([(x>>(4*i))&15 for i in range(4)]))
def signature(S):return sum(mr(v) for t in S for v in t)
def main():
  G=[]
  for n in ('AT47','KM47','C3','C4','C5'):
    S=read(n)
    out=json.loads((H/f'{n}_ambient_pairspan_rankone.json').read_text())
    e=[(o['mode'],t['a'],t['b']) for o in out for t in o['actual'] if t['size']==47]
    assert len(e)==1
    m,a,b=e[0];j,k=(m+1)%3,(m+2)%3
    x=[0]*3;x[j]=a;x[k]=b
    V=[]
    for i,t in enumerate(S):
        q=t[m];U=[list(x0) for x0 in S]
        for x0 in U:x0[m]^=q
        X=x[:];X[m]=q;U[i]=X
        assert xor_words(rank1(*x,shape) for x in U)==goal and all(all(x) for x in U)
        V.append({'source':i,'mode':m,'parameter':q,'rank_sum_signature':signature(U),'terms':U})
    print(n,'mode',m,'extra factors reused',a in [t[j] for t in S],b in [t[k] for t in S],
          'original',signature(S),'switches',dict(sorted(Counter(u['rank_sum_signature'] for u in V).items())),flush=True)
    G.append({'name':n,'mode':m,'extra':[a,b],'switches':V})
  (H/'global_pairspan_switches.json').write_text(json.dumps(G,separators=(',',':'))+'\n')
if __name__=='__main__':main()

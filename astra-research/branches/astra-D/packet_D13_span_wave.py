"""Simultaneous first span-contact waves, avoiding the overly permissive full collapse."""
from pathlib import Path
from itertools import combinations
from collections import Counter,defaultdict
import json,itertools,contextlib,io,time
from verify_tensor import read
from invariant_gauge import val3,norm
with contextlib.redirect_stdout(io.StringIO()):
 from packet_external_lines import span
 from packet_smith_barrier import parts,smith_part
src=Path('packet_iterated_span_closure.py').read_text()
exec(src[src.index('P=65521'):src.index('G,trace=run()')])
f=Path('FMM-D13-313-35-dirty-scheme.json');dims,T,_,_,h=read(f)
T=[norm(a,w) for w,*a in T]
n,m,p=dims;N=[n*m,m*p,p*n]
C=json.load(open('smith_contacts_D13_result.json'))[0]
whole=parts(T,len(T),C['rows'],'same-axis-and-initial-neutral-contacts')
logs=[]
for wave in range(9):
    s=[init(v) for v in whole];b=len(s)
    root=list(range(b))
    def rt(i):
        while root[i]!=i: i=root[i]
        return i
    joins=[]
    for i,j in combinations(range(b),2):
        if len(whole[i])<=1 and len(whole[j])<=1:continue
        if rt(i)==rt(j):continue
        k=contact(s[i],s[j])
        if k is not None:
            root[rt(j)]=rt(i);joins.append(dict(first=whole[i],second=whole[j],mode=k))
    G=defaultdict(list)
    for i,w in enumerate(whole):G[rt(i)].extend(w)
    whole=sorted([sorted(g) for g in G.values()],key=lambda v:(-len(v),v))
    data=[];slack=[]
    for D in whole:
        v=[val3(T[k][0]) for k in D if val3(T[k][0])<0]
        if not v:continue
        R=[smith_part(T,D,N,k0) for k0 in range(3)]
        b=[len(v),-sum(v)];l=[max(a+b for a,b in R),max(2*a+b for a,b in R)]
        r=dict(packet=D,actual=b,lower=l, D13_winner_overlap=list(sorted(set(D)&{65,117,147,306,287,270,71})))
        data.append(r)
        if b!=l:slack.append(r)
    rec=dict(wave=wave+1,sizes=dict(Counter(map(len,whole))),joins=joins,dirty_packets=data,slack=slack)
    logs.append(rec)
    print(wave+1,rec['sizes'],'joins',len(joins),'slack',len(slack),flush=True)
    (Path('packet_D13_span_wave_result.json')).write_text(json.dumps(dict(source=h,waves=logs),indent=2)+'\n')
    if not joins:break

"""A separate same-ring closure benchmark of C's proposed first six local moves."""
from audit_E_scope import run, tables, HERE as D
from pathlib import Path
import math,json
C={(14,16,16):2098,(16,18,18):2876,(17,20,20):3753,(18,20,20):3822,
   (19,22,22):4876,(20,22,22):4952}
F={(N-2,N,N):(N**3+9*N*N+17*N+12)//3-16*(N//2)-2 for N in range(8,41,2)}
def report(sc, candidates):
    out=[]
    for f,k in candidates.items():
        fmt='x'.join(map(str,f))
        base=sc[fmt]
        row=dict(shape=f,new=k,prior=base['rank'],saving=base['rank']-k,prior_tree=base['comparison'],
            direct_catalog={n:s[f] for n,s in tables.items() if f in s and 'user-' not in n})
        out.append(row)
    return out
T=list(sorted(set(C)|set(F)))
data={}
for cap in (40,64):
 for loc in (True,False):
    for mode in ('Q/Z','permissive'):
        sc=run(cap,mode,True,loc,T)['result']
        data[f'{cap}|{mode}|{"local" if loc else "public"}']={'explicit_transfer':report(sc,C),'hypothetical_formula_not_proved_here':report(sc,F)}
(D/'audit_C17_scope_result.json').write_text(json.dumps(data,indent=2)+'\n')
for k in ['64|Q/Z|local','64|Q/Z|public','64|permissive|public']:
 print(k)
 for mode, v in data[k].items():print(mode,[(x['shape'],x['new'],x['prior'],x['saving']) for x in v])

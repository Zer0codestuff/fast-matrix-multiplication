"""Prior closure and fair five-vs-six scopes for E's extra exact cut."""
from audit_E_scope import ROOT,HERE as D,tables,run
import json
E=D.parent/'astra-E';C=D.parent/'astra-C'
raw=json.load((C/'C-FMM-17-final-summary.json').open())['certificates']
C17={tuple(map(int,f.split('x'))):x['new'] for f,x in raw.items()}
finite={(29,34,34):16085,(31,36,36):18928,(33,38,38):22083,(35,40,40):25566}
N=lambda d:2*d
R=lambda d:(N(d)**3+9*N(d)**2+17*N(d)+12)//3
T=[(2*d-5,2*d-1,2*d) for d in range(6,33)]
F5={(2*d-5,2*d,2*d):R(d)-39*d-11 for d in range(6,65)}
F5E={k:v-7 for k,v in F5.items()}
F6={(2*d-5,2*d-1,2*d):R(d)-41*d-14 for d in range(6,65)}
out={}
for i,extra in enumerate([{}, {'C17 already known':C17}, {'C17 already known':C17,'E five finite':finite},
    {'C17 already known':C17,'E five finite':finite,'E five theorem':F5}, 
    {'C17 already known':C17,'E five finite':finite,'E five theorem plus seven':F5E}]):
    tables.update(extra)
    X=run(64,'Q/Z',True,True,T)['result']
    out[str(i)]={
       'extra':list(extra),
       'rows':[dict(d=f[2]//2, shape=f, E_six=F6[f], comparator=X['x'.join(map(str,f))]['rank'],
                    saving=X['x'.join(map(str,f))]['rank']-F6[f]) for f in T]}
    for k in extra:tables.pop(k)
(D/'audit_E_six_scope_result.json').write_text(json.dumps(out,indent=2)+'\n')
for k,x in out.items():print(k,x['extra'],[(r['d'],r['E_six'],r['comparator'],r['saving']) for r in x['rows'] if r['saving']>0],flush=True)

"""Cross-check all C17 closure changes by a separate implementation and stable sources."""
from audit_E_scope import HERE as D,ROOT,tables
from pathlib import Path
import math,json,gzip,csv,subprocess
C=D.parent/'astra-C';E=D.parent/'astra-E'
summary=json.load((C/'C-FMM-17-final-summary.json').open())
cs={tuple(map(int,f.split('x'))):x['new'] for f,x in summary['certificates'].items()}
es={(29,34,34):16085,(31,36,36):18928,(33,38,38):22083,(35,40,40):25566}
old=json.load(gzip.open(ROOT/'baselines.json.gz','rt'))
sources_old={s:{tuple(r[:3]):r[3] for r in d} for s,d in old['ranks'].items()}
local={tuple(map(int,r['format'].split('x'))):int(r['products']) for r in csv.DictReader(open(ROOT/'results.csv'))}
def close(N,U,cap_sources):
    txt=''.join(f'{a} {b} {c} {r} {i+1}\n' for i,s in enumerate(U) for (a,b,c),r in U[s].items())
    args=[str(D/'audit_E_close.run'),str(N),'pad' if cap_sources else 'nopad','allranks']
    o=subprocess.run(args,input=txt,text=True,capture_output=True,check=True)
    return {tuple(row[:3]):row[3] for row in json.loads(o.stdout)}
def diff(a,b):
    assert set(a)==set(b) and all(a[x]>=b[x] for x in a)
    return {x:(a[x],b[x]) for x in a if b[x]<a[x]}
def scen(N,U,pad,include_e=False):
    a=close(N,U,pad);b=close(N,U|{'C17':cs},pad)
    A=diff(a,b)
    def row(x):return dict(formats=len(x),direct=sum(j in cs for j in x),derived=sum(j not in cs for j in x),
        gain=sum(a-b for a,b in x.values()),max_gain=max((a-b for a,b in x.values()),default=0),
        rows=[[*j,*x[j]] for j in sorted(x)])
    out={'C17':row(A)}
    if include_e:
        x=close(N,U|{'E finite':es},pad);y=close(N,U|{'E finite':es,'C17':cs},pad)
        E0=diff(a,x);EC=diff(x,y);CE=diff(b,y)
        out|={'E finite':row(E0),'C17 supplemental to E':row(EC),'E supplemental to C17':row(CE),
            'outcome':row(diff(a,y)),'overlap_C_E_priors':len(set(A)&set(E0))}
    return out
S=scen(32,sources_old|{'previous local 55':local},False)
c_by_shape={tuple(map(int,r['shape'].split('x'))):(int(r['previous_closure']),int(r['new_closure'])) for r in csv.DictReader((C/'C-FMM-17-closure-changes.csv').open())}
independent={tuple(r[:3]):tuple(r[3:]) for r in S['C17']['rows']}
S['matches_C_CSV_70_exactly']=independent==c_by_shape
S['unexpected']=[(a,b) for a,b in independent.items() if c_by_shape.get(a)!=b]
S['missing']=[(a,b) for a,b in c_by_shape.items() if independent.get(a)!=b]
assert S['matches_C_CSV_70_exactly']
strict={k:v for k,v in tables.items() if 'permissive' not in k}
permissive=tables
D0={'pinned-project-original-cap32':S,
    'renewed-classQ-cap32':scen(32,strict,False),
    'renewed-classQ-cap64':scen(64,strict,True,True),
    'renewed-permissive-cap64':scen(64,permissive,True,True)}
(D/'audit_C17_all_closure_result.json').write_text(json.dumps(D0,indent=2)+'\n')
for k,g in D0.items():print(k,{j:({b:c for b,c in y.items() if b!='rows'} if isinstance(y,dict) else y) for j,y in g.items()})

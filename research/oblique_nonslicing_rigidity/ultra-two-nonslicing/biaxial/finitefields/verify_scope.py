"""Check every finite prime-field requirement occurs in verified rank records."""
from pathlib import Path
from replay_f2 import core_set
import json,sys
P=Path(__file__).parent
n=int(sys.argv[1]) if len(sys.argv)>1 else 25
F=json.loads((P/'verified_f2.json').read_text());assert F['bound']>=n and F['violations']==0
exact=set();witnesses=0
sets=[('odd_witness.tsv','verified_odd.json')]
if n>18:sets.append(('odd25_witness.tsv','verified_odd25.json'))
for src,rec in sets:
 rows=(P/src).read_text().splitlines();J=json.loads((P/rec).read_text());assert len(rows)==J['witnesses'] and J['violations']==0;witnesses+=len(rows)
 for l in rows:
  m,p,a,c,L,q,r,t,s=map(int,l.split()); assert q in (3,5,7,11) and r==t==min(m*p,L*a*c) and s>=1;exact.add((m,p,a,c,L,q))
S=core_set(n);req={(*z,q)for z in S for q in (3,5,7,11)if q<=max(z[2:4]) and min(z[2:4])>1}; assert req<=exact,sorted(req-exact)[:20]
print(json.dumps(dict(width_limit=n,all_fields=True,balanced_cores=len(S),explicit_binary_witnesses=F['normalized_cores'],explicit_odd_witnesses_total=witnesses,nonunit_odd_witnesses_required=len(req),theory='prime-field witness extends; larger fields by individual-degree interpolation; one-axis, reflection and two-cover all fields'),indent=2))

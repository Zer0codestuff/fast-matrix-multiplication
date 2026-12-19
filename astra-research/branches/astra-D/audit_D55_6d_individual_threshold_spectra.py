from pathlib import Path
from collections import Counter
import json
from audit_D42_localization_spectra import analyse
from audit_D38_multilevel_outer_flags import read_atom,E,D0
J=next(q for q in json.loads((E/'E48-exact-outer-rational-gauge-masks.json').read_text())if q['source_id']==14)
D={z.get('file'):z for z in json.load(open(D0.parents[2]/'.local/ref/renew/solven.json'))['schemes']if z.get('file')}
X=J['source'];Q=X['shape'];T=read_atom(Q,D[X['file']]);U=J['flags'][2]
W=[]
for r in range(1,6):
 V=analyse(T,2,[((k,),G)for k,G in U[r]],emit=False,thresholds=(r,))
 S=Counter(tuple(tuple(s['primes'])for s in x['minimal_localizations'])for x in V)
 W.append(dict(threshold=r,profiles=len(V),spectrum=[[a,b]for a,b in sorted(S.items())],data=V))
 print(r,S,flush=True)
Path('audit_D55_6d_individual_threshold_spectra_result.json').write_text(json.dumps(W,indent=2)+'\n')

"""Full localization spectrum of each 6D rational maximal support profile."""
from pathlib import Path
from collections import Counter
import json
from audit_D42_localization_spectra import analyse
from audit_D38_multilevel_outer_flags import read_atom,E,D0
J=next(q for q in json.loads(Path('audit_D38_multilevel_outer_flags_p4_p6_fast_result.json').read_text())if q['source_id']==14)
D={z.get('file'):z for z in json.load(open(D0.parents[2]/'.local/ref/renew/solven.json'))['schemes']if z.get('file')}
X=J['source'];Q=X['shape'];T=read_atom(Q,D[X['file']]);U=J['complete_flags'][2]
assert all(m[3:]==[0,0]for m,G in U)
V=analyse(T,2,[(m[:3],G)for m,G in U],emit=False)
S=Counter(tuple(tuple(s['primes'])for s in x['minimal_localizations'])for x in V)
Path('audit_D55_6d_localization_spectra_result.json').write_text(json.dumps(dict(source=X,axis=2,profiles=len(V),spectrum=[[a,b]for a,b in sorted(S.items())],data=V),indent=2)+'\n')
print(S,flush=True)

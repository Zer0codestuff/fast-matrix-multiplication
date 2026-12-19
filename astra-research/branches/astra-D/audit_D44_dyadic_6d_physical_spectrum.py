"""Minimum localization of the actual 6D gauge profiles selected for two D43 physical recipes."""
from pathlib import Path
import json
from audit_D42_localization_spectra import analyse
from audit_D38_multilevel_outer_flags import read_atom,E,D0
J=json.loads(Path('audit_D41_retarget_unbalanced_expanded_astra_d5_s12-14-19-20_result.json').read_text())
D={z.get('file'):z for z in json.load(open(D0.parents[2]/'.local/ref/renew/solven.json'))['schemes']if z.get('file')}
F=next(q for q in json.loads(Path('audit_D38_multilevel_outer_flags_p4_p6_fast_result.json').read_text())if q['source_id']==14)
Q=tuple(F['source']['shape']);T=read_atom(Q,D[F['source']['file']]);O=[]
for X in J['winners']:
 if X['shape'] not in ([26,52,94],[27,52,94]):continue
 j=X['permutation'][X['varied_axis']]
 M=F['complete_flags'][j][X['flag']]
 C=analyse(T,j,[M])[0]
 C0=dict(shape=X['shape'],old=X['old'],new=X['new'],full_flag_id=X['flag'],source=F['source'],axis=j,spectrum=C)
 O.append(C0);print(C0,flush=True)
 Path('audit_D44_dyadic_6d_physical_spectrum_result.json').write_text(json.dumps(O,indent=2)+'\n')

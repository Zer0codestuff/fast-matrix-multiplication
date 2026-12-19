"""Focus on 4D profiles unattainable when inverting just 2 or just 3."""
from pathlib import Path
import json,sys
from audit_D42_localization_spectra import analyse
from audit_D38_multilevel_outer_flags import read_atom,E,D0

def run():
 J=json.loads(Path('audit_D42_smith_flag_catalog_result.json').read_text())
 R=next(q for q in J if q['source_id']==12)
 x=R['axes'][0]['comparisons'];F=[{tuple(p)for p in q['lost_Q']}for q in x if 'lost_Q'in q]
 full=len(sys.argv)>1 and sys.argv[1]=="all";I=F[0] if full else F[1]&F[2];print("chosen lost set",len(I),flush=True)
 O=[q for q in json.loads(Path('audit_D38_multilevel_outer_flags_source12_result.json').read_text())if q['source_id']==12][0]
 C0=[(i,q)for i,q in enumerate(O['complete_flags'][0])if tuple(q[0])in I]
 Z={z.get('file'):z for z in json.load(open(D0.parents[2]/'.local/ref/renew/solven.json'))['schemes']if z.get('file')}
 M=O['source'];T=read_atom(M['shape'],Z[M['file']])
 C=analyse(T,0,[q for i,q in C0],emit=not full)
 import collections
 print(collections.Counter(tuple(tuple(P['primes'])for P in c['minimal_localizations'])for c in C),flush=True)
 for z,(i,q)in zip(C,C0,strict=True):z['profile_id']=i
 Path('audit_D42_p4_all_localization_spectra_result.json' if full else 'audit_D42_p4_composite_prime_spectrum_result.json').write_text(json.dumps(C,indent=2)+'\n')
if __name__=='__main__':run()

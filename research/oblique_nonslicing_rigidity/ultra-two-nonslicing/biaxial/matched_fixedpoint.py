"""Reclose comparator under all prior uniform-width coded recipes, crops, splits and Kronecker."""
from pathlib import Path
import subprocess,csv,json,sys
p=Path(__file__).parent.resolve();lane=p.parent
T={tuple(v[:3]):v[3] for l in (lane/'fresh96.tsv').read_text().splitlines() if(v:=list(map(int,l.split())))}
history=[];dest=p/'prior_code_closed.tsv';d=p/'code_round.tsv'
def save():dest.write_text(''.join(f'{a}\t{b}\t{c}\t{v}\t0\n'for(a,b,c),v in T.items()))
for i in range(20):
 save();subprocess.run([str(lane/'coded'),'96',str(dest),str(d)],check=True,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
 U=T.copy()
 for r in csv.DictReader(d.open(),delimiter='\t'):
  q=tuple(int(r[c])for c in 'abc');U[q]=min(U[q],int(r['fee']))
 direct=sum(U[q]<v for q,v in T.items());rec={'round':i+1,'direct_prior_code_gains':direct};history.append(rec)
 if not direct:break
 vals=json.loads(subprocess.run([str(lane/'close_local'),'96','pad','allranks'],input=''.join(f'{a} {b} {c} {r} 1\n'for(a,b,c),r in U.items()),text=True,capture_output=True,check=True).stdout)
 T={tuple(z[:3]):z[3]for z in vals};rec['additional_ordinary_gains']=sum(T[q]<v for q,v in U.items());print(rec,flush=True)
else:raise RuntimeError('No fixed point')
selected=[((26,39,72),33700),((28,42,77),41108),((26,38,92),42125),((26,47,59),33700),((3,8,9),160),((28,42,58),30831),((7,7,9),313)];J={'history':history,'selected':[[q,T[q],r,T[q]-r]for q,r in selected]};print(J,flush=True);(p/'prior_code_fixedpoint.json').write_text(json.dumps(J,indent=2)+'\n')

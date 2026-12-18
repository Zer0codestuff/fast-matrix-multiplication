"""Compare globally verified lita_bridge outputs with the existing rank closure on the Mac."""
from collections import Counter
from pathlib import Path
import csv,gzip,hashlib,json,re,sys
from lita_exact_block_rank import BASE,OLD
sys.path.insert(0,str(OLD))
from benchmarks import read_snapshot,close,fmt
from derived import leaves

def compare(files):
    fields=list(csv.DictReader(open(OLD/'results.csv')))
    prior={tuple(map(int,f['format'].split('x'))):int(f['products']) for f in fields}
    public,_,date=read_snapshot();new={};filehash={}
    for path in files:
        for l in path.read_text().splitlines():
            c=json.loads(l);k=tuple(c['shape']);num=c['rank'];
            assert c['violations']==0 and c['equations']==k[0]**2*k[1]**2*k[2]**2 and c['block_trials']>=3
            if num<new.get(k,10**20):new[k]=num
    ref,_=close(public);old,_=close({**public,'local_original':prior});latest,prov=close({**public,'local_original':prior,'local_bridge':new})
    D=[]
    for k in sorted(latest):
        if latest[k]<old[k]:
            leaf=leaves(k,prov,[]);assert any(f.endswith(':local_bridge') for f in leaf)
            D.append(dict(shape=list(k),original=old[k],new=latest[k],reference=ref[k],delta=old[k]-latest[k],via=prov[k],leaf=leaf,direct=k in new))
    with (BASE/'C-FMM-17-closure-changes.csv').open('x') as out:
        w=csv.writer(out);w.writerow(['shape','previous_closure','new_closure','public_snapshot_closure','improvement','direct','via','leaves'])
        for r in D:w.writerow([fmt(r['shape']),r['original'],r['new'],r['reference'],r['delta'],r['direct'],r['via'],' '.join(r['leaf'])])
    for k,num in new.items():
        f=next(BASE.glob(f'{fmt(k)}_m{num}_triangle_bridge_Q.txt.gz'))
        filehash[fmt(k)]=dict(file=f.name,new=num,previous_local=prior[k],previous_closure=old[k],reference_closure=ref[k],new_closure=latest[k],sha256_uncompressed=hashlib.sha256(gzip.open(f,'rb').read()).hexdigest())
    S=dict(snapshot_date=date,schemes_verified=len(new),strictly_better_than_previous_closure=sum(x['new']<x['previous_closure'] for x in filehash.values()),formats_improved=len(D),newly_derived_count=sum(not r['direct'] for r in D),max_saved=max([0]+[r['delta'] for r in D]),certificates=filehash)
    print({k:v for k,v in S.items() if k!='certificates'},flush=True)
    with (BASE/'C-FMM-17-final-summary.json').open('x') as o:json.dump(S,o,indent=2);o.write('\n')

if __name__=='__main__':compare([Path(v) for v in sys.argv[1:]])

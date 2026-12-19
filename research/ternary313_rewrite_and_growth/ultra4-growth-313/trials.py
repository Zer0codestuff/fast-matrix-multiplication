"""Prespecified binary32 panel, not evidence for a uniformly better algorithm."""
from mix import *
from replay import inp
from fractions import Fraction
from statistics import median
def run(f):
    ph=json.loads(f.read_text());T=loadcert(P/ph['base'])
    d=inp(T)+' '.join(map(str,ph['shifts']))+'\n'
    c=subprocess.run([str(P/'float32')],input=d,text=True,capture_output=True,check=True)
    stats={};panel=[]
    for l in c.stdout.splitlines():
        family,seed,a,b,classic=map(int,l.split());panel.append([family,seed,a,b,classic])
    for g,name in enumerate(['exact small integers','uniform signed','log-spread signed','alternating near-one','sparse-with-small-background']):
        rows=[p for p in panel if p[0]==g];stats[name]={'n':len(rows),'phase_wins':sum(p[3]<p[2] for p in rows),'ties':sum(p[3]==p[2] for p in rows),'phase_losses':sum(p[3]>p[2] for p in rows)}
        if g:
            q=median(Fraction(p[3],p[2]) for p in rows);stats[name]['median_phase_to_stationary_peak']=[q.numerator,q.denominator]
    return {'base':f.name,'trial_columns':['family','seed','stationary_max_error','phase_max_error','classical_max_error'],'summary':stats,'panel':panel}
if __name__=='__main__':
    if len(sys.argv)==3 and sys.argv[1]=='--verify':
        f=Path(sys.argv[2]);d=json.loads(f.read_text());assert run(P/d['base'])==d;print('verified 50 binary32 trials',f.name)
    else:
        o=run(Path(sys.argv[1]));Path(sys.argv[2]).write_text(json.dumps(o,indent=2)+'\n');print(o['summary'])

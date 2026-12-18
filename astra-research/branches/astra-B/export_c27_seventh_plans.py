"""Generate exact C27 seventh-stage plans, preserving all C branch files."""
from pathlib import Path
from itertools import product
from collections import Counter
import json,sys,time
C=Path('../astra-C').resolve()
sys.path.insert(0,str(C))
from C22_symbolic_seventh import Prior,Seventh,as_tuple,fresh_B
from e12_symbolic_fill_budget import scan

def run():
    t=time.monotonic();Z=Prior();out=[]
    for p,s in [(0,''),(1,'-mixed')]:
        P=Counter(as_tuple(z) for z,x in json.loads((C/f'C-FMM-26-seventh-pivot-orbits-n40{s}.json').read_text())['tagged'])
        if p:Z.fresh_b=fresh_B(Z)
        J=Seventh(Z,p,P);J.y=p;J.h=7;J.row=True;J.fixed=J.F
        drop=[{(a,k) for a,k in product(range(2),(0,2,3))},set(),set()];drop[p].add(J.coord)
        options=[[(a,b) for a,b in product(range(2),range(6)) if (a,b) not in L] for L in drop]
        print('checked seventh exact pivot',p,round(time.monotonic()-t,1),J.det0,J.det1,flush=True)
        a=scan(J,with_plan=True,survivor_axes=(options[p],options[(p+1)%3]))
        out.append(a);print({k:v for k,v in a.items() if k!='plan'},round(time.monotonic()-t,1),flush=True)
        Path('C27-SEVENTH-FILL-PLANS.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':run()

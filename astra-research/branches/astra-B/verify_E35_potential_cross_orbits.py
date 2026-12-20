"""C/A logical potential mixed differences with the formal gamma B row-defect chart."""
from pathlib import Path
from itertools import product
import subprocess,sys,json,time
from verify_E35_potential_orbit_derivative import data,HERE

def run(lo,hi):
 t0=time.monotonic();L=[];base=('common0','commonD','difference0');P=[(a,b,z)for a,b in product(base,repeat=2)for z in (0,1)if not z or all(t!='commonD'for t in (a,b))]
 if '--nontrivial' in sys.argv:P=[(a,b,z)for a,b,z in P if a==b=='difference0']
 for d in range(lo,hi+1):
    for a,b,z in P:
        R=data(d,b,a,z)
        nTerm=int(R.splitlines()[0].split()[-1]);
        if nTerm:
            out=subprocess.run([str(HERE/'E35_potential_orbit_derivative.run')],input=R,text=True,capture_output=True,check=True);Q=json.loads(out.stdout);assert Q['violations']==0
        else:Q=dict(d=d,term_orbits=0,coefficient_orbits=0,violations=0,nonzero_summand_entries=0)
        L.append(dict(A=a,C=b,distinct_ordinary=bool(z),**Q));print(L[-1],time.monotonic()-t0,flush=True)
 (HERE/f'B-E35-LOGICAL-POTENTIAL-CROSS-ORBITS-d{lo}-{hi}.json').write_text(json.dumps(dict(samples=L,scope='mixed A-C logical potentials, B synthetic upper row eliminated and gamma independent; full exact orbital coefficients',seconds=time.monotonic()-t0),indent=2)+'\n')
if __name__=='__main__':run(*map(int,sys.argv[1:3]))

"""Finite exact Q(m) zero checks for every one- and two-shear orbit."""
from pathlib import Path
from collections import Counter
import json,sys,time
from E37_odd_shear_symbolic import value,coords,m
p=Path(__file__).resolve().parent
def run(path):
    t0=time.perf_counter();J=json.load(open(path));Z=[];N=0
    for (n,*cut),G in J:
        if cut not in ([4],[3,4],[4,5]):continue
        pinned={0,1,2,3,*cut,15,16};canon={j:j for j in (0,1,2,3)}|{15:4,16:5}|{j:j+2 for j in cut if j>3};cut0=tuple(canon[j] for j in cut);check=set();count=Counter()
        for (f,V,r),axes in G:
            ss={};T=tuple(canon[j] if j in pinned else ss.setdefault(j,8+len(ss)) for j in V);count[f,T,r,tuple(axes)]+=1
            g=f,T,r;M0=(0,1,2,3,4)+tuple(sorted(j for j in cut0 if j>5))+tuple(range(8,10+len(ss)))
            for axis in axes:
                if (g,axis) in check:continue
                check.add((g,axis));R=list(coords(axis,M0,cut0))
                for rc in R:
                    a=value(axis,rc,g,cut0);assert not a,(cut0,g,axis,rc,a)
                N+=len(R)
        Z.append(dict(cuts=cut0,orbits=[(g,n) for g,n in sorted(count.items())],coefficient_checks=N))
        print(cut,len(check),'cumulative checks',N,'secs',round(time.perf_counter()-t0,1),flush=True)
    (p/'E38-odd-multi-shear-uniform-zero-certificate.json').write_text(json.dumps(dict(total_coefficients=N,domain='m=d-5. Existence of all selected ordinary labels; absent equality patterns omitted.',stages=Z),indent=2)+'\n')
if __name__=='__main__':run(Path(sys.argv[1]))

"""Look for independent nonnative carriers across the verified double-pole seed portfolio."""
from pathlib import Path
import itertools as it,collections as co,json
from fmm_a1276_nonlinear_pole_free_second_order_pilot import load
from fmm_a1281_static_pair_carrier_cuts import carriers
from fmm_a1237_portal_native_shears import brent
def main():
    H=[]
    for f in sorted(Path('A1236').glob('full-cleanup-boundary-*-exact-154.json')):
        S=load(f);brent(S);L=[]
        for h,g in it.permutations(range(3),2):
            R=carriers(S,h,g)
            E=[]
            for B in R:
                if not B['native']:
                    E.append(dict(indices=B['indices'],dimension=len(B['span']),
                      vectors=[[[i,str(v)]for i,v in V.items()]for V in B['span']]))
            if E:L.append(dict(fixed=h,varied=g,extras=E))
        print(f.name,[(x['fixed'],x['varied'],[(y['indices'],y['dimension'])for y in x['extras']])for x in L],flush=True)
        H.append(dict(source=str(f),extras=L))
    with Path('FMM-A1284-pole-seed-portfolio-carrier-survey-result.json').open('x')as file:json.dump(H,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()

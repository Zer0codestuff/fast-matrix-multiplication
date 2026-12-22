"""Full grids for the supergraph of ALL finite same-ray collisions."""
from pathlib import Path
import itertools as it,gzip,json
import fmm_a1263_exact_tuple_portal_pivots as p
old=p.prep
def main():
    H=[]
    for S in json.load(gzip.open('FMM-A1265-portal12-ray-contact-supergraphs.json.gz','rt')):
        mode,h=S['mode'],S['axis']
        F=p.local({'ord':None,'one':1,'zero':0}[mode])
        J=[(i,j)for B in S['data']['classes']for i,j in it.product(B,repeat=2)]
        a,b=(h+1)%3,(h+2)%3
        M={s:{36*x+y:p.mul(C,D)for x,C in F[i][a].items()for y,D in F[j][b].items()}for s,(i,j)in enumerate(J)}
        p.prep=lambda *ignore:M
        # run supports arbitrary pair width once its loop bound below was generalized to len(A).
        R=p.run(mode,h,'pair')
        H.append(dict(mode=mode,axis=h,grids=J,data=R))
    p.prep=old
    with Path('FMM-A1266-universal-same-bank-grid-pivots-result.json').open('x')as file:json.dump(H,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()

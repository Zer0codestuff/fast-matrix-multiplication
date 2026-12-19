"""Check the exact 2d+1 separable output factors on all local strong E35 sources."""
from pathlib import Path
import gzip,json,time
from install_E51_column_aggregate import load,read
from scout_band_hole_rankone import factor,Echelon
HERE=Path(__file__).resolve().parent
E=HERE.parent/'astra-E'
def run():
    t0=time.monotonic();R=[]
    for n in (17,25,27,33,39,47,59):
        d=n//2;rank=(2*n**3+21*n*n+28*n-33)//6-4*d*(d+1)-6*d-2
        q=E/f'{2*d}x{2*d}x{n}_m{rank}_Q_odd_LITA_successive_defect_fill.txt.gz';tf=q.with_name(q.name.removesuffix('.txt.gz')+'-tags.json')
        if not (q.exists() and tf.exists()):continue
        tags={(k,tuple(v),z):i for i,(k,v,z)in enumerate(json.loads(tf.read_text()))}
        V=[('edge',(i,0),s)for i in range(1,d)for s in (8,11)]+[('vert',(0,),s)for s in (0,5)]+[('boundary',(0,),26)]
        assert all(t in tags for t in V),(n,[u for u in V if u not in tags])
        I={tags[t]:t for t in V};J={};Q0=Echelon();v0=((0,1),(d-1,1),(2*d,1))
        with gzip.open(q,'rt')as f:
            S,r=load(f);assert S==(2*d,2*d,n)and r==rank
            for i,l in enumerate(f):
                if i not in I:continue
                _,W=read(l);u,v=factor(W[1],n);assert v==v0 and all(0<=idx<d for idx,z in u)
                J[I[i]]=u;Q0.add(u)
        assert len(J)==2*d+1 and len(Q0.R)==d
        for w in range(1,d):
            H={('edge',(i,0),s)for i in range(1,w)for s in (8,11)}|{('vert',(0,),s)for s in (0,5)}
            assert len(H)==2*w and all(all(i<w for i,z in J[t])for t in H),(n,w)
        R.append(dict(shape=S,d=d,rank=rank,verified_family=2*d+1,span=len(Q0.R),factor_direction=v0,verified_narrow_widths=d-1,source=q.name))
        print(R[-1],flush=True)
    (HERE/'B-E35-UNIFORM-BAND-FAMILY-AUDIT.json').write_text(json.dumps(dict(fixtures=R,secs=time.monotonic()-t0),indent=2)+'\n')
if __name__=='__main__':run()

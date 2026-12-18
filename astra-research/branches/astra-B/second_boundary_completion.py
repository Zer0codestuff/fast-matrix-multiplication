"""A second free-coordinate completion, rotating the first exact E20 witness."""
from pathlib import Path
from fractions import Fraction as F
import gc,json,sys
from complete_fmm_crop import complete

def main(d,force):
    flag,data=complete(d,0,1,F(1),'sparse',1,reusable=True)
    assert data is not None
    s,X,O,W,sy,fr=data
    print('first',s,len(W),flush=True)
    doc=[]
    for rot,i,j,v in force:
        keys=[rot,(rot+1)%3,(rot+2)%3]
        q=[[U[k] for k in keys] for U in (s,X,O)]
        args=(*q,W,[False]*len(W),set())
        z=complete(d,i,j,F(v),'sparse',1,prepared=args)
        z['axis_in_original']=rot;doc.append(z);gc.collect()
        if 'profile' in z:print('SECOND RESULT',d,rot,i,j,v,z['profile']['shape'],z['profile']['products'],z['profile']['linear'],flush=True)
    Path(f'SECOND-BOUNDARY-COMPLETION-E20-d{d}.json').write_text(json.dumps(dict(d=d,first=flag,profiles=doc),indent=2)+'\n')

if __name__=='__main__':
    d=int(sys.argv[1]);J=[(1,0,1,'0'),(1,0,1,'1'),(2,0,1,'0'),(2,0,1,'1'),(0,0,1,'0')]
    if len(sys.argv)>2:
        J=[]
        for x in sys.argv[2:]:
            a,b,c,v=x.split(',');J.append((int(a),int(b),int(c),v))
    main(d,J)

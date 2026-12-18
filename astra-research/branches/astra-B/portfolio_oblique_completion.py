"""Small exact portfolio of oblique completion constraints after E20."""
from fractions import Fraction as F
import gc,json,sys
from itertools import product
from pathlib import Path
from e12_circuit import circuit
from complete_fmm_crop import complete
from compose_e20_additive import perm

def run(d,mode):
    C=circuit(d,variant='e20')
    if mode=='forward':
        slate=[(0,1,'0','1',o) for o in ('dense','late','basic','shuffle507','shuffle802')]
        slate += [(0,1,u,v,'sparse') for u,v in product(('1','-1','1/2','-1/2'),('0','1'))]
        slate += [(i,j,'0',v,'sparse') for i,j,v in ((1,0,'0'),(1,0,'1'),(2,0,'0'),(4,0,'1'),
                                                 (0,2,'1'),(0,3,'1'),(0,17,'1'),(0,17,'-1'))]
    elif mode=='reverse':
        s,T,O,W,sy,fr=C;s,T,O,W=perm((s,T,O,W),(0,2,1))
        C=(s,T,O,W,[False]*len(W),set())
        slate=[(i,j,'0',v,'sparse') for i,j,v in ((0,1,'0'),(0,1,'1'),(1,0,'0'),(1,0,'1'),(2,0,'0'),(4,0,'1'),
                                                 (0,2,'1'),(0,3,'1'))]
        slate += [(0,1,u,'0','sparse') for u in ('1','-1','1/2','-1/2')]
    else:raise ValueError(mode)
    D=[]
    for i,j,u,v,order in slate:
        q=complete(d,i,j,F(v),order,1,prepared=C,slope=F(u));D.append(q);gc.collect()
        if 'profile' in q:
            p=q['profile'];print('OBLIQUE',mode,d,i,j,u,v,order,p['shape'],p['products'],p['linear'],flush=True)
        Path(f'CROP-OBLIQUE-PORTFOLIO-d{d}-{mode}.json').write_text(json.dumps(D,indent=2)+'\n')

if __name__=='__main__':run(int(sys.argv[1]),sys.argv[2] if len(sys.argv)>2 else 'forward')

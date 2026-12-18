from pathlib import Path
from fractions import Fraction as F
import json,sys
import refine_lita_gauge as g

def run(prefix='E20-PORTFOLIO-TRACE',passes=3,regular=512):
 name='21x26x25';p=Path(f'{prefix}-{name}.json');A=json.loads(p.read_text())
 def loader(n):
    assert n==name
    return tuple(A['format']),A['rank'],[],list(map(F,A['base_weights'])),A['source']
 g.load=loader
 g.run(name,passes,prefix,True,False,True,regular)
if __name__=='__main__':run(sys.argv[1] if len(sys.argv)>1 else 'E20-PORTFOLIO-TRACE',int(sys.argv[2]) if len(sys.argv)>2 else 3,int(sys.argv[3]) if len(sys.argv)>3 else 512)

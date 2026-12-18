"""Evaluate sixth-coordinate bounds against prior and E12-inclusive Q/Z closures."""
from pathlib import Path
import sys,json
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'astra-D'))
import audit_E_scope as D

def rank(d):
    n=2*d;return (n**3+9*n*n+17*n+12)//3

if __name__=='__main__':
 T=[(2*d-5-(a==0),2*d-(a==1),2*d-(a!=1)) for d in () for a in ()]
 T=[t for d in (17,18,19,20) for t in ((2*d-6,2*d,2*d),(2*d-5,2*d-1,2*d))]
 A=D.run(64,'Q/Z',True,True,T);B=D.run(64,'Q/Z',True,False,T)
 for d in range(13,65):D.put('E12-full-proven-Q',(2*d-5,2*d,2*d),rank(d)-39*d-18)
 C=D.run(64,'Q/Z',True,True,T)
 out=dict(prior=A,external=B,including_E12=C)
 (HERE/'six-cut-closure-64.json').write_text(json.dumps(out,indent=2));
 for type,j in out.items():print(type,{k:v['rank'] for k,v in j['result'].items()})

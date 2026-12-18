"""Cap64 prior Q/Z closure and sequential local families; read D indexes, write E only."""
from pathlib import Path
import sys,json
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'astra-D'))
import audit_E_scope as D
from compare_six_cut_closure import rank

if __name__=='__main__':
 T=[t for d in (17,18,19,20) for t in ((2*d-8,2*d,2*d),(2*d-7,2*d,2*d),(2*d-6,2*d-1,2*d))]
 A=D.run(64,'Q/Z',True,True,T);B=D.run(64,'Q/Z',True,False,T)
 for d in range(13,65):
    n=2*d
    for s,k in [((n-5,n,n),39*d+18),((n-6,n,n),43*d+33),((n-5,n-1,n),44*d+12)]:
        D.put('E12-and-E13-proven-Q',s,rank(d)-k)
 C=D.run(64,'Q/Z',True,True,T)
 out=dict(prior=A,external=B,including_E12_E13=C)
 (HERE/'partial-chain-closure-64.json').write_text(json.dumps(out,indent=2));
 for type,j in out.items():print(type,{k:v['rank'] for k,v in j['result'].items()})

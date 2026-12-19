"""Recheck the five surviving common-basis labels with all dual sizes and slope cuts."""
import argparse,json,glob
from pathlib import Path
import numpy as np
from fmm_involution_hk_circuit import dense_source
from fmm_involution_hk_support import test_case

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
    base=json.loads(Path('C-FMM-71-HK-open-Segre-strata.json').read_text())[0]
    f=glob.glob('../../../.local/ref/FastMatrixMultiplication/schemes/**/'+base['src'],recursive=True)[0]
    A,Y,C,_=dense_source(f)
    # Appended column is fixed and is unused by either mixed block.
    A=np.vstack((A,np.zeros(6,dtype=int)));C=np.vstack((C,np.zeros(6,dtype=int)))
    out=[]
    for r in base['rows']:
        for b in r['potential']:
            assert r['fix'][-1]==11 and all(x is None for x in b['exceptions'])
            q=test_case(A,C,r['fix'],b['common_basis'],slopes=True)
            out.append(dict(fix=r['fix'],basis=b['common_basis'],status=q['status'],details=q))
            print(r['fix'],b['common_basis'],q['status'],flush=True)
            Path(a.out).write_text(json.dumps(out,indent=2))

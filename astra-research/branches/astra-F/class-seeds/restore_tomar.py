#!/usr/bin/env python3
"""Verify the exact Z scheme, then return to the exact paper anchor."""
import sys,json,gzip
from pathlib import Path
from hashlib import sha256
here=Path(__file__).resolve().parent
sys.path[:0]=[str(here.parent/'km47'),str(here.parent)]
from sparse_gauge import restore,lowwords
from verify_fmm_f01_completion import full_tensors
if __name__=='__main__':
    name=sys.argv[1];assert name in ('C3','C4','C5')
    base=here/name
    D=json.loads((base/'native_masks.json').read_text());seed=D['terms']
    key=here/(name+'-sparse')
    X=json.loads((key/'km50_integer_factors.json').read_text())['terms']
    ops0=json.loads((key/'outer_basis_ops.json').read_text())['ops']
    H=restore(X,ops0)
    A,B=full_tensors(H);assert A==B
    assert len(H)==50 and [[lowwords(f) for f in r] for r in H[:47]]==seed
    native=[{t[i] for t in seed} for i in range(3)]
    correction=[]
    for row in H[47:]:
        even=[i for i,f in enumerate(row) if not lowwords(f)];assert len(even)==1
        mask=[sum(((x//2 if i==even[0] else x)&1)<<j for j,x in enumerate(f)) for i,f in enumerate(row)]
        tag=[m.bit_count()<=2 or m in native[i] for i,m in enumerate(mask)]
        correction.append({'masks':mask,'tagged_directions':tag})
    out={'terms':H,'nonzero':sum(bool(v) for row in H for f in row for v in f),'coefficient_range':[min(v for row in H for f in row for v in f),max(v for row in H for f in row for v in f)],'anchored_seed':name,'verified_integer_equations':len(A),'extra_mod4':correction}
    lines=[]
    for row in H:
        vals=[1,1]
        for f in row:
            pairs=[(i,x) for i,x in enumerate(f) if x]
            vals += [len(pairs),*[v for pair in pairs for v in pair]]
        lines.append(' '.join(map(str,vals)))
    data=('FMMQ1 4 4 4 50\n'+'\n'.join(lines)+'\n').encode()
    out['fmmq_plain_sha256']=sha256(data).hexdigest()
    (base/'anchored_rank50_Z_FMMQ1.txt.gz').write_bytes(gzip.compress(data,mtime=0))
    (base/'anchored_rank50_Z_factors.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print({k:v for k,v in out.items() if k!='terms'},flush=True)

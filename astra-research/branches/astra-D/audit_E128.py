"""Recompute E's full rational tensor identities in independent A-first 128-bit slices."""
import json,sys,math,subprocess
from pathlib import Path
from verify_tensor import read,direct_cost
HERE=Path(__file__).resolve().parent
MASK=(1<<64)-1
def two(x):return [x&MASK,(x>>64)&MASK]
def go(f):
    dim,terms,ring,layout,sha=read(f)
    assert ring=='Q' and layout=='trace'
    D=math.lcm(*(w.denominator for w,*_ in terms))
    xx=[(int(w*D),*fs) for w,*fs in terms]
    bound=D+sum(abs(w)*math.prod(max((abs(c) for _,c in t),default=0) for t in s) for w,*s in xx)
    assert bound<1<<128
    spec=[' '.join(map(str,[*dim,len(xx),*two(D)]))]
    for w,*fs in xx:
        vals=two(w)
        for t in fs:
            vals.append(len(t))
            for i,c in t: vals.extend([i,*two(c)])
        spec.append(' '.join(map(str,vals)))
    chk=subprocess.run([str(HERE/'verify_u128.run')],input='\n'.join(spec)+'\n',text=True,capture_output=True,check=True)
    obj=dict(filename=f.name,shape=list(dim),sha256_uncompressed=sha,cleared_denominator=D,
        bound_on_abs_cleared_residual=bound,modulus='2^128',brent_equations=math.prod(dim)**2,
        violations=int(chk.stdout),**direct_cost(terms,dim))
    print(json.dumps(obj),flush=True)
    return obj
out=[go(Path(x)) for x in sys.argv[2:]]
Path(sys.argv[1]).write_text(json.dumps(out,indent=2)+'\n')
raise SystemExit(any(x['violations'] for x in out))

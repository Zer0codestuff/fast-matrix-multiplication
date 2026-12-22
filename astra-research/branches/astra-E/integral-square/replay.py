#!/usr/bin/env python3
"""Archive-only exact check, with an explicit same-evaluator addition count."""
from square import *

def lit_row(w):
    # Evaluate magnitudes with binary doubling/adds, then sum signed wires.
    # Start with a positive term if possible; otherwise explicitly negate
    # the first term using zero-minus-wire.
    if not w:return 0
    return (len(w)-1)+sum(abs(c).bit_length()+abs(c).bit_count()-2 for c in w)+(not any(c>0 for c in w))
def adds(Z,d):
    A,B,C=[[list(row)for row in x]for x in Z]
    out=[[]for _ in range(d*d)]
    for r in C:
        for i,k in r:out[i].append(k)
    vs=[sum(lit_row([c for _,c in row])for row in k)for k in (A,B)]+[sum(lit_row(row)for row in out)]
    return dict(binary_add_sub_by_leg=vs,binary_add_sub_total=sum(vs))
def main():
    out=[]
    X=[(12,1104,1068),(16,2352,2401),(20,4464,4551),(24,7344,7476)]
    for d,r,s in X:
      for p in (H/f'd1069-{d}-rank{r}.json.gz',H/f'control-{d}-rank{s}.json.gz'):
        x=json.loads(gzip.decompress(p.read_bytes()));F=x['factors']
        z=subprocess_check(F,d,x['products'])
        assert all(z[k]==x['check'][k] for k in z)
        z.update(artifact=p.name,sha256=sh(p),literal_addition_reference=adds(F,d),details=x['details'])
        out.append(z);print(p.name,z['coefficients'],z['mismatches'],z['literal_addition_reference'],flush=True)
    p=H/'independent-square-replay.json';p.write_text(json.dumps(out,indent=2)+'\n');print(p,sh(p))
if __name__=='__main__':main()

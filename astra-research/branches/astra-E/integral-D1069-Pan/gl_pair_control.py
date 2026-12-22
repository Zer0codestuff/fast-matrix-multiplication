#!/usr/bin/env python3
from chart import *
from adaptive import load_prices
from gauge_ragged import flag_options
import subprocess
from ragged_pan import match
def main():
    C,K=load_prices(48);P=' '.join(str(C[tuple(sorted(t))]) for t in itertools.product(range(1,49),repeat=3))
    F=[]
    for z in load():
        if z['rank']!=7 or z['format']!=[2]*3:continue
        try:T=parse(z)
        except (ValueError,AssertionError,IndexError):continue
        if T is not None:F.append((z['file'],T))
    @lru_cache(None)
    def opt(f,d,n):return flag_options(F[f][1],d,n)
    out=[]
    for x in json.loads((H/'fast-matched-pairs.json').read_text())['strict']:
        t=tuple(x['target']);profiles=[];desc=[]
        for tt in sorted(set(itertools.permutations(t))):
            for f,_ in enumerate(F):
                rows=[opt(f,a,n)for a,n in enumerate(tt)]
                profiles.append(rows);desc.append((tt,f))
        vals=[P,f"{len(desc)} {x['GL2_no_pair']}"]
        for A in profiles:
            for L in A:
                vals.append(str(len(L)))
                vals.extend(' '.join(map(str,d))for d,_ in L)
        q=subprocess.run([str(H/'gl_pair.run')],input='\n'.join(vals)+'\n',text=True,capture_output=True,check=True)
        r,h,i,j,k,n,m=map(int,q.stdout.split())
        choice=x['recipe']
        if h>=0:
            tt,f=desc[h]
            S,V=zip(*(data[id]for data,id in zip(profiles[h],(i,j,k),strict=True)))
            sh=tuple(zip(*S,strict=True))
            count,groups,separate=match(sh,C)
            assert count==r
            choice=dict(shape=tt,source=F[f][0],gauges=[a[1]for a in V],widths=[a[0]for a in V],
                        child_shapes=sh,pairs=groups,unpaired=separate)
        out.append(dict(shape=t,public_paired_GL2=r,proposal=x['candidate']['hybrid'],recipe=choice,profiles=n,pair_price_cache=m))
        print(out[-1],flush=True)
    (H/'gl-pair-complete.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()

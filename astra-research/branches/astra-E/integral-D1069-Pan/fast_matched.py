#!/usr/bin/env python3
"""Complete unmatched Strassen-type GL2 cutoff flags against the mixed-shape portfolio."""
from chart import *
from adaptive import load_prices
from gauge_ragged import flag_options
def main():
    C,K=load_prices(48);P=np.zeros((49,)*3,dtype=np.int32)
    for k in itertools.product(range(1,49),repeat=3):
        P[k]=C[tuple(sorted(k))]
    F=[]
    for z in load():
        if z['rank']!=7 or z['format']!=[2]*3:continue
        try:T=parse(z)
        except (ValueError,AssertionError,IndexError):continue
        if T is not None:F.append((z['file'],T))
    @lru_cache(None)
    def opt(f,a,n):
        Q=flag_options(F[f][1],a,n);return np.array([x[0]for x in Q],dtype=np.int16),[x[1]for x in Q]
    rows=[]
    hybrid='--hybrid' in sys.argv
    name='adaptive-48-2-1.json' if hybrid else 'adaptive-48-2-1-28.json'
    for Q in json.loads((H/name).read_text())['strict']:
        if hybrid and not Q['pair_count']:continue
        t=tuple(Q['shape']);m=C[t];u=None;n=0
        for tt in sorted(set(itertools.permutations(t))):
            for f,_ in enumerate(F):
                A,B,D=[opt(f,a,q)for a,q in enumerate(tt)]
                a,b,c=A[0],B[0],D[0]
                z=P[a[:,None,None,:],b[None,:,None,:],c[None,None,:,:]].sum(axis=-1)
                n+=z.size;w=int(z.min())
                if w>=m:continue
                k=np.unravel_index(z.argmin(),z.shape);m=w
                M=[x[1][x0]for x,x0 in zip((A,B,D),k,strict=True)]
                u=dict(shape=tt,source=F[f][0],widths=[x[0]for x in M],gauges=[x[1]for x in M],
                       child_shapes=list(zip(a[k[0]].tolist(),b[k[1]].tolist(),c[k[2]].tolist(),strict=True)))
        rows.append(dict(target=t,candidate=Q,GL2_no_pair=m,recipe=u,profiles=n))
    data=sorted(rows,key=lambda z:z['candidate']['hybrid']-z['GL2_no_pair'])
    for z in data[:40]:print(z['target'],z['candidate']['hybrid'],z['GL2_no_pair'],flush=True)
    s=[z for z in rows if z['candidate']['hybrid']<z['GL2_no_pair']]
    print('strict',len(s),'of',len(rows),flush=True)
    (H/('fast-matched-pairs.json' if hybrid else 'fast-matched.json')).write_text(json.dumps(dict(output=data,strict=s),separators=(',',':'))+'\n')
if __name__=='__main__':main()

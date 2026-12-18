"""Independent exact Brent verifier for FMMQ1, Paradigma JSON, our sparse JSON, and binary masks."""
from __future__ import annotations
import argparse, gzip, hashlib, json, math, subprocess
from collections import defaultdict
from fractions import Fraction as Q
from pathlib import Path

def read(path, shape=None, layout=None):
    raw=Path(path).read_bytes()
    if raw[:2]==b'\x1f\x8b':raw=gzip.decompress(raw)
    if raw.startswith(b'FMMQ1 '):
        lines=raw.decode('ascii').splitlines()
        head,*rows=lines
        _,m,n,p,r=head.split()
        dims=tuple(map(int,(m,n,p))); R=int(r)
        if len(rows)!=R:raise ValueError('inconsistent rank')
        terms=[]
        for row in rows:
            it=iter(map(int,row.split()));nu,de=next(it),next(it)
            if de<=0:raise ValueError('nonpositive denominator')
            a=[]
            for _ in range(3):
                d=next(it);v=[(next(it),next(it)) for _ in range(d)]
                if d<=0 or any(not c for i,c in v) or any(v[j-1][0]>=v[j][0] for j in range(1,len(v))):
                    raise ValueError('FMMQ1 requires nonempty sorted sparse vectors')
                a.append(v)
            if next(it,None) is not None:raise ValueError('extra row data')
            terms.append((Q(nu,de),a))
        original_ring='Q'; original_layout='trace'
    else:
        z=json.loads(raw,parse_float=str)
        if 'terms' in z and z.get('format')=='fmm-terms-v1':
            dims=tuple(z['shape'])
            terms=[(Q(t['weight']),t['vectors']) for t in z['terms']]
            original_ring=str(z.get('ring','Q'))
            original_layout=z.get('layout','trace')
            if len(terms)!=z.get('rank',len(terms)):raise ValueError('inconsistent rank')
        elif all(c in z for c in ('u','v','w')):
            dims=tuple(z['n'])
            a,b,c=z['u'],z['v'],z['w']
            if not len(a)==len(b)==len(c)==z['m']:raise ValueError('inconsistent factor counts')
            want=(dims[0]*dims[1],dims[1]*dims[2],dims[2]*dims[0])
            if any(len(row)!=want[j] for j,mat in enumerate((a,b,c)) for row in mat):raise ValueError('factor shape mismatch')
            terms=[(Q(1),[[(i,Q(x)) for i,x in enumerate(v) if Q(x)] for v in rows]) for rows in zip(a,b,c)]
            original_ring='2' if z.get('z2') is True else 'Q'
            original_layout='trace'
        elif all(c in z for c in ('U','V','W')) and shape is not None:
            dims=tuple(shape);original_ring='2';original_layout='trace'
            a,b,c=(z[k] for k in ('U','V','W'))
            if not len(a)==len(b)==len(c):raise ValueError('inconsistent factor counts')
            if any(type(x) is not int or x<0 for arr in (a,b,c) for x in arr):raise ValueError('bad bitmask')
            terms=[(Q(1),[[(i,1) for i in range(v.bit_length()) if v>>i&1] for v in rows]) for rows in zip(a,b,c)]
        else:raise ValueError('unknown scheme format')
    if len(dims)!=3 or any(type(d) is not int or not 1<=d for d in dims):raise ValueError('bad shape')
    if shape is not None and tuple(shape)!=dims:raise ValueError('different embedded shape')
    m,n,p=dims
    if layout is None:layout=original_layout
    if layout not in ('trace','product'):raise ValueError('bad layout')
    clean=[]
    for w,f in terms:
        if len(f)!=3:raise ValueError('three factors required')
        fs=[]
        for j,(v,N) in enumerate(zip(f,(m*n,n*p,p*m))):
            a={}
            for i,c in v:
                if type(i) is not int or not 0<=i<N or i in a:raise ValueError('bad, duplicate or out of range index')
                u=i if j!=2 or layout=='trace' else (i%p)*m+i//p
                a[i]=(u,Q(c))
            vs=sorted((u,c) for u,c in a.values() if c)
            d=math.lcm(*(c.denominator for _,c in vs))
            fs.append([(u,int(c*d)) for u,c in vs]);w/=d
        clean.append((w,*fs))
    return dims,clean,original_ring,layout,hashlib.sha256(raw).hexdigest()

def direct_cost(terms, dims):
    m,n,p=dims
    live=[(a,b,c) for w,a,b,c in terms if w and a and b and c]
    adds=[sum(len(x[j])-1 for x in live) for j in range(2)]
    support={j for _,_,c in live for j,_ in c}
    adds.append(sum(len(x[2]) for x in live)-len(support))
    return dict(literal_products=len(terms),active_products=len(live),naive_additions_by_input_input_output=adds,
        naive_additions_total=sum(adds),output_support=len(support),
        tensor_updates=sum(math.prod(map(len,x)) for x in live))

def check(dims,terms,ring='Q',fast=None):
    m,n,p=dims
    nz=lambda a: a and any(c for _,c in a)
    integral=ring in ('Z','ZT','Z[1/3]')
    localexact=ring=='Q' or integral
    if integral:
        primitive=[]
        for w,*fs in terms:
            gs=[math.gcd(*(a for _,a in f)) for f in fs]
            if not(w and all(gs)):primitive.append((Q(0),[],[],[]));continue
            u=w*math.prod(gs)
            F=[[(i,a//g) for i,a in f] for f,g in zip(fs,gs)]
            if ring=='Z[1/3]':
                q=u.denominator
                while q%3==0:q//=3
                if q!=1:raise ValueError('term cannot be gauged over Z[1/3]')
            elif ring=='Z':
                if u.denominator!=1:raise ValueError('term cannot be gauged over Z')
            elif abs(u)!=1 or any(abs(c)!=1 for f in F for _,c in f):
                raise ValueError('term cannot be gauged to ternary coefficients')
            primitive.append((u,*F))
        terms=primitive
    if localexact:
        D=math.lcm(*(w.denominator for w,*_ in terms))
        wts=[int(w*D) for w,*_ in terms]
        bound=D+sum(
              abs(z)*math.prod(max((abs(c) for _,c in s),default=0) for s in t[1:])
              for z,t in zip(wts,terms))
        M=1<<64 if fast is not None and bound<(1<<64) else 0
    else:
        M=int(ring)
        if M<2:raise ValueError('modulus must be ≥2')
        D=1;bound=None
        if any(math.gcd(w.denominator,M)>1 for w,*_ in terms):raise ValueError('denominator not a unit')
        wts=[w.numerator*pow(w.denominator,-1,M)%M for w,*_ in terms]
    if not localexact:
        cost_input=[(Q(z),*([(i,v%M) for i,v in f if v%M] for f in t[1:])) for z,t in zip(wts,terms)]
    else:cost_input=terms
    out=direct_cost(cost_input,dims)
    live=[(w,*t[1:]) for w,t in zip(wts,terms) if w and all(map(nz,t[1:]))]
    if fast is not None and M==1<<64 and localexact:
        # No overflow hazard: all operations are in unsigned Z/(2^64).
        lines=[f'{m} {n} {p} {len(live)} {D}']
        for w,*f in live:
            lines.append(' '.join(map(str,[w%M,*[v for s in f for v in [len(s),*[q for i,x in s for q in (i,x%M)]]]])))
        x=subprocess.run([str(Path(fast).resolve())],input='\n'.join(lines)+'\n',text=True,stdout=subprocess.PIPE,check=True)
        rejected=int(x.stdout)
        backend='uint64 + exact bound'
    else:
        U=defaultdict(list)
        for w,a,b,c in live:
            for z,c0 in c:U[z].append((w*c0,a,b))
        rejected=0
        for z in range(p*m):
            k,i=divmod(z,m)
            C={((i*n+j),(j*p+k)):-D for j in range(n)}
            for w,a,b in U[z]:
                for ai,av in a:
                    P=w*av
                    for bi,bv in b:
                        s=(ai,bi);C[s]=C.get(s,0)+P*bv
            rejected+=sum(bool(v if not M else v%M) for v in C.values())
        backend='arbitrary integer sparse slices'
    out.update(shape=dims,ring=ring if localexact else f'Z/{ring}Z',brent_equations=(m*n)*(n*p)*(p*m),
        violations=rejected,clearing_D=D,bound_on_abs_cleared_residual=bound,backend=backend)
    return out

def main():
    a=argparse.ArgumentParser(description=__doc__);a.add_argument('input',nargs='+')
    a.add_argument('--shape',nargs=3,type=int);a.add_argument('--layout',choices=('trace','product'))
    a.add_argument('--ring');a.add_argument('--fast');a.add_argument('--out')
    arg=a.parse_args();rows=[]
    for path in arg.input:
        dims,terms,ring,layout,h=read(path,arg.shape,arg.layout)
        obj=check(dims,terms,arg.ring or ring,arg.fast)
        obj.update(file=Path(path).name,source_layout=layout,sha256_uncompressed=h)
        rows.append(obj)
        print(json.dumps(obj),flush=True)
    if arg.out:
        with Path(arg.out).open('x') as q:json.dump(rows,q,indent=2);q.write('\n')
    return int(any(obj['violations'] for obj in rows))
if __name__=='__main__':raise SystemExit(main())

"""Direct exact sparse Kronecker composition of one E49 gauge certificate."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict, Counter
from itertools import permutations,product,accumulate
from time import perf_counter
from math import gcd,prod
import gzip,sys,json,hashlib,shutil,re
from sympy import Matrix
from merge_weighted_pairs_exact import load,read,norm
from compose_E20_exact_rectangular import pack,permute
from E48_outer_flag_gauges import read as outer_read
p=Path(__file__).resolve().parent
def run(cap,target):
 t0=perf_counter();data=json.load(open(p/f'E48-gauged-outer-expanded_astra-cap{cap}.json'))
 W=next(v for v in data['winners']if v['shape']==list(target));prior=W['prior'];count=W['gauged'];Q=W['outer_shape'];pi=W['permutation']
 files=json.load(open(p/'E48-exact-outer-rational-gauge-masks.json'));J=files[W['source_id']];m=J['source'];D=m['shape']
 db=json.load(open(p.parents[2]/'.local/ref/renew/solven.json'))['schemes']
 R=next(q for q in db if q.get('file')==m['file'])
 P=[tuple([w+1]*r+[w]*(n-r))for w,r,n in zip(W['small_widths'],W['large_counts'],Q)]
 rd=[None]*3;idx=[None]*3
 for j,i in enumerate(pi):rd[i]=W['large_counts'][j];idx[i]=W['flags'][j]
 G=[Matrix(J['flags'][i][rd[i]][idx[i]][1])if rd[i]else Matrix.eye(D[i])for i in range(3)]
 I=[q.inv()for q in G];T=outer_read(D,R);V=[];E=defaultdict(F)
 def sp(mats,d):
    return [{i*d[(k+1)%3]+j:F(str(v[i,j]))for i,j in product(range(v.rows),range(v.cols))if v[i,j]}for k,v in enumerate(mats)]
 def cert(T,d):
    E=defaultdict(F)
    for H in T:
        for (a0,u),(b0,v),(c0,w) in product(*(h.items()for h in H)):E[a0,b0,c0]+=u*v*w
    a,b,c=d;assert {k:v for k,v in E.items() if v}=={(i*b+j,j*c+k,k*a+i):1 for i,j,k in product(*map(range,d))}
 for Z in T:V.append(sp([I[j]*Z[j]*G[(j+1)%3]for j in range(3)],D))
 cert(V,D);D,O=permute(pack(D,[(F(1),H)for H in V]),pi);assert tuple(D)==tuple(Q)
 table=(p/f'E48-rank-table-expanded_astra-adaptive-cap{cap}.txt').read_text().split()
 A={K:int(r) for r,K in zip(table,((a,b,c)for a in range(1,cap+1)for b in range(a,cap+1)for c in range(b,cap+1)),strict=True)}
 inventory=defaultdict(list);catalog=defaultdict(list)
 for R in db:
    if R.get('commutative')or R.get('border')or not set(R.get('fields',[]))&{'Q','Z','ZT'}or not R.get('multiplications'):continue
    catalog[tuple(sorted(R['format'])),R['rank']].append(R)
 from verify_E33_rank48_seed_and_color_fusion import parse
 def import_catalog(R):
    ix=[tuple(map(int,x.split('=')[0].strip()[1:]))for x in R['elements']]
    a,c=map(max,zip(*ix));b=max(int(k[-1])for q in R['multiplications']for k in parse(q.split('=',1)[1].split(')*(')[0].strip()[1:],'a'))
    d=(a,b,c);assert tuple(sorted(d))==tuple(sorted(R['format']))
    T=[sp(V,d)for V in outer_read(d,R)];cert(T,d);d,T=pack(d,[(F(1),F0)for F0 in T]);return d,T

 for d in (p,*sorted(p.parent.glob('astra-*'))):
    for f in d.glob('*.txt.gz'):
        y=re.search(r'(\d+)x(\d+)x(\d+)_m(\d+)_Q_',f.name)
        if y:
            a,b,c,r=map(int,y.groups());inventory[(tuple(sorted((a,b,c))),r)].append(f)
 def leaf(K):
    h=tuple(sorted(K));r=A[h]
    if r==prod(K):
        return [(F(1),(((a*K[1]+b,1),),((b*K[2]+c,1),),((c*K[0]+a,1),)))for a,b,c in product(*map(range,K))],'classical'
    if catalog[h,r]:
        R=catalog[h,r][0];hh,U=import_catalog(R);n=len(U);origin=R['file']
    else:
        cand=inventory[h,r] or [f for (q,v),L in inventory.items()if v==r and all(a<=b for a,b in zip(h,q))for f in L];assert cand,(K,r)
        f=cand[0]
        with gzip.open(f,'rt')as s:hh,n=load(s);U=list(map(read,s))
        origin=str(f.relative_to(p.parent))
    assert n==r==len(U)
    pi=next(i for i in permutations(range(3)) if all(hh[i[j]]>=K[j]for j in range(3)))
    H,S=permute((hh,U),pi);V=[]
    for w,W in S:
        z=[]
        for j in range(3):
            off=(j+1)%3
            z.append(tuple(sorted((a*K[off]+b,c)for i,c in W[j]for a,b in [divmod(i,H[off])] if a<K[j]and b<K[off])))
        if all(z):V.append((w,z))
    return V,origin
 pref=[list(accumulate((0,*x))) for x in P];cache={};expected=0
 body=p/('E48-'+'x'.join(map(str,target))+'-temporary-body.gz');N=0;rows=[]
 with gzip.GzipFile(filename=str(body),mode='wb',mtime=0,compresslevel=3) as f:
    for s,(w,T) in enumerate(O):
       raw=[tuple((i//D[(k+1)%3],i%D[(k+1)%3],c)for i,c in t)for k,t in enumerate(T)]
       K=tuple(min(max(P[k][i] for i,j,c in raw[k]),max(P[k][j] for i,j,c in raw[(k+2)%3]))for k in range(3))
       if K not in cache:cache[K]=leaf(K)
       inner,source=cache[K];expected+=A[tuple(sorted(K))];maps=[]
       for k in range(3):
          h=(k+1)%3;maps.append([tuple(((pref[k][a]+i)*target[h]+pref[h][b]+j,c)for a,b,c in raw[k]if i<P[k][a]and j<P[h][b])for i,j in product(range(K[k]),range(K[h]))])
       before=N
       for z,H in inner:
          V=[];G=w*z
          for j,P0 in enumerate(H):
             F0=tuple(sorted((b,s*t)for i,s in P0 for b,t in maps[j][i]))
             if not F0:break
             if len(F0)>1:assert len(F0)==len({i for i,c in F0})
             F1,t=norm(F0);G*=t;V.append(F1)
          if len(V)!=3:continue
          B=[G.numerator,G.denominator]
          for F0 in V:B.extend([len(F0),*(x for e in F0 for x in e)])
          f.write((' '.join(map(str,B))+'\n').encode());N+=1
       rows.append(dict(term=s,effective_shape=K,leaf_rank=len(inner),active=N-before,source=source));print(rows[-1],perf_counter()-t0,flush=True)
 assert expected==count and N<=expected,(expected,count)
 name='x'.join(map(str,target))+f'_m{N}_Q_E48-gauged-outer.txt.gz';dest=p/name
 header=('FMMQ1 '+' '.join(map(str,(*target,N)))+'\n').encode()
 with open(dest,'wb')as f:
    with gzip.GzipFile(fileobj=f,mode='wb',mtime=0,compresslevel=3)as z:z.write(header)
    with open(body,'rb')as s:shutil.copyfileobj(s,f)
 h=hashlib.sha256(header)
 with gzip.open(body,'rb')as s:
    while (a:=s.read(1024*1024)):h.update(a)
 body.unlink()
 obj=dict(shape=target,rank=N,count_upper=expected,prior=prior,artifact=name,sha256_uncompressed=h.hexdigest(),outer=m,flags=W['flags'],permutation=pi,outer_Q_exact=prod(D),partitions=P,leaves=rows,elapsed=perf_counter()-t0)
 (p/(name.removesuffix('.txt.gz')+'-certificate.json')).write_text(json.dumps(obj,indent=2)+'\n');print(obj,flush=True)
if __name__=='__main__':run(int(sys.argv[1]),tuple(map(int,sys.argv[2].split(','))))

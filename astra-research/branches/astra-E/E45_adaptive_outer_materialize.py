"""Exact unequal-block Kronecker witness; each outer term uses its own rectangular inner scheme."""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
from itertools import permutations,product,accumulate
from time import perf_counter
from math import gcd
import gzip,sys,json,hashlib,shutil,tempfile
from merge_weighted_pairs_exact import load,read,norm
from compose_E20_exact_rectangular import pack,permute
from verify_E33_rank48_seed_and_color_fusion import parse
p=Path(__file__).resolve().parent
def run(cap,target,mode):
 t0=perf_counter();data=json.load(open(p/f'E45-adaptive-outer-cap{cap}.json'));W=next(q for q in data['all'] if q['shape']==list(target));m=W['outer'];D=W['ordered_outer'];P=W['partitions']
 R=next(q for q in json.load(open(p.parents[2]/'.local/ref/renew/solven.json'))['schemes'] if q.get('file')==m['file'])
 X=[]
 for rec in R['multiplications']:
    _,e=rec.split('=',1);aa,bb=e.split(')*(');X.append([parse(aa.strip()[1:],'a'),parse(bb.strip()[:-1],'b'),{}])
 for s in R['elements']:
    n,f=s.split('=',1);i,j=map(int,n.strip()[1:]);Z=parse(f,'m')
    for u,v in Z.items():X[int(u[1:])-1][2]['c'+str(j)+str(i)]=v
 Q=m['shape'];Y=[(F(1),tuple({(int(k[-2])-1)*Q[(j+1)%3]+int(k[-1])-1:v for k,v in W.items()} for j,W in enumerate(U))) for U in X]
 Q,O=permute(pack(Q,Y),W['outer_permutation']);assert tuple(Q)==tuple(D)
 pref=[list(accumulate((0,*x))) for x in P];cache={};wins=Counter();expected=0
 def leaf(K):
    sortedK=tuple(sorted(K));d0='x'.join(map(str,sortedK));r=next(q['rank'] for q in W['leaves'] if q['shape']==list(sortedK));cand=[]
    for q in permutations(K):
        cand.extend(f for f in p.glob('x'.join(map(str,q))+f'_m{r}_Q_odd_LITA*.txt.gz') if 'E43' not in f.name)
    cand=sorted(set(cand),key=lambda q:('successive_defect_fill' not in q.name and 'extension' not in q.name,q.name));assert cand,(K,r,d0)
    f=cand[0]
    with gzip.open(f,'rt') as s:h,n=load(s);Q=list(map(read,s))
    h=tuple(map(int,h));assert n==r and len(Q)==r
    H,T=permute((h,Q),next(i for i in permutations(range(3)) if tuple(h[j] for j in i)==K));assert H==K
    return T,f.name
 body=p/('E45-'+'x'.join(map(str,target))+'-temporary-body.gz');N=0;rows=[]
 with gzip.GzipFile(filename=str(body),mode='wb',mtime=0,compresslevel=3) as f:
    for s,(w,T) in enumerate(O):
       raw=[tuple((i//D[(k+1)%3],i%D[(k+1)%3],c) for i,c in t) for k,t in enumerate(T)]
       K=tuple(min(max(P[k][i] for i,j,c in raw[k]),max(P[k][j] for i,j,c in raw[(k+2)%3])) for k in range(3))
       if K not in cache:cache[K]=leaf(K)
       inner,source=cache[K];expected+=len(inner);maps=[]
       for k in range(3):
          h=(k+1)%3;maps.append([tuple(((pref[k][a]+i)*target[h]+pref[h][b]+j,c) for a,b,c in raw[k] if i<P[k][a] and j<P[h][b]) for i,j in product(range(K[k]),range(K[h]))])
       before=N
       for z,H in inner:
          V=[];G=w*z
          for j,P0 in enumerate(H):
             F0=tuple(sorted((b,s*t) for i,s in P0 for b,t in maps[j][i]))
             if not F0:break
             if len(F0)>1:assert len(F0)==len({i for i,c in F0})
             F1,t=norm(F0);G*=t;V.append(F1)
          if len(V)!=3:continue
          B=[G.numerator,G.denominator]
          for F0 in V:B.extend([len(F0),*(x for e in F0 for x in e)])
          f.write((' '.join(map(str,B))+'\n').encode());N+=1
       rows.append(dict(term=s,effective_shape=K,leaf_rank=len(inner),active=N-before,source=source));print(rows[-1],perf_counter()-t0,flush=True)
 assert expected==W['adaptive'] and N<=expected
 name='x'.join(map(str,target))+f'_m{N}_Q_E45-adaptive-outer.txt.gz';dest=p/name
 header=('FMMQ1 '+' '.join(map(str,(*target,N)))+'\n').encode()
 with open(dest,'wb') as f:
    with gzip.GzipFile(fileobj=f,mode='wb',mtime=0,compresslevel=3) as z:z.write(header)
    with open(body,'rb') as s:shutil.copyfileobj(s,f)
 h=hashlib.sha256(header)
 with gzip.open(body,'rb') as s:
    while (a:=s.read(1024*1024)):h.update(a)
 body.unlink()
 obj=dict(shape=target,rank=N,count_upper=expected,prior=W['prior'],artifact=name,sha256_uncompressed=h.hexdigest(),outer=m,partitions=P,leaves=rows,elapsed=perf_counter()-t0)
 (p/(name.removesuffix('.txt.gz')+'-certificate.json')).write_text(json.dumps(obj,indent=2)+'\n');print(obj,flush=True)
if __name__=='__main__':run(int(sys.argv[1]),tuple(map(int,sys.argv[2].split(','))),'single')

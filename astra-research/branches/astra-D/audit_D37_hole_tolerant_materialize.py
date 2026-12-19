"""Physical Q witness for the 3×70×88 masked assignment (four CC-BY leaves)."""
from pathlib import Path
from collections import defaultdict
from itertools import product,permutations
from fractions import Fraction as F
from math import gcd,lcm
from functools import lru_cache as memo
from hashlib import sha256
import gzip,json,sys,shutil,time
from audit_D37_orly_exact_sparse_leaf import leaf

E=Path('../astra-E');sys.path.insert(0,str(E))
from verify_E33_rank48_seed_and_color_fusion import parse

def phase_outer(file,shape):
 src=Path('../../../.local/ref/renew/solven.json');J=next(q for q in json.loads(src.read_text())['schemes']if q.get('file')==file);T=[]
 for rec in J['multiplications']:
    _,e=rec.split('=',1);aa,bb=e.split(')*(');T.append([parse(aa.strip()[1:],'a'),parse(bb.strip()[:-1],'b'),{}])
 for s in J['elements']:
    n,f=s.split('=',1);i,j=map(int,n.strip()[1:])
    for u,v in parse(f,'m').items():T[int(u[1:])-1][2]['c'+str(j)+str(i)]=v
 O=[[{(int(s[-2])-1,int(s[-1])-1):F(c)for s,c in v.items()if c}for v in t]for t in T]
 Z=defaultdict(F)
 for t in O:
    for x,y,z in product(*t):Z[x,y,z]+=t[0][x]*t[1][y]*t[2][z]
 assert {k:v for k,v in Z.items()if v}=={((i,j),(j,k),(k,i)):1 for i,j,k in product(*map(range,shape))}
 return O
def canonical(Q):
 d=lcm(*(q.denominator for i,q in Q));K=sorted((i,int(d*v))for i,v in Q if v);assert len(K)==len({i for i,v in K})
 if not K:return F(0),()
 g=gcd(*(a for i,a in K));g=g if K[0][1]>0 else -g
 return F(g,d),tuple((i,v//g)for i,v in K)
@memo(None)
def compiled(K):
 if 1 in K:
    T=[(F(1),(((a*K[1]+b,1),),((b*K[2]+c,1),),((c*K[0]+a,1),)))for a,b,c in product(*map(range,K))]
    return T,'naive one-dimensional',None
 D0=tuple(sorted(K));P=next(Path('D37-orly-public-leaves').glob('x'.join(map(str,D0))+'-r*.json'))
 d,T,sha=leaf(P);assert tuple(d)==D0
 pi=next(r for r in permutations(range(3))if tuple(D0[j]for j in r)==K)
 E=[]
 for V in zip(*T,strict=True):
    w=F(1);J=[]
    for h in range(3):
       a=pi[h];b=pi[(h+1)%3]
       R=V[a]if (a+1)%3==b else [((i%d[a])*d[b]+i//d[a],v)for i,v in V[b]]
       r,S=canonical([(i,F(v))for i,v in R]);assert r;w*=r;J.append(S)
    E.append((w,J))
 return E,str(P),sha

def run(target,out):
 J=json.loads(Path('audit_E46_hole_tolerant_ferrers_cap96_result.json').read_text());K=next(t for t in J['winners']if tuple(t['shape'])==target)
 Q=K['partitions'];p=[tuple(sum(U[:i])for i in range(len(U)))for U in Q]
 base=tuple(min(t)for t in Q)
 Outer=phase_outer(K['outer']['file'],K['outer']['shape'])
 pi=K['pi']
 O=[]
 for S in Outer:
    M=[]
    for h in range(3):
       i=pi[h];j=pi[(h+1)%3]
       M.append(S[i]if (i+1)%3==j else {(b,a):x for (a,b),x in S[j].items()})
    O.append(M)
 n=0;rows=[];body=out.with_suffix('.partial.gz');h0=sha256();start=time.perf_counter()
 with gzip.GzipFile(filename=str(body),mode='wb',mtime=0,compresslevel=5)as f:
   for j,(g,R) in enumerate(zip(O,K['rows'],strict=True)):
      G=[]
      for h in range(3):
         u=(h+1)%3;G.append({(x,y)for a,b in g[h]for x in range(1+Q[h][a]-base[h])for y in range(1+Q[u][b]-base[u])})
      mask=sum(1<<j0 for j0,(a,b,c) in enumerate(product((0,1),repeat=3))if (a,b)in G[0]and (b,c)in G[1]and (c,a)in G[2])
      assert mask==R['mask'];seen=0;subtotal=0
      for flags,M,U in R['hole_tolerant_cover']:
         assert U==M&mask and not (U&seen)
         seen|=U;V=[(tuple(range(base[h]))if v&1 else ())+((base[h],)if v&2 else ())for h,v in enumerate(flags)]
         dims=tuple(map(len,V));L,src,sha=compiled(dims);subtotal+=len(L)
         maps=[]
         for h in range(3):
            u=(h+1)%3;maps.append([tuple(((p[h][a]+i)*target[u]+p[u][b]+k,F(c))for (a,b),c in g[h].items()if i<Q[h][a]and k<Q[u][b])for i,k in product(V[h],V[u])])
         pre=n
         for z,J0 in L:
            U0=[];w=z
            for k,tape in enumerate(J0):
               P=sorted((s,v*c)for i,v in tape for s,c in maps[k][i])
               if not P:break
               # Product by the outer coefficient and primitive normalization.
               r,T=canonical(P);assert r;w*=r;U0.append(T)
            if len(U0)!=3:continue
            R0=[w.numerator,w.denominator]
            for t in U0:R0.extend([len(t),*(v for e in t for v in e)])
            row=(' '.join(map(str,R0))+'\n').encode();h0.update(row);f.write(row);n+=1
         rows.append(dict(outer_term=j,box_bits=flags,raw_box_mask=M,valid_support_mask=U,effective_dims=dims,upper_rank=len(L),active=n-pre,source=src,source_sha256=sha))
      assert seen==mask and subtotal==R['new'];print(j,'active',n,'sec',time.perf_counter()-start,flush=True)
 header=('FMMQ1 '+' '.join(map(str,(*target,n)))+'\n').encode()
 artifact=out.with_suffix('.txt.gz')
 with artifact.open('wb')as f:
   with gzip.GzipFile(fileobj=f,mode='wb',mtime=0)as z:z.write(header)
   with body.open('rb')as t:shutil.copyfileobj(t,f)
 check=sha256(header)
 with gzip.open(body,'rb')as t:
    while q:=t.read(1048576):check.update(q)
 body.unlink()
 M=dict(shape=target,rank=n,previous=K['prior'],recipe_upper=K['rank'],rows=rows,sha256_uncompressed=check.hexdigest(),artifact=artifact.name)
 out.write_text(json.dumps(M,indent=2)+'\n');print({k:v for k,v in M.items()if k!='rows'},flush=True)
if __name__=='__main__':run(tuple(map(int,sys.argv[1].split(','))),Path(sys.argv[2]))

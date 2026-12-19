"""Resumable per-outer-product materialization; never trust an incomplete gzip member as final."""
from pathlib import Path
from fractions import Fraction as F
import gzip,zlib,json,sys,hashlib,time,shutil,os
from math import prod
from audit_D43_materialize_dyadic_6d_witness import outer_mats,leaf,composed
from audit_D41_public_leaf_export import encode

def data(goal):
 p=Path('audit_D41_retarget_unbalanced_expanded_astra_d5_s12-14-19-20_result.json')
 R=next(q for q in json.loads(p.read_text())['winners']if q['shape']==list(goal))
 C=json.loads(Path('../astra-E/E48-exact-outer-rational-gauge-masks.json').read_text())[R['source_id']]['source']
 pi=tuple(R['permutation']);G=R['axis_gauges'];P=R['partitions']
 assert tuple(map(sum,P))==goal
 Q,T=outer_mats(C['file'],pi,G)
 widths=[];count=[]
 for w,U in T:
    V=[tuple((i//Q[(j+1)%3],i%Q[(j+1)%3],c)for i,c in S)for j,S in enumerate(U)]
    K=tuple(min(max(P[j][a]for a,b,c in V[j]),max(P[j][b]for a,b,c in V[(j-1)%3]))for j in range(3))
    widths.append(K);count.append(len(leaf(K)[1]))
 return R,C,Q,T,widths,count

def path(dir,i):return dir/f'{i:02d}.raw.gz'
def save(dir,i,rows,r):
 p=path(dir,i);t=dir/f'{i:02d}.tmp-{os.getpid()}.gz';h=hashlib.sha256();n=0
 with gzip.GzipFile(filename=str(t),mode='wb',mtime=0,compresslevel=1)as f:
   for row in rows:
      h.update(row);f.write(row);n+=1
 if n!=r:
    t.unlink();return False
 t.replace(p)
 m=dir/f'{i:02d}.json'
 m.write_text(json.dumps(dict(term=i,active=n,sha256_uncompressed=h.hexdigest()))+'\n')
 print('sealed',i,n,h.hexdigest(),flush=True)
 return True
def recover(dir,partial,count):
 Z=zlib.decompressobj(wbits=31);E0=b'';i=0;group=[]
 with partial.open('rb')as f:
    while (c:=f.read(262144)) and i<len(count):
       try:D=Z.decompress(c)
       except zlib.error as x:
          print('deflate stopped cleanly at last complete logical group',i,type(x).__name__,flush=True);break
       V=(E0+D).split(b'\n');E0=V.pop()
       for w in V:
         group.append(w+b'\n')
         if len(group)==count[i]:
            if not (dir/f'{i:02d}.json').exists():assert save(dir,i,group,count[i])
            i+=1;group=[]
            if i>=len(count):break
 print('recovered complete groups',i,'ignored partial rows',len(group),flush=True)
def join(goal,dir,R,C,Q,widths,count,base):
 p=Path(base+'.txt.gz');t=Path(base+'.tmp.gz');h0=f'FMMQ1 {goal[0]} {goal[1]} {goal[2]} {sum(count)}\n'.encode();h=hashlib.sha256(h0)
 with t.open('wb')as f:
    with gzip.GzipFile(fileobj=f,mode='wb',mtime=0,compresslevel=1)as g:g.write(h0)
    for i,r in enumerate(count):
       p0=path(dir,i);m=json.loads((dir/f'{i:02d}.json').read_text());q=hashlib.sha256();n=0
       with gzip.open(p0,'rb')as v:
          for l in v:h.update(l);q.update(l);n+=1
       assert n==r==m['active'] and q.hexdigest()==m['sha256_uncompressed']
       with p0.open('rb')as v:shutil.copyfileobj(v,f)
 t.replace(p)
 inv=[]
 for K,v,r in R['leaf_histogram']:
    q=tuple(K);n=len(leaf(q)[1]);f=Path('D43-public-leaf-cache')/('x'.join(map(str,q))+f'_m{n}_Q_D43-leaf.txt.gz')
    assert f.exists()
    c0=hashlib.sha256()
    with gzip.open(f,'rb')as g:
       for l in g:c0.update(l)
    inv.append(dict(shape=q,estimated=r,exact_material_leaf_rank=n,leaf_count=v,file=f.name,sha256_uncompressed=c0.hexdigest()))
 V=dict(shape=goal,rank=sum(count),old=R['old'],artifact=p.name,sha256_uncompressed=h.hexdigest(),outer_rows=prod(Q)**2,outer=C,outer_permutation=R['permutation'],partitions=R['partitions'],gauges=R['axis_gauges'],leaf_inventory=inv,term_counts={i:r for i,r in enumerate(count)})
 Path(base+'-certificate.json').write_text(json.dumps(V,indent=2)+'\n');print({k:v for k,v in V.items()if k not in ('term_counts','leaf_inventory')},flush=True)
def run(goal,mode,arg):
 R,C,Q,T,widths,count=data(goal);d=Path('D50-chunks-'+'x'.join(map(str,goal)));d.mkdir(exist_ok=True)
 base='x'.join(map(str,goal))+f'_m{sum(count)}_Q_D43-multilevel-dyadic-gauge'
 if mode=='recover':recover(d,Path(arg[0]),count)
 elif mode=='make':
   a,b=map(int,arg[:2]);P=R['partitions']
   for i in range(a,b):
      if (d/f'{i:02d}.json').exists():continue
      print('computing',i,widths[i],count[i],flush=True)
      assert save(d,i,(encode(w,V)for s,k,r,w,V in composed(Q,[T[i]],P,leaf)),count[i])
 elif mode=='join':join(goal,d,R,C,Q,widths,count,base)
if __name__=='__main__':run(tuple(map(int,sys.argv[1].split(','))),sys.argv[2],sys.argv[3:])

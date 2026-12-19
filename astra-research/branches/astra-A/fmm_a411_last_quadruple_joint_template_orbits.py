"""Three shared-coefficient directional pairs for the final four-helper packet."""
from pathlib import Path
from itertools import product,combinations
from collections import Counter,defaultdict
import argparse,json,subprocess,time
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos,add
from fmm_a308_packet19_quotient_rankone_dictionary import basis,red

def xor(xs):
 a=0
 for x in xs:a^=x
 return a

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('known',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=76);a=p.parse_args();start=time.monotonic();Z=json.loads(a.source.read_bytes());T=next(iter(read(Path(Z['source']))));S=[int(w,16)for w in Z['image_rows']];assert len(S)==14;K=Z['raw_pivots'];O=json.loads(a.known.read_bytes());assert len(O['treated'])==140 and O['final_triple_locally_ruled_out']
 cases={};kernels=[];meta=[];old=[json.load(open(f'FMM-A356-packet19-last-triple-two-shift-profile-{q}.json'))for q in (297,302)];old_records=[{t['u']*128+t['v']:t for t in s['classes']}for s in old]
 for J in old:kernels.append([int(x,16)for x in J['shared_kernel_image']]);
 for W in O['treated']:
  a0,b0=W['rep'];q=old_records[a0][b0];cases[a0,b0]=([int(x,16)for x in q['image_rows']],tuple(map(lambda s:int(s,16),q['centres'])));assert len(cases[a0,b0][1])==4
 def compress(x,i):return sum(((x>>j)&1)<<k for k,j in enumerate(K[i]))
 def flat(x,y):return sum(y<<(8*i) for i in pos(x))
 A=[((302,0x20),(300,0x1000)),((297,0x20),(300,0x1020)),((297,0x1000),(302,0x1020))]
 for ax,P in enumerate(A,2):
  b=[compress(T[j][1],1) for j,d in P];c=[compress(d,2)for j,d in P];assert all(b) and all(c) and b[0]!=b[1]
  t=[((b[0]>>j)&1)|(((b[1]>>j)&1)<<1)for j in range(len(S))];i,j=next((x,y)for x,y in combinations(range(len(t)),2)if t[x] and t[y]and t[x]!=t[y]);M={0:0,t[i]:S[i],t[j]:S[j],t[i]^t[j]:S[i]^S[j]};R=[s^M[q]for k,(s,q)in enumerate(zip(S,t))if k not in (i,j)];B=basis(R);assert len(B)==12;kernels.append(R)
  C=[[red(B,M[1<<g]^flat(k,c[g]))for k in range(1,128)]for g in range(2)];rankbelow=0
  for x,y in product(range(1,128),repeat=2):
   z,w=C[0][x-1],C[1][y-1];Q=tuple(sorted({0,z,w,z^w}));
   if len(Q)!=4:rankbelow+=1;continue
   cases[ax,x*128+y]=([q^(flat(x,c[0])if t[i]&1 else 0)^(flat(y,c[1])if t[i]&2 else 0)for i,q in enumerate(S)],Q)
  meta.append(dict(axis=ax,template=P,b=b,c=c,image_rank_below14=rankbelow))
 f=a.out.with_suffix('.txt');
 with f.open('x')as fp:
  print(len(cases),len(kernels),file=fp)
  for K0 in kernels:print(*K0,file=fp)
  for (i,j),(S0,C0)in cases.items():print(i,j,*S0,*C0,file=fp)
 with f.open()as fp:r=subprocess.run(['tmp/fmm_a411_multi_kernel_shift_orbits',str(a.seconds),'92'],stdin=fp,capture_output=True,text=True,timeout=a.seconds+9,check=True)
 L=r.stdout.splitlines();a.out.with_suffix('.log').open('x').write(r.stdout+r.stderr);logs=[];R={k:k for k in cases};H={};V={}
 def root(z):
  while R[z]!=z:R[z]=R[R[z]];z=R[z]
  return z
 for line in L:
  w=line.split();
  if w[0]!='iso':continue
  q0,q1,p0,p1,ww,*U=map(int,w[1:]);s=(q0,q1);t=(p0,p1);W=[ww>>(8*i)&255 for i in range(8)];
  if t not in H:H[t]=basis(cases[t][0]);assert len(H[t])==14
  key=tuple(U),ww
  if key not in V:
   assert len(basis(U))==7 and len(basis(W))==8;V[key]=[flat(u,v)for u in U for v in W]
  D=V[key];assert all(red(H[t],xor(D[j]for j in pos(v)))==0 for v in cases[s][0]);R[root(s)]=root(t);logs.append([*s,*t,ww,*U])
 G=defaultdict(list)
 for k in cases:G[root(k)].append(k)
 blocked=[set()for _ in range(3)];closed=0;remain=[];known=set((r['rep'][0],r['rep'][1])for r in O['treated']);
 for z,v in G.items():
  if any(k in known for k in v):
   for i,j in v:
    if i>=2:blocked[i-2].add(j)
   closed+=sum(i>=2 for i,j in v)
  else:remain.append(dict(rep=z,orbit=v,rows=list(map(hex,cases[z][0]))))
 A0={i:{j for j in range(1,128)if i*128+j not in blocked[0]}for i in range(1,128)};B0={i:{j for j in range(1,128)if i*128+j not in blocked[1]}for i in range(1,128)};valid=[(u,v,len(B0[u]&A0[v]))for u,v in product(range(1,128),repeat=2)if u*128+v not in blocked[2]and B0[u]&A0[v]]
 with a.out.open('x')as q:json.dump(dict(source=str(a.source),known=str(a.known),templates=meta,spanned_classes=len(cases),known_representatives=len(known),verified_isomorphisms=len(logs),blocked_by_family=list(map(len,blocked)),closed=closed,unclosed_representatives=remain,admissible_joint_pairs=valid,admissible_triples=sum(n for x,y,n in valid),log_summary=L[-2:],elapsed=time.monotonic()-start,scope='For the last quadruple, five W projections give three distinct double-shift templates; all individual single shifts are already ruled out by A352. Isomorphism transport must match all 14 slice rows under explicit binary modal maps. A potential short decomposition needs an unblocked triangle across these three same-U coefficient templates. Unprocessed and lowered-image classes are never silently excluded.'),q,separators=(',',':'));q.write('\n')
 print(dict(cases=len(cases),blocked=list(map(len,blocked)),open_orbits=len(remain),surviving_triangles=sum(n for x,y,n in valid),elapsed=time.monotonic()-start),flush=True)
if __name__=='__main__':main()

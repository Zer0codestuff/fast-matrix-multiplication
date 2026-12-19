"""Exact rank-one closure after enlarging each seam packet by many verified crossed-313 variants."""
from pathlib import Path
from itertools import product
import argparse,json,subprocess,collections,random
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos,add
from fmm_a498_exact_offdiagonal_grade_lifts import word
from fmm_a524_full_seam_packet_saturated_cover import compress,cv,xor,solve
from fmm_a526_packet_component_cover_budget import matroid
from fmm_a492_verified_mixed_bridge_seed_generator import coeff
from fmm_a495_native_escape_depth_two_three_independent import eliminate,normal

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('base',type=Path);p.add_argument('variants',type=Path);p.add_argument('core',type=Path);p.add_argument('out',type=Path);p.add_argument('--sizes',default='35,36,37');p.add_argument('--seconds',type=int,default=10);a=p.parse_args();O0=list(next(iter(read(a.base))));O=set(O0);S=set(next(iter(read(a.source))));A=json.loads(a.variants.read_bytes());V=[set(map(tuple,z['terms']))for z in A['states']if 313<=z['rank']<=317];C0=json.loads(a.core.read_bytes());cs=[set(x['slots'])for x in C0['cores']];H=O&S;assert len(H)==278;P=collections.defaultdict(list);R=[];
 for i,v in enumerate(V):P[frozenset(H-v)].append(i)
 def opt(M):
  I={i for m,J in P.items()if m<=M for i in J};s=H-M;Q=(O|S|set.union(*(V[i]for i in I)))-s;
  scores=[len(eliminate([word(z[k],z[j],[49,63,63][k])for z in Q]))for k,j in [(2,0),(0,1),(1,2)]];
  return (sum(scores),len(Q),tuple(scores),len(I)),I,s,Q
 for size in map(int,a.sizes.split(',')):
  W=[M for M,J in P.items()if 35+len(M)==size];
  if not W:continue
  sc,ids,H0,T0=max((opt(M)for M in W),key=lambda q:q[0]);Q=sorted(T0);O1=sorted(O-H0);S1=sorted(S-H0);assert len(O1)==len(S1)==size;X=coeff(O1,49,63,63);assert X==coeff(S1,49,63,63)
  for i0 in ids:assert coeff(V[i0]-H0,49,63,63)==X
  Z=[compress([z[i]for z in Q])for i in range(3)];d=[len(D)for D,G in Z];print('packet',size,'variants',len(ids),'dims',d,'score',sc,flush=True)
  for name in ['wu','uv','vw']:
   i,j=map('uvw'.index,name);k=3-i-j
   if d[i]>d[j]:i,j=j,i
   D0=sorted({(cv(z[i],Z[i][1]),cv(z[j],Z[j][1]))for z in Q});A0=[(cv(z[i],Z[i][1]),cv(z[k],Z[k][1]),cv(z[j],Z[j][1]))for z in O1];
   H1=eliminate([word(u,w,d[i])for u,w in D0]);f=a.out.with_name(a.out.stem+f'-{size}-{name}.txt');
   with f.open('x')as fp:
    print(d[i],d[j],len(D0),file=fp)
    for p,q in product(range(d[i]),range(d[j])):
     x=normal(1<<(q*d[i]+p),H1);print(*((x>>(64*k))&((1<<64)-1)for k in range(8)),file=fp)
   with f.open()as fp:r=subprocess.run(['tmp/fmm_a524_small_packet_rankone_complete'],stdin=fp,capture_output=True,text=True,timeout=45,check=True);
   L=r.stdout.splitlines();assert L[-1].startswith('DONE ');D=[tuple(map(int,z.split()))for z in L[:-1]];assert len(D)==len(set(D))and set(D0)<=set(D);assert all(not normal(word(u,w,d[i]),H1)for u,w in D)
   W=[word(u,w,d[i])for u,w in D];K=matroid(W);Rs=[];F=None
   for kk,J in sorted(K.items(),key=lambda z:len(z[1])):
    P1={D[h]for h in J};B=[t for t in A0 if (t[0],t[2])in P1];I0={s for s,z in enumerate(O0)if z in O1 and (cv(z[i],Z[i][1]),cv(z[j],Z[j][1]))in P1};t=len(B);old=[m for m,C in enumerate(cs)if C<=I0];Y=[xor(word(u,w,d[i])for u,v,w in B if v>>p&1)for p in range(d[k])];r0=len(eliminate(Y));
    p0=dict(size=len(J),pair_dim=len(eliminate([W[h]for h in J])),original=t,target_dim=r0,whole_cores=old,original_slots=sorted(I0));
    if t==r0:p0['status']='flat-exact'
    elif t==15 and old:p0['status']='core-rank15'
    elif t>0:
     q0=a.out.with_name(a.out.stem+f'-{size}-{name}-comp{kk}.json');ans=solve(sorted(P1),B,[d[i],d[j],d[k]],q0,a.seconds,t-1);p0.update(status=ans['status'],cap=t-1)
     if ans['scheme']:
      Dnew=[(u,v,w)for u,v,w in A0 if (u,w)not in P1]+ans['scheme'];assert coeff(Dnew,d[i],d[k],d[j])==coeff(A0,d[i],d[k],d[j]);Q0=[];
      for q in Dnew:
       z=[0,0,0]
       for u0,b in zip(q,(i,k,j)):z[b]=xor(Z[b][0][p]for p in ix(u0))
       Q0.append(tuple(z))
      assert coeff(Q0,49,63,63)==X;Y0=sorted(H0)+Q0;F=a.out.with_name(a.out.stem+f'-{size}-{name}-RANK{len(Y0)}-BINARY.json');
      with F.open('x')as fp:json.dump(dict(n=[7,7,9],m=len(Y0),**{c:[[zz[r]>>p&1 for p in range([49,63,63][r])]for zz in Y0]for r,c in enumerate('uvw')}),fp,separators=(',',':'));fp.write('\n');
    else:p0['status']='zero-target'
    Rs.append(p0)
    if F:break
   z=dict(size=size,pair=name,dims=d,variant_indices=sorted(ids),generator_size=len(D0),pair_span_rank=len(H1),saturated=len(D),components=Rs,verified_witness=str(F)if F else None);R.append(z);print(name,len(D0),len(D),[(q['size'],q['original'],q['whole_cores'],q['status'])for q in Rs],flush=True)
   if F:break
  if F:break
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),base=str(a.base),variants=str(a.variants),results=R,scope='For each packet size, choose the strongest exact family with common literal anchors by total pair-span rank. Complete rank-one closure and exact matroid direct sums; recognizes whole actual local cores; tests small/merged components separately. Incomplete SAT explicitly not a bound beyond cited components.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()

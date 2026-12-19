"""Inject real cross-component grades into the seam-35 pair space and census their complete rank-one cells."""
from pathlib import Path
from itertools import product,combinations
import argparse,json,collections,subprocess,random
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos,add
from fmm_a498_exact_offdiagonal_grade_lifts import word,ix
from fmm_a524_full_seam_packet_saturated_cover import compress,cv,xor,solve
from fmm_a526_packet_component_cover_budget import matroid
from fmm_a495_native_escape_depth_two_three_independent import eliminate,normal
from fmm_a492_verified_mixed_bridge_seed_generator import coeff

def mmatch(L):
 J=collections.defaultdict(list);D={}
 for u,w in L:J[u].append(w)
 def aug(u,C):
  for v in J[u]:
   if v in C:continue
   C.add(v)
   if v not in D or aug(D[v],C):D[v]=u;return True
  return False
 return sum(aug(u,set())for u in J)

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('base',type=Path);p.add_argument('inpacket',type=Path);p.add_argument('out',type=Path);p.add_argument('--maxgrades',type=int,default=80);p.add_argument('--maxsat',type=int,default=8);p.add_argument('--seconds',type=int,default=12);p.add_argument('--pair',default='wu');a=p.parse_args();Y=list(next(iter(read(a.source))));O=list(next(iter(read(a.base))));P=set(O)&set(Y);S=sorted(set(Y)-P);T=sorted(set(O)-P);Z=[compress([z[k]for z in S+T])for k in range(3)];d=[len(D)for D,G in Z];i,j=map('uvw'.index,a.pair);k=3-i-j;
 if d[i]>d[j]:i,j=j,i
 A=[tuple(cv(z[r],Z[r][1])for r in (i,k,j))for z in S];B=[tuple(cv(z[r],Z[r][1])for r in (i,k,j))for z in T];X=coeff(A,d[i],d[k],d[j]);assert X==coeff(B,d[i],d[k],d[j]);f=a.inpacket.with_name(a.inpacket.stem+f'-{a.pair}.txt');
 with f.open()as fp:r=subprocess.run(['tmp/fmm_a524_small_packet_rankone_complete'],stdin=fp,capture_output=True,text=True,timeout=45,check=True);
 L=r.stdout.splitlines();assert L[-1].startswith('DONE ');D=[tuple(map(int,z.split()))for z in L[:-1]];D0=set(D);W=[word(u,w,d[i])for u,w in D];K=matroid(W);C=[D[u]for I in K.values()for u in I];H=eliminate(W);U0=collections.defaultdict(list);V0=collections.defaultdict(list);DB={};P60={j for j in range(len(D))};Q=[];
 for h,I in K.items():
  J=[D[x]for x in I];U0[h]=sorted({u for u,w in J});V0[h]=sorted({w for u,w in J});Q.append(h)
  for x in I:DB[x]=h
 U=[];mat={};G=collections.defaultdict(list);Kraw={};qbase={};
 for l,r in product(Q,repeat=2):
  if l==r:continue
  for u,w in product(U0[l],V0[r]):
   y=word(u,w,d[i]);q=normal(y,H)
   if q:G[q].append((l,r,u,w));
 target=sorted(G,key=lambda z:(-len({(i,j)for i,j,u,w in G[z]}),-len(G[z]),z));
 # Cover representatives of every ordered component pair before picking denser cosets.
 select=[]
 for l,r in product(Q,repeat=2):
  if l==r:continue
  L0=[q for q in target if any(i==l and j==r for i,j,u,w in G[q])];
  for q in L0[:min(7,a.maxgrades//len(Q))]:
   if q not in select:select.append(q)
 for q in target:
  if len(select)>=a.maxgrades:break
  if q not in select:select.append(q)
 f=a.out.with_suffix('.txt');
 with f.open('x')as fp:
  print(d[i],d[j],len(D),file=fp)
  for s,t in product(range(d[i]),range(d[j])):
   q=normal(1<<(t*d[i]+s),H);print(*((q>>(64*k))&((1<<64)-1)for k in range(8)),file=fp)
  print(len(select),file=fp)
  for q in select:print(*((q>>(64*k))&((1<<64)-1)for k in range(8)),file=fp)
 with f.open()as fp:r=subprocess.run(['tmp/fmm_a533_rankone_affine_grade_cells'],stdin=fp,capture_output=True,text=True,timeout=105,check=True)
 L=r.stdout.splitlines();assert L[-1].startswith('DONE ');C2=collections.defaultdict(list)
 for l in L[:-1]:
  x,u,w=map(int,l.split());assert normal(word(u,w,d[i]),H)==select[x];C2[x].append((u,w));
 R=[];tests=[];good=None
 for i0,q in enumerate(select):
  B0=C2[i0];assert set((u,w)for _,_,u,w in G[q])<=set(B0) and len(set(B0))==len(B0);m=mmatch(B0);bad=0;nd=0;
  # For a two-atom q excursion, identical output coefficients are mandatory. Replace by original dictionary pair when possible.
  if m<=2:
   for (u,w),(s,t)in combinations(B0,2):
    if u==s or w==t:continue
    d1=word(u,w,d[i])^word(s,t,d[i]);assert not normal(d1,H);nd+=1
    if not any((d1^z) in W for z in W):bad+=1
  h=dict(cell=i0,grade=q,atoms=len(B0),matching=m,two_atom_pairs=nd,unreplaceable_pairs=bad,status='excluded-by-replacement'if m<=2 and not bad else 'open');R.append(h)
  if h['status']=='open':tests.append((m,bad,len(B0),i0))
 print('grades total',len(G),'tested',len(R),'cells',collections.Counter((x['matching'],x['status'])for x in R),flush=True);
 for m,bad,n,i0 in sorted(tests,reverse=True)[:a.maxsat]:
  D1=D+sorted(C2[i0]);ans=solve(D1,A,[d[i],d[j],d[k]],a.out.with_name(a.out.stem+f'-cell{i0}.json'),a.seconds,len(A)-1);R[i0]['exact_cover']=ans;print(i0,m,n,ans['status'],flush=True)
  if ans['status']=='sat':
   Q0=[]
   for z in ans['scheme']:
    t=[0,0,0]
    for y,p in zip(z,(i,k,j)):t[p]=xor(Z[p][0][b]for b in ix(y));
    Q0.append(tuple(t))
   assert coeff(Q0,49,63,63)==coeff(S,49,63,63);Y0=sorted(P)+Q0;good=a.out.with_name(a.out.stem+f'-BINARY-RANK{len(Y0)}.json');
   with good.open('x')as fp:json.dump(dict(n=[7,7,9],m=len(Y0),**{c:[[zz[r]>>p&1 for p in range([49,63,63][r])]for zz in Y0]for r,c in enumerate('uvw')}),fp,separators=(',',':'));fp.write('\n');
   break
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),base=str(a.base),pair=a.pair,packet=len(A),native_atoms=len(D),all_cross_literal_grades=len(G),studied=len(R),grades=R,verified_witness=str(good)if good else None,scope='Cross-component dyads generate literal single grades; selected exact complete affine rank-one coset censuses over the entire compact factor rectangle. Minimal improving cover uses a matching among exterior atoms (merge same-axis two terms into a pure dyad). With at most two exterior atoms, they are tied to the same third factor and can be replaced by two old atoms when their exact sum has such a cover. Remaining selected cases tested by target-bearing SAT; not exhaustive over all grades.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()

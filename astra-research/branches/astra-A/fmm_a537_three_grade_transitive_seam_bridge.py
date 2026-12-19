"""Generate truly three-component dyad bridges and solve local joint target covers at rank34."""
from pathlib import Path
from itertools import product,combinations,permutations
import argparse,json,collections,subprocess,random
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos,add
from fmm_a498_exact_offdiagonal_grade_lifts import word,ix
from fmm_a524_full_seam_packet_saturated_cover import compress,cv,xor,solve
from fmm_a526_packet_component_cover_budget import matroid
from fmm_a495_native_escape_depth_two_three_independent import eliminate,normal,span
from fmm_a492_verified_mixed_bridge_seed_generator import coeff
from fmm_a533_one_grade_bridge_helper_core_census import mmatch

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('base',type=Path);p.add_argument('inpacket',type=Path);p.add_argument('out',type=Path);p.add_argument('--planes',type=int,default=128);p.add_argument('--maxsat',type=int,default=14);p.add_argument('--seconds',type=int,default=12);p.add_argument('--pair',default='wu');a=p.parse_args();Y=list(next(iter(read(a.source))));O=list(next(iter(read(a.base))));P=set(O)&set(Y);S=sorted(set(Y)-P);T=sorted(set(O)-P);Z=[compress([z[k]for z in S+T])for k in range(3)];d=[len(D)for D,G in Z];i,j=map('uvw'.index,a.pair);k=3-i-j;
 if d[i]>d[j]:i,j=j,i
 A=[tuple(cv(z[r],Z[r][1])for r in (i,k,j))for z in S];B=[tuple(cv(z[r],Z[r][1])for r in (i,k,j))for z in T];X=coeff(A,d[i],d[k],d[j]);assert X==coeff(B,d[i],d[k],d[j]);f=a.inpacket.with_name(a.inpacket.stem+f'-{a.pair}.txt');
 with f.open()as fp:r=subprocess.run(['tmp/fmm_a524_small_packet_rankone_complete'],stdin=fp,capture_output=True,text=True,timeout=45,check=True);
 L=r.stdout.splitlines();assert L[-1].startswith('DONE ');D=[tuple(map(int,z.split()))for z in L[:-1]];W=[word(u,w,d[i])for u,w in D];K=matroid(W);H=eliminate(W);U0=collections.defaultdict(list);DB={};groups={};
 for h,I in K.items():
  groups[h]=len(I)
  for z in I:DB[D[z]]=h
 plans=collections.defaultdict(list);J0=sorted(set((u,w)for u,v,w in A+B));
 for u,w in J0:U0[DB[u,w]].append((u,w));
 assert len(U0)==3;H0=sorted(U0);
 for I in permutations(H0):
  for (u,w),(v,z),(s,t)in product(*(U0[l]for l in I)):
   # t_ij cross the three distinct components. Rank-one lift of the 3-grade sum has the repeated middle diagonal added.
   Q=[normal(word(a,b,d[i]),H)for a,b in [(u,z),(v,t),(u,t)]];K0=span(Q);
   if len(K0)!=8:continue
   M=tuple(sorted(K0-{0}));assert normal(word(u^v,z^t,d[i]),H)==xor(Q);
   plans[M].append((I,u,w,v,z,s,t));
 print('transitive literal grade 3-spaces',len(plans),flush=True);
 rr=random.Random(537);P0=list(plans);rr.shuffle(P0);P0.sort(key=lambda t:-len(plans[t]));P0=P0[:a.planes];G0=sorted({x for p in P0 for x in p});Sg={x:i for i,x in enumerate(G0)};
 f=a.out.with_suffix('.txt');
 with f.open('x')as fp:
  print(d[i],d[j],len(D),file=fp)
  for s,t in product(range(d[i]),range(d[j])):
   q=normal(1<<(t*d[i]+s),H);print(*((q>>(64*k))&((1<<64)-1)for k in range(8)),file=fp)
  print(len(G0),file=fp)
  for q in G0:print(*((q>>(64*k))&((1<<64)-1)for k in range(8)),file=fp)
 with f.open()as fp:r=subprocess.run(['tmp/fmm_a533_rankone_affine_grade_cells'],stdin=fp,capture_output=True,text=True,timeout=105,check=True)
 L=r.stdout.splitlines();assert L[-1].startswith('DONE ');C2=collections.defaultdict(list)
 for l in L[:-1]:
  x,u,w=map(int,l.split());assert normal(word(u,w,d[i]),H)==G0[x];C2[x].append((u,w));
 R=[];tests=[];good=None
 for p in P0:
  X0=[C2[Sg[q]]for q in p];A0=[mmatch(q)for q in X0];D1=D+sorted({z for Q in X0 for z in Q});W1=[word(u,w,d[i])for u,w in D1];parts=matroid(W1);cp={j:r for r,J in parts.items()for j in J};joined=collections.defaultdict(set);
  for j0,z in enumerate(D):joined[cp[j0]].add(DB[z]);
  jn=max(map(len,joined.values()));
  q=dict(plane=p,cells=[len(r)for r in X0],matching=A0,source_examples=len(plans[p]),span_rank=len(eliminate(W1)),new_atoms=len(D1)-len(D),joined_native_blocks=jn,components=len(parts));R.append(q);tests.append((jn,sum(A0),len(set(x for x in A0 if x>1)),len(D1),len(R)-1))
 print('planes',len(R),'cells',len(C2),'joined',collections.Counter(z['joined_native_blocks']for z in R),flush=True)
 for *_,j0 in sorted(tests,reverse=True)[:a.maxsat]:
  q=R[j0];D1=D+sorted({z for p in q['plane']for z in C2[Sg[p]]});A0=solve(D1,A,[d[i],d[j],d[k]],a.out.with_name(a.out.stem+f'-plane{j0}.json'),a.seconds,len(A)-1);q['cover']=A0;print(j0,q['matching'],q['joined_native_blocks'],A0['status'],flush=True)
  if A0['status']=='sat':
   X0=[]
   for z in A0['scheme']:
    a0=[0,0,0]
    for t,b in zip(z,(i,k,j)):a0[b]=xor(Z[b][0][p]for p in ix(t))
    X0.append(tuple(a0))
   assert coeff(X0,49,63,63)==coeff(S,49,63,63);Y0=sorted(P)+X0;good=a.out.with_name(a.out.stem+f'-BINARY-RANK{len(Y0)}.json');
   with good.open('x')as fp:json.dump(dict(n=[7,7,9],m=len(Y0),**{c:[[zz[r]>>p&1 for p in range([49,63,63][r])]for zz in Y0]for r,c in enumerate('uvw')}),fp,separators=(',',':'));fp.write('\n');
   break
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),base=str(a.base),pair=a.pair,packet=len(A),native_atoms=len(D),all_literal_planes=len(plans),tested=len(R),results=R,verified_witness=str(good)if good else None,scope='Actual transitive triangle grades 12,23,13 on three pair-span components, whose grade sum has an explicit rank-one mixed lift. Every selected extension is fully saturated on all seven grades and pair-cover exact SAT uses unrestricted opposite coefficients. Compiled cell census and complete target replay, no rank conclusion outside fixed spans.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()

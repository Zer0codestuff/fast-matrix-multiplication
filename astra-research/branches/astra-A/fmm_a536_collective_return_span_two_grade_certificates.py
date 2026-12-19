"""Two-grade rectangle bridge cells, exact return-cost filters, then target-aware cover tests."""
from pathlib import Path
from itertools import product,combinations
import argparse,json,collections,subprocess,random
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos,add
from fmm_a498_exact_offdiagonal_grade_lifts import word,ix
from fmm_a524_full_seam_packet_saturated_cover import compress,cv,xor,solve
from fmm_a500_exact_macro_grade_dictionary_cover import bx,coordinates
from fmm_a526_packet_component_cover_budget import matroid
from fmm_a495_native_escape_depth_two_three_independent import eliminate,normal
from fmm_a492_verified_mixed_bridge_seed_generator import coeff
from fmm_a533_one_grade_bridge_helper_core_census import mmatch

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('base',type=Path);p.add_argument('inpacket',type=Path);p.add_argument('out',type=Path);p.add_argument('--planes',type=int,default=80);p.add_argument('--maxsat',type=int,default=8);p.add_argument('--seconds',type=int,default=15);p.add_argument('--pair',default='wu');p.add_argument('--component-returns',action='store_true');a=p.parse_args();Y=list(next(iter(read(a.source))));O=list(next(iter(read(a.base))));P=set(O)&set(Y);S=sorted(set(Y)-P);T=sorted(set(O)-P);Z=[compress([z[k]for z in S+T])for k in range(3)];d=[len(D)for D,G in Z];i,j=map('uvw'.index,a.pair);k=3-i-j;
 if d[i]>d[j]:i,j=j,i
 A=[tuple(cv(z[r],Z[r][1])for r in (i,k,j))for z in S];B=[tuple(cv(z[r],Z[r][1])for r in (i,k,j))for z in T];X=coeff(A,d[i],d[k],d[j]);assert X==coeff(B,d[i],d[k],d[j]);f=a.inpacket.with_name(a.inpacket.stem+f'-{a.pair}.txt');
 with f.open()as fp:r=subprocess.run(['tmp/fmm_a524_small_packet_rankone_complete'],stdin=fp,capture_output=True,text=True,timeout=45,check=True);
 L=r.stdout.splitlines();assert L[-1].startswith('DONE ');D=[tuple(map(int,z.split()))for z in L[:-1]];W=[word(u,w,d[i])for u,w in D];K=matroid(W);H=eliminate(W);U0=collections.defaultdict(list);DB={};groups={};
 for h,I in K.items():
  groups[h]=len(I)
  for z in I:DB[D[z]]=h
 plans=collections.defaultdict(list);J0=sorted(set((u,w)for u,v,w in A+B));
 for (u,w),(v,z) in combinations(J0,2):
  l,r=DB[u,w],DB[v,z];
  if l==r:continue
  q1=normal(word(u,z,d[i]),H);q2=normal(word(v,w,d[i]),H)
  if not q1 or not q2 or q1==q2:continue
  g=tuple(sorted([q1,q2,q1^q2]));plans[g].append((min(l,r),max(l,r),u,w,v,z));
 print('rectangle grade planes',len(plans),flush=True);
 # Prioritize all three component-pair types and native support flexibility.
 M=collections.defaultdict(list)
 for g,L in plans.items():
  for q in set((x[0],x[1])for x in L):M[q].append(g)
 RR=[];rr=random.Random(534)
 for q,L in sorted(M.items()):
  rr.shuffle(L);L.sort(key=lambda t:-len(plans[t]));RR.extend(L[:a.planes//len(M)+1]);
 P0=sorted(plans) if a.planes>=len(plans) else list(dict.fromkeys(RR))[:a.planes];G0=sorted({x for p in P0 for x in p});Sg={x:i for i,x in enumerate(G0)};
 f=a.out.with_suffix('.txt');
 with f.open('x')as fp:
  print(d[i],d[j],len(D),file=fp)
  for s,t in product(range(d[i]),range(d[j])):
   q=normal(1<<(t*d[i]+s),H);print(*((q>>(64*k))&((1<<64)-1)for k in range(8)),file=fp)
  print(len(G0),file=fp)
  for q in G0:print(*((q>>(64*k))&((1<<64)-1)for k in range(8)),file=fp)
 with f.open()as fp:r=subprocess.run(['tmp/fmm_a533_rankone_affine_grade_cells'],stdin=fp,capture_output=True,text=True,timeout=115,check=True)
 L=r.stdout.splitlines();assert L[-1].startswith('DONE ');C2=collections.defaultdict(list)
 for l in L[:-1]:
  x,u,w=map(int,l.split());assert normal(word(u,w,d[i]),H)==G0[x];C2[x].append((u,w));
 pure=set(W);double={x^y for x,y in combinations(W,2)};cache={0:0}
 def pcost(x):
  if x not in cache:
   cache[x]=1 if x in pure else 2 if x in double else 3 if any((x^z) in double for z in pure) else 4 if any((x^z) in double for z in double) else 20
  return cache[x]
 S0,K1=bx(W);Cs=[tuple(W[i]for i in J)for J in K.values()];kn={i:j for j,J in enumerate(K.values())for i in J};splits={};tcost={};cc=collections.Counter();
 def proj(x):
  if x not in splits:
   m=coordinates(x,S0);assert m is not None;a0=[0]*len(Cs)
   for i in ix(m):a0[kn[i]]^=W[i]
   splits[x]=tuple(a0)
  return splits[x]
 def canon(L):
  H=eliminate(L)
  for i in sorted(H,reverse=True):
   for j in sorted(H):
    if i>j and H[j]>>i&1:H[j]^=H[i]
  return tuple(sorted(H.values()))
 def piece(L,i):
  K0=canon(L);t=len(K0);ky=i,K0
  if ky in tcost:return tcost[ky]
  if not t:return 0
  C=Cs[i];out=99;J=eliminate(K0);F=collections.defaultdict(list)
  for x in C:F[normal(x,J)].append(x)
  if len(eliminate(F[0]))==t:out=t
  if out==99:
   for q,S in F.items():
    if not q or len(F[0])+len(S)<t+1:continue
    if len(eliminate(F[0]+S))==t+1:out=t+1;break
  if out==99:
   Q=sorted(set(F)-{0})
   for q,r in combinations(Q,2):
    s=q^r;
    if s in F and s<r:continue
    A=F[0]+F[q]+F[r]+F.get(s,[])
    if len(A)<t+2:continue
    if len(eliminate(A))==t+2:out=t+2;break
  tcost[ky]=out;return out
 def cover(L):
  K0=canon(L);R=[proj(x)for x in K0];return sum(piece([z[i]for z in R],i)for i in range(len(Cs)))

 R=[];tests=[];good=None
 for p in P0:
  X0=[C2[Sg[q]]for q in p];A0=[mmatch(q)for q in X0];cost=0;bad=0;cnt=0;min_gap=0;cell_bad=0;
  if max(A0)>2:bad=-1
  else:
   Q=[];
   for A1 in X0:
    A2=[(word(u,w,d[i]),)for u,w in A1];
    for (u,w),(v,z) in combinations(A1,2):
     if u==v or w==z:continue
     d1=word(u,w,d[i]);d2=word(v,z,d[i]);q=pcost(d1^d2)
     if q>2:cell_bad+=1
     A2.append((d1,d2));
    Q.append(A2)
   for L in product(*Q):
    n=sum(map(len,L));c0=sum(pcost(xor(t))for t in L if len(t)==2);c1=min(pcost(xor(z))for z in product(*L));c=c0+c1;cnt+=1;
    if c>n and a.component_returns:
     cc['large_individual_return']+=1
     L0=[xor(g[0]for g in L)]+[xor(t)for t in L if len(t)==2];r0=cover(L0)
     if r0<=n:cc['collectively_replaced']+=1;c=r0
    if c>n:bad+=1;min_gap=max(min_gap,c-n)
  q=dict(plane=p,cells=[len(r)for r in X0],matching=A0,patterns=cnt,unreplaceable_patterns=bad,unreplaceable_same_grade_pairs=cell_bad,largest_pure_overhead=min_gap,source_examples=len(plans[p]));R.append(q)
  if bad or cell_bad:tests.append((max(A0),min_gap,bad,cell_bad,sum(q['cells']),len(R)-1))
 print('planes tested',len(R),'filtered',len(R)-len(tests),'cells',len(C2),'checks',sum(q['patterns']for q in R),flush=True)
 for *_,j0 in sorted(tests,reverse=True)[:a.maxsat]:
  q=R[j0];D1=D+sorted({z for p in q['plane']for z in C2[Sg[p]]});A0=solve(D1,A,[d[i],d[j],d[k]],a.out.with_name(a.out.stem+f'-plane{j0}.json'),a.seconds,len(A)-1);q['cover']=A0;print(j0,q['matching'],q['unreplaceable_patterns'],A0['status'],flush=True)
  if A0['status']=='sat':
   X0=[]
   for z in A0['scheme']:
    a0=[0,0,0]
    for t,b in zip(z,(i,k,j)):a0[b]=xor(Z[b][0][p]for p in ix(t))
    X0.append(tuple(a0))
   assert coeff(X0,49,63,63)==coeff(S,49,63,63);Y0=sorted(P)+X0;good=a.out.with_name(a.out.stem+f'-BINARY-RANK{len(Y0)}.json');
   with good.open('x')as fp:json.dump(dict(n=[7,7,9],m=len(Y0),**{c:[[zz[r]>>p&1 for p in range([49,63,63][r])]for zz in Y0]for r,c in enumerate('uvw')}),fp,separators=(',',':'));fp.write('\n');
   break
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),base=str(a.base),pair=a.pair,plane_count=len(plans),tested=len(R),results=R,collective_replacement_checks=cc,verified_witness=str(good)if good else None,scope='Conditional cancellation rule: in a transverse two-grade plane, three nonzero cell output sums are the same v. If v=0 and matching≤2, each occupied grade has a balancing two-atom pair; replace pure sums. If v≠0, choose one representative per cell, return their three-atom sum and each additional within-cell difference to base WU. If every legal matching admits pure total support ≤ exterior count, no cover can improve. Exact complete rank-one affine cells; costs ≤4 computed from all native one- and two-sums, larger costs treated as unknown >4 (cannot yield false exclusion). Optional second filter covers the entire grade-kernel return subspace collectively; exact pure matroid component direct sum and native quotient flags up to two exterior dimensions. Costs above that scope are unknown and never used to certify replacement. Remaining targeted cases use exact SAT.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()

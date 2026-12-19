"""Finite exact small-packet search, not just ordinary flattening, on the full crossed integer-compatible support."""
from pathlib import Path
from itertools import product,combinations
import argparse,json,collections,subprocess,time
from fmm_a384_dyad_dictionary_bruteforce_audit import read,pos,add,in_span
from fmm_a498_exact_offdiagonal_grade_lifts import word
from fmm_a524_full_seam_packet_saturated_cover import compress,cv,xor
from fmm_a495_native_escape_depth_two_three_independent import eliminate,normal
from fmm_a492_verified_mixed_bridge_seed_generator import coeff
from fmm_a526_packet_component_cover_budget import matroid

def solver(S,k,cap=30000):
 c=[compress([x[i]for x in S])for i in range(3)];d=[len(D)for D,B in c];w=d.index(max(d));i,j=[i for i in range(3)if i!=w];Z=[tuple(cv(z[r],c[r][1])for r in (i,w,j))for z in S];
 T=[xor(word(u,v,d[i])for u,t,v in Z if t>>p&1)for p in range(d[w])];B=eliminate(T);r=len(B);g=k-1-r;assert r==d[w] and g>=0;
 D={word(u,v,d[i]):(u,v)for u,v in product(range(1,1<<d[i]),range(1,1<<d[j]))};H=collections.defaultdict(list)
 for x in D:H[normal(x,B)].append(x)
 Q=sorted(set(H)-{0});
 for n0,L in enumerate(combinations(Q,g)):
  if n0>=cap:return 'incomplete',None
  G={0};bad=False
  for l in L:
   if l in G:bad=True;break
   G|={l^x for x in G}
  if bad:continue
  H1=[x for q in G for x in H.get(q,[])];
  if len(H1)<r+g:continue
  B0={};
  for x in H1:add(B0,x,0)
  if len(B0)!=r+g:continue
  assert all(in_span(B0,x)for x in T);C={};I=[];
  for x in H1:
   if add(C,x,1<<len(I))is None:I.append(x)
  V=collections.Counter();
  for p,y in enumerate(T):
   z=0
   while y:x,id0=C[(y&-y).bit_length()-1];y^=x;z^=id0
   for a in pos(z):V[a]^=1<<p
  W=[];
  for a,h in V.items():
   if not h:continue
   u,v=D[I[a]];X=[0,0,0]
   for s,_ in zip((u,h,v),(i,w,j)):pass
   for s,p in zip((u,h,v),(i,w,j)):X[p]=xor(c[p][0][b]for b in pos(s));
   W.append(tuple(X))
  assert len(W)<k and coeff(W,49,63,63)==coeff(S,49,63,63)
  return 'positive',W
 return 'unsat',None

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('base',type=Path);p.add_argument('oldpacket',type=Path);p.add_argument('out',type=Path);p.add_argument('--sizes',default='3,4,5,6');p.add_argument('--with-helper',default='3,4,5');p.add_argument('--maxout',type=int,default=20000);a=p.parse_args();S=sorted(set(next(iter(read(a.source)))));O=sorted(set(next(iter(read(a.base)))));P=sorted(set(S)&set(O));L=sorted(set(S)-set(P));assert len(L)==35;D=sorted(set(O)-set(P));Z=[compress([z[i]for z in L+D])for i in range(3)];dim=[len(x[0])for x in Z];E=json.loads(a.oldpacket.read_bytes());f=a.oldpacket.with_name(a.oldpacket.stem+'-wu.txt');
 with f.open()as fp:r=subprocess.run(['tmp/fmm_a524_small_packet_rankone_complete'],stdin=fp,capture_output=True,text=True,timeout=45,check=True);
 R=r.stdout.splitlines();Z0=[tuple(map(int,l.split()))for l in R[:-1]];W0=[word(u,w,dim[2])for u,w in Z0];K=matroid(W0);tag={}
 for ix0,J in enumerate(sorted(K.values(),key=lambda z:-len(z))):
  P0={Z0[j]for j in J};
  for t in L:
   if (cv(t[2],Z[2][1]),cv(t[0],Z[0][1]))in P0:tag[t]=ix0;
 assert len(tag)==35;
 X=L+P;assert all(len(eliminate([word(z[i],z[j],[49,63,63][i])for z in X]))==313 for i,j in [(0,1),(1,2),(2,0)]);
 Q=[];ex=None
 for k,use_h in sorted(set((int(k),0)for k in a.sizes.split(',')if k)|set((int(k),1)for k in a.with_helper.split(',')if k)):
  f=a.out.with_name(a.out.stem+f'-k{k}-helper{use_h}.txt');
  with f.open('x')as fp:
   print(len(X),len(L),k,use_h,a.maxout,file=fp);
   for t in X:print(*t,tag.get(t,-1),file=fp)
  with f.open()as fp:r=subprocess.run(['tmp/fmm_a538_small_seam_packets_rank_screen'],stdin=fp,capture_output=True,text=True,timeout=65,check=True);
  R=r.stdout.splitlines();H=[];n0=0;counts=collections.Counter();bad=0;out=None
  for l in R:
   if l.startswith('DONE '):n0=int(l.split()[1]);continue
   if l.startswith('H '):H.append(list(map(int,l.split()[1:])));continue
   if not l.startswith('P '):continue
   J=list(map(int,l.split()[4:]));A0=[X[j]for j in J];r,w=solver(A0,k);counts[r]+=1
   if w is not None:
    Y=w+[z for j,z in enumerate(X)if j not in J];assert coeff(Y,49,63,63)==coeff(O,49,63,63);out=a.out.with_name(a.out.stem+f'-K{k}-BINARY-RANK{len(Y)}.json');
    with out.open('x')as fp:json.dump(dict(n=[7,7,9],m=len(Y),**{c:[[zz[r]>>p&1 for p in range([49,63,63][r])]for zz in Y]for r,c in enumerate('uvw')}),fp,separators=(',',':'));fp.write('\n');
    ex=dict(path=str(out),removed=J,old=k,new=len(w));break
  print(k,use_h,n0,H,counts,ex,flush=True);Q.append(dict(size=k,helper=use_h,subsets=n0,low_modal_shapes=H,exact_trials=counts,witness=ex));
  if ex:break
 with a.out.open('x')as fp:json.dump(dict(source=str(a.source),base=str(a.base),results=Q,scope='For original pair columns independent in all three modes, actual modal ranks of each subpacket equal factor ranks. Screen rest exhaustively; each exact low-modal trial admits all rank-one dyads in its compact rectangle, not seed dyads. Whole known minimal core subpackets excluded only by true rank minimality. Covers one additional untouched helper where specified; call caps separately tracked.'),fp,indent=2);fp.write('\n')
if __name__=='__main__':main()

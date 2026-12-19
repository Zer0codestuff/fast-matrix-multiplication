"""Prepare degree≤7 codim flag lattice, then use an independent compiled high-pivot cover test."""
from pathlib import Path
from itertools import product
import argparse,json,subprocess,collections
from fmm_a494_native_escape_two_outside_dyads import reconstruct
from fmm_a495_native_escape_depth_two_three_independent import matrix,target

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--codim3-only',action='store_true');p.add_argument('--outside',type=int,choices=[5,6,7,8],required=True);a=p.parse_args();d=json.loads(a.source.read_bytes());T=[tuple(z)for z in d['cores'][3]['canonical_slots']];D=[matrix(u,w)for u,v,w in T];E=target(T);N=tuple(D+[matrix(40,63)]);Fv=[t[1]for t in T];s=[''.join(str(int(v>>j&1))for v in Fv)for j in range(9)];Ct=[int(x[::-1],2)for x in s];
 Q={q for q in range(1,1<<15)if all((q&m).bit_count()%2==0 for m in Ct)};assert len(Q)==63;V=[0];
 for x in D:V.extend([y^x for y in V]);
 P={frozenset({0})};n0=a.outside;dmax=n0-n0.bit_length();L=[];hist=collections.Counter();skip=[];
 for dim in range(1,dmax+1):
  P={frozenset(H|{e^v for v in H})for H in P for e in Q if e not in H};assert len(P)=={1:63,2:651,3:1395,4:651}[dim]
  for H in sorted(P,key=lambda z:tuple(sorted(z))):
   k=tuple(sorted(H-{0}));N0=[V[z]for z in [1<<j for j in range(15)]+[32767]if all(not((z&w).bit_count()&1)for w in k)];hist[dim,len(N0)]+=1
   if len(N0)<15-n0:continue
   if (dim!=3 if a.codim3_only else dim>2):skip.append([dim,k,len(N0)]);continue
   R={};A=[];
   for j in range(1,32768):
    if any((j&w).bit_count()&1 for w in k):continue
    y=V[j];m=y
    while m:
     b=m.bit_length()-1
     if b not in R:R[b]=m;A.append(y);break
     m^=R[b]
    if len(A)==15-dim:break
   assert dim<=3 and len(A)==15-dim;L.append((dim,A,N0,k))
 f=a.out.with_suffix('.txt');
 with f.open('x')as fp:
  print(n0,len(L),file=fp);print(*D,file=fp);print(*E,file=fp);
  for d,H,I,k in L:print(d,len(I),*H,*I,file=fp)
 with f.open()as fp:r=subprocess.run(['tmp/fmm_a501_exact_local_escape_codim3'if a.codim3_only else 'tmp/fmm_a497_native_escape_codim2_independent'],stdin=fp,capture_output=True,text=True,timeout=270,check=True);
 a.out.with_suffix('.log').open('x').write(r.stdout+r.stderr);K=[];w=None;A={matrix(u,w):(u,w)for u,w in product(range(1,64),repeat=2)};lines=r.stdout.splitlines();
 for j,l in enumerate(lines):
  if l.startswith('CHECK '):K.append(list(map(int,l.split()[1:])))
  if l.startswith('WIN '):
   idx,dim,cnt=map(int,l.split()[1:]);R=list(map(int,lines[j+1].split()));Z=[(A[y][0],z,A[y][1])for y,z in zip(R,reconstruct(R,E))];assert target(Z)==E and len(Z)==15 and all(z[1]for z in Z);w=dict(H=idx,dim=dim,outside=cnt,scheme=Z)
 R=dict(source=str(a.source),outside_cut=n0,qualified=len(L),excluded_unresolved_higher_codim=skip,completed=len(K),heavy_planes=[line for line in lines if line.startswith('PLANES ')],test_total=sum(x[4]for x in K),levels=[[*z,h]for z,h in sorted(hist.items())],details=K,witness=w,scope='Second compiled exact outside-distance test; private dyads encoded as raw 36-bit words, with high-pivot bases, independent generation of annihilator subspaces, mathematical transversality cutoff, and exact support re-expansion if positive. Codimension three and four have too few retained native atoms through outside count seven. When codim3-only is requested, enumerate its heavy two-dimensional grade planes: any independent set of eight outside atoms in a three-dimensional grade space has a plane with at least four of them (average 24/7), then extend using all occupied affine grade cosets.')
 print({k:v for k,v in R.items() if k not in ('details','levels')},flush=True)
 with a.out.open('x')as f:json.dump(R,f,separators=(',',':'));f.write('\n')
if __name__=='__main__':main()

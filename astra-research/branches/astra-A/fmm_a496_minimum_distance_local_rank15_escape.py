"""Exact cover by native dyads and codimension-graded lifts in the local 6×9×6 MM tensor."""
from itertools import product,combinations
from pathlib import Path
import argparse,json,collections,time
from fmm_a495_native_escape_depth_two_three_independent import eliminate,matrix,normal,rank,target,span
from fmm_a494_native_escape_two_outside_dyads import reconstruct

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--outside',type=int,choices=[5,6],required=True);p.add_argument('--max-h',type=int,default=2000);a=p.parse_args();d=json.loads(a.source.read_bytes());T=[tuple(z)for z in d['cores'][3]['canonical_slots']];Y=T+[(40,0,63)];V=[x[1]for x in Y];D=[matrix(u,w)for u,v,w in Y];S=eliminate(D);C=target(T);A={matrix(u,w):(u,w)for u,w in product(range(1,64),repeat=2)};Dgrades={v:normal(v,S)for v in A};
 Ct=[sum(1<<j for j,z in enumerate(T)if z[1]>>p&1)for p in range(9)];Du=[x for x in range(1,1<<15)if all((x&t).bit_count()%2==0 for t in Ct)];assert len(Du)==63;
 Cnative=[1<<i for i in range(15)]+[(1<<15)-1];Svalues=[0];
 for x in D[:15]:Svalues.extend(y^x for y in tuple(Svalues))
 W={frozenset({0})};Rs=[];F=[];k=a.outside;typ=Counter=collections.Counter();I0=[];start=time.monotonic();
 dmax=k-k.bit_length() # ceil(log2(k+1)) is k.bit_length().
 for dim in range(1,dmax+1):
  W={frozenset(H|{e^v for v in H})for H in W for e in Du if e not in H};assert len(W)=={1:63,2:651,3:1395}[dim]
  for Q in sorted(W,key=lambda z:tuple(sorted(z))):
   G=eliminate(Q);I=[j for j,x in enumerate(Cnative)if all(not(x&t).bit_count()%2 for t in G.values())];typ[dim,len(I)]+=1
   if len(I)>=15-k:I0.append((dim,tuple(sorted(Q-{0})),I));
 print('qualifying',collections.Counter(d0 for d0,_,_ in I0),flush=True);
 for dim,Q,I in I0[:a.max_h]:
  D0=[D[i]for i in I];B0=eliminate(D0);D1=[];B1={}
  for mask in range(1,1<<15):
   if any((mask&t).bit_count()%2 for t in Q):continue
   y=Svalues[mask];z=normal(y,B1);
   if z:D1.append(y);B1[(z&-z).bit_length()-1]=z
   if len(D1)==15-dim:break
  assert len(B1)==15-dim and all(not normal(v,B1)for v in C+D0)
  H=collections.defaultdict(list);O=15-len(D0);test=0;cells=0;hit=None
  for x,g in Dgrades.items():
   if g:H[normal(x,B1)].append(x)
  h0={q:tuple({normal(v,B0)for v in z})for q,z in H.items()};G0={q:Dgrades[z[0]]for q,z in H.items()};assert all(all(Dgrades[w]==G0[q]for w in z)for q,z in H.items())
  def lk(Qs):
   nonlocal test,cells
   A0=sum((H.get(z,[]) for z in Qs),[]);
   if len(A0)<O:return None
   test+=1
   if rank(x for q in Qs for x in h0.get(q,()))<O:return None
   cells+=1;R=D0.copy();v=B0.copy()
   for y in A0:
    x=normal(y,v);
    if x:R.append(y);v[(x&-x).bit_length()-1]=x
    if len(R)==15:break
   assert len(R)==15 and all(not normal(x,v)for x in C)
   Z=[(A[y][0],z,A[y][1])for y,z in zip(R,reconstruct(R,C))];assert target(Z)==C and all(v for u,v,w in Z)
   return dict(cosets=Qs,retained_native=I,scheme=Z,outside=sum(bool(Dgrades[y])for y in R))
  if dim==1:
   for q in H:
    hit=lk((q,));
    if hit:break
  elif dim==2:
   # With ≥4 required external atoms, some occupied grade in a successful plane has size ≥2.
   assert O>=4
   for q in H:
    if len(H[q])<2:continue
    for r in H:
     if G0[q]==G0[r]:continue
     t=q^r
     if (len(H[r])>=2 and r<q)or (len(H.get(t,[]))>=2 and t<q)or (t in H and t<r):continue
     hit=lk((q,r,t));
     if hit:break
    if hit:break
  else:raise ValueError('scope cap d<=2 for the requested cutoff')
  Rs.append(dict(codim=dim,dual=Q,native=I,viable_projected_cells=test,positive=cells,hit=hit));
  if hit:F.append(hit);print('FOUND',hit['outside'],'dim',dim,'native',len(I),flush=True);break
 print('DONE',len(Rs),'/',len(I0),'result',len(F),'viable',sum(x['viable_projected_cells']for x in Rs),'seconds',round(time.monotonic()-start,2),flush=True)
 with a.out.open('x')as f:json.dump(dict(source=str(a.source),max_outside=k,max_external_grade_dim=dmax,dual_histogram=[[*key,val]for key,val in sorted(typ.items())],qualified=len(I0),tested=Rs,witness=F,scope='For a minimal 15-atom core algorithm, its dyads are independent. If k are outside S(native), k+1 native labels are omitted, and their affine rank is at least ceil log2(k+1). Thus outside grade rank d≤k−ceil log2(k+1). The 15-dimensional lift of all its dyads intersects native S in a codim-d space H containing the actual 9-dimensional target; H must contain ≥15−k native atoms. Enumerate H by annihilator subspaces, then all rank-one quotient cells transverse to S/H, with exact dictionary rank. For d2 every potentially successful plane has ≥4 external atoms and therefore a cell of size ≥2. Positive solutions reconstruct and reexpand the full target.'),f,separators=(',',':'));f.write('\n')
if __name__=='__main__':main()

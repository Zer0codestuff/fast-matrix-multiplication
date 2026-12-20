"""Certify entire rational rank-one fibres by lifting their full tangent space through known subspaces."""
import collections,itertools,json,math
from fractions import Fraction as Q
s=open('fmm_a871_corrected_two_adic_lifts.py').read().split('rng=random.Random')[0];exec(s)
F0=json.load(open(f'FMM-A871-corrected-two-adic-lifts-free{a.axis}.json'))
K=collections.defaultdict(list);KU=collections.defaultdict(set);KV=collections.defaultdict(set)
L=list(NATIVE)+[(tuple(t['u']),tuple(t['v']))for t in F0['exact']]
p0=Path(f'FMM-A866-ghost-raw-dyad-hensel-free{a.axis}.json')
if p0.exists():
 G0=json.load(p0.open());L.extend((tuple(t['u']),tuple(t['v']))for q in G0['branches']for t in q['found'])
for u,v in L:
 u,v=norm(u),norm(v)
 K[(bitpair(u,4)[0],bitpair(v,4)[0])].append((u,v))
 KU[v].add(u);KV[u].add(v)
def prim2(V):
 g=math.gcd(*V)
 if not g:return V
 j=g&-g
 return tuple(x//j for x in V)
def directions(V,base,p):
 Q0={}
 for v in sorted(V):
  u=prim2(tuple(x*base[p]-y*v[p]for x,y in zip(v,base)))
  w=bitpair(u,4)[0]
  while w:
   z=w.bit_length()-1
   if z not in Q0:Q0[z]=(w,u);break
   v,x=Q0[z];w^=v
 return [v for w,v in Q0.values()]
AA=None;M0=None
def exact(u,v):
 global AA,M0
 if mod3_reduce(outer3(bitpair(u,3),bitpair(v,3)),Q3)!=(0,0):return False
 if M0 is None:
  AA=[np.multiply.outer(x,y).ravel().astype(np.int64)for x,y in zip(A,B)]
  M0=flint.fmpq_mat([[int(x[k])for x in AA]for k in piv]).inv()
 V=np.multiply.outer(u,v).ravel().astype(np.int64)
 W=M0*flint.fmpq_mat([[int(V[k])]for k in piv])
 C=[Q(str(W[i,0]))for i in range(n)]
 J=collections.Counter()
 for c,R in zip(C,AA):
  if c:
   for t in np.flatnonzero(R):J[int(t)]+=c*int(R[t])
 return {t:v for t,v in J.items()if v}=={int(t):int(V[t])for t in np.flatnonzero(V)}
out=collections.defaultdict(list);stats=collections.Counter();t0=time.monotonic()
for R in F['verified_solutions']:
 if time.monotonic()-t0>=a.seconds:break
 u,v=mask(R['first']),mask(R['second']);t,w=rem4((pair(u,v),0));assert not t
 p0=(u&-u).bit_length()-1;q0=(v&-v).bit_length()-1
 J=[(0,k)for k in range(d)if k!=p0]+[(1,k)for k in range(e)if k!=q0]
 X=[rem2(pair(1<<k,v)if q==0 else pair(u,1<<k))for q,k in J]
 QQ,Tn=gf2(X);c=cover(w,QQ)
 core=dict(u=str(u),v=str(v),tangent=len(Tn))
 if c is None:
  out['excluded'].append(core);continue
 if not K[u,v]:
  out['unknown_no_base'].append(core);continue
 bu,bv=K[u,v][0]
 DU=directions(KU[bv],bu,p0);DV=directions(KV[bu],bv,q0)
 assert len(DU)+len(DV)<=len(Tn)
 typ='certified' if len(DU)+len(DV)==len(Tn) else 'unknown_tangent'
 if typ=='certified' and DU and DV and not all(exact(x,y)for x,y in itertools.product(DU,DV)):typ='unknown_mixed_cross'
 out[typ].append(dict(**core,u_basis=[bu,*DU],v_basis=[bv,*DV],dimensions=[len(DU)+1,len(DV)+1]))
for k,L in out.items():print(k,len(L),dict(collections.Counter(tuple(v.get('dimensions',[]))for v in L)),flush=True)
print('COMPLETE_ATOMS',sum(map(len,out.values()))==len(F['verified_solutions']),flush=True)
with open(f'FMM-A873-corrected-two-adic-fibre-classes-free{a.axis}.json','x')as f:
 json.dump(dict(axis=a.axis,classes=out,complete_atoms=sum(map(len,out.values()))==len(F['verified_solutions'])),f,separators=(',',':'));f.write('\n')

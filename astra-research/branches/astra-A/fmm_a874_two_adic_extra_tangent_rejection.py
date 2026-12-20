"""Close excess mod-2 tangents using mod-8 obstruction and uniform mod-4 normal injectivity."""
import collections,itertools,json
s=open('fmm_a871_corrected_two_adic_lifts.py').read().split('rng=random.Random')[0];exec(s)
F=json.load(open(f'FMM-A873-corrected-two-adic-fibre-classes-free{a.axis}.json'))
def words(V):
 L=[0]
 for x in V:L+=list(y^x for y in L)
 return L
def digit(v,k):return (v[0]>>k&1)+2*(v[1]>>k&1)
def gauge(V,k):
 v=bitpair(V,4);c=digit(v,k);assert c in (1,3)
 return mul4(v,c)
out=[]
for U in F['classes'].get('unknown_tangent',[]):
 u,v=int(U['u']),int(U['v']);p0=(u&-u).bit_length()-1;q0=(v&-v).bit_length()-1
 J=[(0,k)for k in range(d)if k!=p0]+[(1,k)for k in range(e)if k!=q0]
 JJ={v:i for i,v in enumerate(J)}
 X=[rem2(pair(1<<k,v)if q==0 else pair(u,1<<k))for q,k in J]
 QQ,K=gf2(X)
 Ua=[bitpair(V,4)for V in U['u_basis'][1:]]
 Va=[bitpair(V,4)for V in U['v_basis'][1:]]
 dirs=[(0,V)for V in Ua]+[(1,V)for V in Va]
 D0=[mask(JJ[h,k]for k in bits(V[0]))for h,V in dirs]
 true_dirs=set(words(D0));W=words(K);assert true_dirs.issubset(W)
 bu,bv=gauge(U['u_basis'][0],p0),gauge(U['v_basis'][0],q0)
 assert bu[0]==u and bv[0]==v and rem4(outer4(bu,bv))==(0,0)
 def split(m):
  ss=[0,0]
  for j in bits(m):
   h,k=J[j];ss[h]|=1<<k
  return ss[0],ss[1]
 def allows(m,bu,bv,nonlinear):
  x,y=split(m)
  R=sum4(outer4((x,0),bv),outer4(bu,(y,0)))
  if nonlinear:R=sum4(R,(0,pair(x,y)))
  lo,hi=rem4(R);assert not lo
  return cover(hi,QQ)is not None
 nonlinear=[m for m in W if m not in true_dirs and allows(m,bu,bv,True)]
 fail=[]
 for s0 in range(1<<len(dirs)):
  x,y=bu,bv
  for i0 in bits(s0):
   k,V=dirs[i0]
   if k==0:x=sum4(x,mul4(V,2))
   else:y=sum4(y,mul4(V,2))
  assert rem4(outer4(x,y))==(0,0)
  V=[m for m in W if m not in true_dirs and allows(m,x,y,False)]
  if V:fail.append([s0,list(map(str,V))])
 out.append(dict(U,mod8_ghost_survivors=list(map(str,nonlinear)),normal_injectivity_fail=fail,
                 complete=not nonlinear and not fail))
print(a.axis,'extra tangent fibres',len(out),'fully classified',sum(x['complete']for x in out),
      'mod8 ghosts',collections.Counter(len(x['mod8_ghost_survivors'])for x in out),
      'normal failures',collections.Counter(len(x['normal_injectivity_fail'])for x in out),flush=True)
with open(f'FMM-A874-two-adic-extra-tangent-rejection-free{a.axis}.json','x')as file:
 json.dump(dict(axis=a.axis,branches=out),file,indent=2);file.write('\n')

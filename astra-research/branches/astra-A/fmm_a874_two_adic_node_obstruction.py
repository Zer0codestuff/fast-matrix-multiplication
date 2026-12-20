"""Close pure-branch mixed fibres using the first nonzero mixed valuation."""
import collections,itertools,json
s=open('fmm_a871_corrected_two_adic_lifts.py').read().split('rng=random.Random')[0];exec(s)
F=json.load(open(f'FMM-A873-corrected-two-adic-fibre-classes-free{a.axis}.json'))
def words(V):
 L=[0]
 for x in V:L+=list(y^x for y in L)
 return L
out=[]
for U in F['classes'].get('unknown_mixed_cross',[]):
 u,v=int(U['u']),int(U['v']);p0=(u&-u).bit_length()-1;q0=(v&-v).bit_length()-1
 J=[(0,k)for k in range(d)if k!=p0]+[(1,k)for k in range(e)if k!=q0]
 X=[rem2(pair(1<<k,v)if q==0 else pair(u,1<<k))for q,k in J]
 QQ,K=gf2(X);px=words([bitpair(V,4)[0]for V in U['u_basis'][1:]])[1:]
 py=words([bitpair(V,4)[0]for V in U['v_basis'][1:]])[1:]
 maybe=[]
 for x,y in itertools.product(px,py):
  if cover(rem2(pair(x,y)),QQ)is not None:maybe.append([str(x),str(y)])
 C=dict(U,done_two_pure_branches=not maybe,unobstructed_mixed_leaders=maybe)
 out.append(C)
print(a.axis,'mixed fibres',len(out),'proved union of two families',sum(x['done_two_pure_branches']for x in out),
 'remaining tangent directions',collections.Counter(len(x['unobstructed_mixed_leaders'])for x in out),flush=True)
with open(f'FMM-A874-two-adic-node-obstruction-free{a.axis}.json','x')as file:
 json.dump(dict(axis=a.axis,branches=out),file,indent=2);file.write('\n')

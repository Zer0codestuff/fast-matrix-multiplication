"""Fresh copy per leaf; no accidental intersection across alternative charts."""
import copy,json
from pathlib import Path
import sympy as sp
E=json.load(open('FMM-A1061-visible-exterior-branches-offset1.json'))
def key(z):return tuple(z['helpers']),tuple(z['profile']),tuple(z['visible_distribution'])
P={}
for f in Path('.').glob('FMM-A1064-second-joint-middle-direction-base.json'):
 for z in json.load(open(f)):
    if z.get('subchart')is None and (z['proof']or key(z)not in P):P[key(z)]=z
R=[]
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def write(M):return [[str(x)for x in r]for r in M.tolist()]
def span(L,rows):return sp.Matrix.hstack(*L)if L else sp.zeros(rows,0)
def meet(U,V):
    N=span(V.T.nullspace(),V.rows).T
    return U*span((N*U).nullspace(),U.cols)
for D in json.load(open('FMM-A1063-second-two-invisible-pencils-offset1.json')):
 if D['proof']:continue
 base=next(z for z in E if key(z)==key(D));s=P.get(key(D))
 n=len(next(z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))if z['helpers']==D['helpers'])['lines'])
 for A in D['paired_leaves']:
  z=copy.deepcopy(base)
  if s and not s['proof']:
   z['external_bases']=[copy.deepcopy(s['final'][str(n+k)])for k in range(3)]
   z['native_bases']={j:[copy.deepcopy(s['final'][j][0]),copy.deepcopy(s['final'][j][2])]for j in z['native_bases']}
  for i,V in enumerate(A['spaces']):
   X=read(z['external_bases'][i+1][1]);Y=read(V)
   z['external_bases'][i+1][1]=write(meet(X,Y))
  z['subchart']=len(R);z['projected_pair_dims']=A['dims'];R.append(z)
R.sort(key=lambda x:sum(x['projected_pair_dims']))
for z in R:
 print(z['subchart'],z['projected_pair_dims'],[read(x[1]).cols for x in z['external_bases']],flush=True)
with Path('FMM-A1069-second-two-invisible-subcharts.json').open('x')as f:
 json.dump(R,f,separators=(',',':'));f.write('\n')
print('TOTAL',len(R),flush=True)

"""A1963: single lost-ray four-anchor cuts with exact tensor rank or
split/affine witness rejection from all known physical rank-tight classes."""
from pathlib import Path
import collections as co,itertools as it,json
from fractions import Fraction as Q
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue,outer
from fmm_a1237_portal_native_shears import ray,add
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,koszul
from fmm_a1846_exceptional_near_isomorphism_census import iso
from fmm_a1857_lost_ray_quotient_saturation import targets
from fmm_a1955_four_anchor_quotient_pressure import combine
from fmm_a1823_affine_near_block_koszul_robustness import decode

def main():
 S,I,E,V=frame()
 hits=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 grp=[[i for j in (d,d+3)for i in hits[j]]for d in range(3)]
 P=[pivots(S[i][h]for i in I)for h in range(3)]
 G=[[pivots(S[i][h]for i in J)for J in grp]for h in range(3)]
 known={}
 strong={(tuple(r['target']),r['first_cut'],r['host'])for r in json.load(open('FMM-A1950-tight-quotient-independent-physical-result.json'))}
 rigid={(tuple(r['E']),r['axes'][2],r['block'])for r in json.load(open('FMM-A1859-native-quadric-secant-exact-certificate-result.json'))}
 for J,t,k,g,w,K,W,d in targets():
  if (tuple(J),t['c'],k)in strong:label='A1951-9-tight'
  elif (tuple(J),t['c'],k)in rigid:label='A1862-10'
  else:continue
  known[t['c'],k,ray(w)]=(label,J)
 for x in json.load(open('FMM-A1779-projected-lost-components-exact-rank-result.json')):
  c=x['projected_axis'];k=x['component_support'].index(True)
  known[c,k,ray(decode(x['lost']))]=('A1962-10',x['I'])
 for x in json.load(open('FMM-A1820-triple-anchor-exact-triangle-lift-result.json')):
  c=x['axes'][0];k=next(j for j in range(3)if set(x['near'])==set(grp[j]))
  known[c,k,ray(decode(x['a']))]=('A1855-10',x['exterior'])
 for x in json.load(open('FMM-A1865-bridge-pencil-two-ray-certificate-result.json')):
  c=x['axes'][0];k=x['cut_block']
  known[c,k,ray(S[x['E'][-1]][c])]=('A1867-10',x['E'])
 Z=json.load(open('FMM-A1955-four-anchor-quotient-pressure-result.json'))['data']
 results=[];hist=co.Counter();alt={}
 def block(c,k,w):
  key=c,k,ray(w)
  if key in alt:return alt[key]
  K0=pivots([w]);F=[[residue(v,K0)if h==c else v for h,v in enumerate(S[i])]for i in grp[k]]
  T,d=compact(tensor([f for f in F if all(f)]))
  z=[[h,p,*koszul(T,d,h,p)]for h in range(3)for p in range(1,min(d[h],4))]
  a=max([*d,*(x[2]for x in z)])
  if a==10:kind=('koszul-10',tuple(d),z)
  else:kind=('open',tuple(d),z)
  if key in known:kind=known[key]
  alt[key]=kind
  return kind
 for x in Z:
  if 'charts'not in x:continue
  J=x['I'];cert=[];notes=[]
  for w in x['charts']:
   c=w['C'];F=[[S[i][h]for i in J]for h in range(3)];R=[[residue(v,P[h])for v in F[h]]for h in range(3)]
   if w['lost_dim']!=1 or sum(w['C_lost_by_host'])!=1:continue
   actual=[]
   for a,b in [((c+1)%3,(c+2)%3),((c+2)%3,(c+1)%3)]:
    z=w['charges'][f'{a}{b}']['guarantee']
    if sum(z)!=4:continue
    M=[outer(F[b][i],F[c][i])for i in range(len(J))]
    # A exterior marginal is rank of the target, not rank of factor columns.
    A={}
    for i,m in enumerate(M):
     for j,v in m.items():
      if j not in A:A[j]={}
      add(A[j],R[a][i],v)
    if len(pivots(A.values()))!=z[0]:continue
    actual.append([a,b,*z])
   if not actual:continue
   k=w['C_lost_by_host'].index(1);W=decode(w['C_lost'][0])
   tag=block(c,k,W);loss=dict(C=c,host=k,charts=actual,rank_source=tag,w=w['C_lost'][0])
   if tag[0].endswith('10'):
    cert.append(loss);continue
   if tag[0]!='A1951-9-tight' or w['native_C_width']!=4:
    notes.append(loss);continue
   _,L=dependencies(R[c]);assert len(L)==1
   U=sorted(L[0]);forced=[]
   for a in range(3):
    if a==c:continue
    K=dependencies([R[a][i]for i in U])[1]
    forbidden=[]
    for q in K:
     q0=combine([F[a][i]for i in U],q)
     if residue(q0,G[a][k]):
      forbidden.append(dict(coeff=[[U[i],str(v)]for i,v in sorted(q.items())],physical=[[i,str(v)]for i,v in sorted(q0.items())]))
    forced.append(dict(axis=a,violations=forbidden))
   loss.update(support=U,forced=forced)
   if any(x['violations']for x in forced):cert.append(loss)
   else:notes.append(loss)
  if cert:hist[cert[0]['rank_source'][0]]+=1
  else:hist['unclosed']+=1
  results.append(dict(I=J,certificates=cert,near=notes))
 print(dict(hist),'distinct nonknown rays',sum(x[0]=='open'for x in alt.values()),'constructive passes',sum(n['rank_source'][0]=='A1951-9-tight'for v in results if not v['certificates']for n in v['near']),flush=True)
 with open('FMM-A1966-four-anchor-single-lost-rigidity-result.json','x')as file:
  json.dump(dict(tally=hist,results=results),file,indent=2)
if __name__=='__main__':main()

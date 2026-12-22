"""A1974. Raw-factor replay for accepted four-anchor rank certificates."""
from pathlib import Path
import collections as co,itertools as it,json
from flint import fmpq as Q,fmpq_mat as M
from fmm_a1956_four_anchor_independent_replay import rows,mat,rank,null,dot,vec,orbit

def readpath(n):return json.loads(Path(n).read_text())
def sparse(x):
 a=[Q(0)]*36
 for i,z in x:a[int(i)]=Q(str(z))
 return a
def main():
 raw=readpath('FMM-A1538-inner-sequential-v2-3-r153.json')['formula'];S=[orbit(s)for s in raw]
 H=readpath('FMM-A1724-six-parameter-shared-contact-family-result.json')['hits']
 group=[[i for j in (d,d+3)for i in H[j]]for d in range(3)];I=sum(group,[])
 F0=[[S[i][h]for i in I]for h in range(3)];N=[null(M(X).tolist(),36)for X in F0]
 assert [len(z)for z in N]==[18,18,18]
 G=[[ [S[i][h]for i in J]for J in group]for h in range(3)]
 rows0=readpath('FMM-A1956-raw-independent-charge-replay-result.json')['data']
 charge=readpath('FMM-A1955-four-anchor-quotient-pressure-result.json')
 Q0={tuple(n['I']):n for n in charge['data']}
 D=readpath('FMM-A1966-four-anchor-single-lost-rigidity-result.json')
 prior={}
 for T in readpath('FMM-A1859-native-quadric-secant-exact-certificate-result.json'):
  prior['A1862-10',tuple(T['E']),T['axes'][2],T['block']]=None
 for T in readpath('FMM-A1950-tight-quotient-independent-physical-result.json'):
  prior['A1951-9-tight',tuple(T['target']),T['first_cut'],T['host']]=None
 for T in readpath('FMM-A1779-projected-lost-components-exact-rank-result.json'):
  prior['A1962-10',tuple(T['I']),T['projected_axis'],T['component_support'].index(True)]=sparse(T['lost'])
 for T in readpath('FMM-A1820-triple-anchor-exact-triangle-lift-result.json'):
  h=T['axes'][0];k=next(j for j,g in enumerate(group)if set(g)==set(T['near']))
  prior['A1855-10',tuple(T['exterior']),h,k]=sparse(T['a'])
 for T in readpath('FMM-A1865-bridge-pencil-two-ray-certificate-result.json'):
  h=T['axes'][0]
  prior['A1867-10',tuple(T['E']),h,T['cut_block']]=S[T['E'][-1]][h]
 K=co.Counter();used=co.defaultdict(set)
 for x in rows0:
  for a,b,c,s,t in x['lossless_cuts']:
   Y=[[u*v for u in S[i][b]for v in S[i][c]]for i in x['I']]
   assert rank(Y,1296)==4
   assert Q0[tuple(x['I'])]['charts'][c]['lost_dim']==0 and (s,t)==(3,1)
   used['lossless'].add(tuple(x['I']))
 for node in D['results']:
  J=node['I'];F=[[S[i][h]for i in J]for h in range(3)]
  E=[[[dot(u,n)for n in N[h]]for u in F[h]]for h in range(3)]
  for o in node['certificates']:
   c=o['C'];k=o['host'];w=sparse(o['w'])
   L=null(list(map(list,zip(*E[c]))),len(J))
   R=[vec(x,F[c])for x in L]
   assert rank(R)==1 and rank(R+[w])==1
   assert rank(G[c][k]+[w])==rank(G[c][k])
   for a,b,n,t in o['charts']:
    L0=M(E[a]);Q1=M([[u*v for u in S[i][b]for v in S[i][c]]for i in J]);assert (L0.transpose()*Q1).rank()==n
    assert [n,t]==Q0[tuple(J)]['charts'][c]['charges'][f'{a}{b}']['guarantee']
   kind,J1=o['rank_source'];key=kind,tuple(J1),c,k;assert key in prior
   w1=prior[key]
   if w1 is None:
    X=[S[i][c]for i in J1];E1=[[dot(v,z)for z in N[c]]for v in X]
    L1=null(list(map(list,zip(*E1))),len(J1));R1=[vec(v,X)for v in L1]
    assert rank(R1)==1 and rank(R1+[w])==1
   else:assert rank([w,w1])==1
   if kind=='A1951-9-tight':
    assert rank(F[c])==4 and len(L)==1
    assert sorted(i for i,v in enumerate(L[0])if v)==o['support']
    good=0
    for g in o['forced']:
     h=g['axis']
     for z in g['violations']:
      coeff=[Q(0)]*4
      for i,f in z['coeff']:coeff[i]=Q(f)
      assert not any(vec(coeff,E[h]))
      d=vec(coeff,F[h]);assert d==sparse(z['physical'])
      R=G[h][k];assert rank(R+[d])==rank(R)+1
      good+=1
    assert good
   K[kind]+=1
   used[kind].add(tuple(J))
 used['universal_additivity']={tuple(x['I'])for x in readpath('FMM-A1965-two-host-projection-physical-replay-result.json')['closed']}
 used['pure_walk']={tuple(z['I'])for z in charge['data']if 'walk'in z}
 allsets=set().union(*used.values());openlist=[z['I']for z in charge['data']if tuple(z['I'])not in allsets]
 U=dict(chart_checks=K,per_proof={x:len(v)for x,v in used.items()},closed_unique=len(allsets),unclosed=len(openlist),unclosed_supports=openlist)
 print({k:v for k,v in U.items()if k!='unclosed_supports'},flush=True)
 with open('FMM-A1974-four-anchor-independent-certificates-result.json','x')as file:json.dump(U,file,indent=2)
if __name__=='__main__':main()

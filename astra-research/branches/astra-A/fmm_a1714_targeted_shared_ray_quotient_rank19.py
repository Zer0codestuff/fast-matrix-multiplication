"""Look for a rank-19 T/(a or b) formula that can be lifted to a two-term shared bank."""
from pathlib import Path
import itertools as it,json,collections as co,random,time
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read,find_parameters,contact_parameters
from fmm_a1245_portal_jet_rank_cleanup import tensor,shorten,canon
from fmm_a1371_realize_connected_contact_cascade import flip
from fmm_a1373_bridge_local_flip_beam import factor_key
def rays():
 _,S=read('FMM-A1457-full-r153-core-variant-0.json')
 E=json.loads(Path('FMM-A1710-six-glues-exact-normal-form-and-robust-rank-result.json').read_text())['gauges']
 U=[]
 for z in E:
    I,A,C=z['I'],z['axes'],z['scales']
    for h,groups in enumerate(((1,2),(1,3))):
       v={}
       for j in groups:m.add(v,S[I[j]][A[h]],Q(C[h][j]))
       U.append(dict(I=I,h=A[h],v=dict(m.ray(v)),which='AB'[h]))
 return U
def quot(S,h,v):
 i=min(v)
 H=[]
 for A in S:
    W=[V.copy()for V in A];m.add(W[h],v,-W[h].get(i,0)/v[i])
    if W[h]:H.append(W)
 return H
def pack(S):return [[[[j,str(a)]for j,a in W.items()]for W in X]for X in S]
def balanced(key):
 return sum(len(x)for U in key for x in U)
def groups(S):
 F=co.defaultdict(list)
 for i,X in enumerate(S):
    for h,V in enumerate(X):F[h,m.ray(V)].append(i)
 return [(h,i,j)for (h,k),I in F.items()for i,j in it.permutations(I,2)]
def score(S):
 G=groups(S);U={tuple(sorted((i,j)))for h,i,j in G}
 return len(S),-len(U),sum(len(V)for W in S for V in W)
def run():
 files=['FMM-A1457-full-r153-core-variant-0.json','FMM-A1538-inner-sequential-v2-2-r153.json','FMM-A1538-inner-sequential-v2-3-r153.json','FMM-A1542-isolated-expansion-0-r153.json','FMM-A1467-exact-seed-1-line-0-endpoint-1-rank-153.json','FMM-A1469-boundary-seed-3-point-2-rank-153.json','FMM-A1469-boundary-seed-4-point-1-rank-153.json','FMM-A1490-common-wire-direct-c4-r153-0.json']
 O=[read(f)[1][132:]for f in files];target=tensor(O[0])
 O=[(f,X)for f,X in zip(files,O)if tensor(X)==target]
 print('verified stock seed count',len(O),flush=True)
 timer=time.monotonic();rng=random.Random(1714);R=[]
 for job in rays():
    h,v=job['h'],job['v'];N=[]
    Y=tensor(quot(O[0][1],h,v));seen=set();found=[];T=co.Counter()
    def register(S,src,why):
       S=canon(S);J=factor_key(S)
       if J in seen:return
       seen.add(J)
       if len(S)<=19:
          assert tensor(S)==Y
          fn=f'FMM-A1714-quotient19-job{len(R)}-seed{len(found)}.json'
          with Path(fn).open('x')as file:json.dump(dict(job={**job,'v':list((j,str(z))for j,z in v.items())},source=src,history=why,formula=pack(S)),file,indent=2)
          found.append(fn)
       return score(S),S,src,why
    for f,X in O:
       S=shorten(quot(X,h,v));assert tensor(S)==Y
       q=register(S,f,[])
       if q:N.append(q)
    print(job['I'],job['which'],'initial',[[len(S),-sc[1]]for sc,S,_,_ in N],flush=True)
    for dep in range(3):
       P=[]
       for sc,S,src,history in N:
          if found or time.monotonic()-timer>110:break
          L=groups(S);rng.shuffle(L)
          banks=[m.paired(S,g)for g in range(3)]
          for g,i,j in L:
             rd,gen=find_parameters(S,g,i,j,banks)
             T['tested_flips']+=1
             if rd:T['exact_rank_drop']+=len(rd)
             con=contact_parameters(S,g,i,j)
             for u in set(con)|set(rd)|{Q(1),Q(-1)}:
                if max(abs(u.numerator),u.denominator)>16 and u not in rd:continue
                V=[X for k,X in enumerate(S)if k not in (i,j)]+list(flip(S[i],S[j],g,u))
                V=[W for W in V if all(W)]
                if u in rd:V=shorten(V)
                q=register(V,src,[*history,[i,j,g,str(u)]])
                if q:P.append(q)
       P.sort(key=lambda t:t[0])
       N=P[:3];T['unique_states']+=len(P)
       if found or not N or time.monotonic()-timer>110:break
    print(job['I'],job['which'],dict(T),'found',found,flush=True)
    R.append(dict(job={**job,'v':list((j,str(z))for j,z in v.items())},tested=dict(T),hits=found))
 with Path('FMM-A1714-targeted-shared-ray-quotient-rank19-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':run()

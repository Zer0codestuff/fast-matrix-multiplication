"""A1955. Finite, constructive shortlist from exact four-anchor quotient profiles."""
import collections as co,functools as ft,itertools as it,json
from pathlib import Path
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1237_portal_native_shears import add
from fmm_a1765_paired_interface_exposure_oracle import inter
from fmm_a1814_triple_anchor_localization import direct_groups

def combine(V,w):
 R={}
 for i,c in w.items():add(R,V[i],c)
 return R

def charge(A,B,C,AV,BV):
 # First A-quotient removes dim A/(A_core), leaving A' with restrictions A'|K=A|K.
 pa,K=dependencies(AV);s=len(pa);t=0
 # If C_i independent, exact attainable minimum rank of residual exterior B.
 if len(pivots(C))==len(C):
    EW=[(q,combine(A,q))for q in K]
    tfull=len(pivots(v for q,v in EW))
    choices=[]
    for z in range(len(A)+1):
      for U in it.combinations(range(len(A)),z):
       Kp=dependencies([{i:q.get(j,0)for i,j in enumerate(U)if q.get(j,0)}for q,v in EW])[1]
       if any(combine([v for q,v in EW],w)for w in Kp):continue
       choices.append((len(pivots(BV[i]for i in U)),U))
    t,U=min(choices)
    return [s,t],[*U],tfull
 # General C: rank≥1 whenever the mandatory A residue cannot factor within
 # the kernel of all projected opposite anchor products BV_i⊗C_i.
 from fmm_a1277_exact_pole_lines_rankdrop_and_contact import outer
 D=[outer(v,c) for v,c in zip(BV,C)];L=dependencies(D)[1]
 R=[{j:sum(q.get(i,0)*c for i,c in n.items())for j,q in enumerate(K)}for n in L]
 # dual annihilator of the restriction image N -> K*: represent by row matrix
 Z=dependencies([{j:r.get(i,0)for j,r in enumerate(R)if r.get(i,0)}for i in range(len(K))])[1]
 t=int(any(combine(A,combine(K,z))for z in Z))
 return [s,t],None,len(pivots(combine(A,q)for q in K))

def main():
 S,I,E,V=frame()
 H=json.loads(Path('FMM-A1724-six-parameter-shared-contact-family-result.json').read_text())['hits']
 grp=[[i for j in (d,d+3)for i in H[j]]for d in range(3)]
 P=[pivots(S[i][h]for i in I)for h in range(3)]
 G=[[pivots(S[i][h]for i in J)for J in grp]for h in range(3)]
 from fmm_a1703_outer_anchor_clean_pin_walk import run as fallback
 J0=json.loads(Path('FMM-A1954-four-anchor-frontier-result.json').read_text())['stops']
 exact_pairs={tuple(x['I'])for x in json.load(open('FMM-A1777-simultaneous-multi-pin-lift-result.json'))[0]['cases'] if x['winner']}
 known=exact_pairs|{tuple(j['I'])for j in J0['3']}
 # Six other terminal pairs remain 11–12 on their affected host.
 O=[];stats=co.Counter()
 def coloop_walk(J):
    @ft.lru_cache(maxsize=None)
    def walk(T,K):
       if not T:return ()
       X=[pivots(residue(S[i][h],P[h])for i in K[h])for h in range(3)]
       Y=[pivots(S[i][h]for i in K[h])for h in range(3)]
       V=[{i:residue(residue(S[i][h],P[h]),X[h])for i in T}for h in range(3)]
       if not all(residue(S[i][h],Y[h])for i in T for h in range(3)):return None
       for i in T:
          U=tuple(j for j in T if j!=i)
          for h in range(3):
             if not residue(V[h][i],pivots(V[h][x]for x in U)):continue
             for g in range(3):
                if g==h or not V[g][i]:continue
                L=list(K);L[g]=tuple(sorted((*K[g],i)));L=tuple(L)
                Z=walk(U,L)
                if Z is not None:return ((i,h,g),*Z)
       for k in range(3,0,-1):
        if len(T)!=k or len(T)>=4:continue
        if not (len(T)==1 or T in known):continue
        # The whole physical residual subtotal must remain isomorphic,
        # not just the old core, to use known small-stop results.
        if all(len(pivots([*P[h].values(),*(S[i][h]for i in T),*Y[h].values()]))==
               len(pivots([*P[h].values(),*(S[i][h]for i in T)]))+len(Y[h])for h in range(3)):
            return (('known',*T),)
       return None
    return walk(tuple(J),((),(),()))
 for x in J0['4']:
  J=x['I'];walk=coloop_walk(J)
  if walk:
    O.append(dict(I=J,walk=walk));stats['pure path']+=1;continue
  components=direct_groups(S,[*grp,*([i]for i in J)])
  if all(sum(i in C for i in J)<4 for C in components):
    tag='separated';stats[tag]+=1
  else:tag='joint';stats[tag]+=1
  F=[[S[i][h]for i in J]for h in range(3)];R=[[residue(v,P[h])for v in F[h]]for h in range(3)]
  charts=[]
  for c in range(3):
   _,K=dependencies(R[c])
   D=list(pivots(combine(F[c],k)for k in K).values())
   L=[len(D)-len(pivots(residue(d,g)for d in D))for g in G[c]]
   record={}
   for a,b in [((c+1)%3,(c+2)%3),((c+2)%3,(c+1)%3)]:
     ch,selector,defect=charge(F[a],F[b],F[c],R[a],R[b])
     record[f'{a}{b}']=dict(guarantee=ch,floor_support=selector,forced_A_relation_width=defect)
   charts.append(dict(C=c,lost_dim=len(D),native_C_width=len(pivots(F[c])),C_lost_by_host=L,charges=record,
                      C_lost=[[[i,str(v)]for i,v in sorted(d.items())]for d in D]))
  O.append(dict(I=J,case=tag,components=components,charts=charts))
 print(dict(stats),flush=True)
 M=co.Counter()
 for u in O:
  if 'charts'not in u:continue
  a=max(sum(d['guarantee'])-w['lost_dim']for w in u['charts']for d in w['charges'].values())
  b=max(sum(d['guarantee'])for w in u['charts']for d in w['charges'].values())
  M[(u['case'],a,b)]+=1
 print(sorted(M.items()),flush=True)
 with Path('FMM-A1958-corrected-four-anchor-quotient-pressure-result.json').open('x')as file:
  json.dump(dict(stats=stats,by_net=[[*w,z]for w,z in sorted(M.items())],data=O),file,indent=2)
if __name__=='__main__':main()

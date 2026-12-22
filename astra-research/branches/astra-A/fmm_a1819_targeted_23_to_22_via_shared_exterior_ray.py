"""Directed physical plus using a literal far component port, not blind trial."""
from pathlib import Path
import itertools as it,json,time,collections as co,random
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read,find_parameters,contact_parameters
from fmm_a1371_realize_connected_contact_cascade import flip,plus
from fmm_a1373_bridge_local_flip_beam import factor_key
from fmm_a1245_portal_jet_rank_cleanup import tensor,shorten,canon
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1724_six_parameter_shared_contact_family import make,eval as make_eval
from fmm_a1765_paired_interface_exposure_oracle import find
def search(R,n,target,limit,seed):
 rng=random.Random(seed);seen=set();C=co.Counter();best=n
 for depth in range(7):
    N=[]
    for S,path in R:
       if time.monotonic()>limit:break
       G=co.defaultdict(list)
       for k,W in enumerate(S):
          for h,U in enumerate(W):G[h,m.ray(U)].append(k)
       Q0=[(h,i,j)for (h,k),L in G.items()for i,j in it.permutations(L,2)];rng.shuffle(Q0)
       hot=set(range(len(S)))
       F,p=find(S,hot,limit);C.update(p)
       if F:
          W0,z=F;W0=shorten(W0);assert tensor(W0)==target
          C['interface_merge']+=1
          if len(W0)<n:return W0,[*path,z],C
          N.append((len(W0),-1,W0,[*path,z]))
       banks=[m.paired(S,h)for h in range(3)]
       for h,i,j in Q0[:24]:
          if time.monotonic()>limit:break
          D,U=find_parameters(S,h,i,j,banks);R0=contact_parameters(S,h,i,j)
          C['pencils']+=1
          params=list(set(D)|set(R0)|{Q(1),Q(-1)});rng.shuffle(params)
          for p in sorted(params,key=lambda a:(-(a in D),-len(R0.get(a,()))))[:5]:
             X,Y=flip(S[i],S[j],h,p)
             A=[X if k==i else Y if k==j else Z for k,Z in enumerate(S)]
             A=shorten([Z for Z in A if all(Z)])
             key=factor_key(A)
             if key in seen:continue
             C['states']+=1;seen.add(key)
             H=[*path,dict(flip=[h,i,j,str(p)],count=len(A),choices=len(R0.get(p,())))]
             if len(A)<n:
                assert tensor(A)==target
                return A,H,C
             N.append((len(A),-len(R0.get(p,())),A,H))
    if not N:break
    N.sort(key=lambda t:t[:2]);R=[q[2:]for q in N[:8]]
    print('depth',depth,'states',len(N),'width',min(x[0]for x in N),'states',dict(C),flush=True)
 return None,[],C
def start(data,S,G,H):
 i,j,k=data['E'];I=data['groups'][0];old=[i for i in I if i not in (i,j,k)] # replaced below; avoid variable shadowing
 ext={i,j,k};old=[p for p in I if p not in ext]
 R=[[list(pivots(S[x][h]for x in Z).values())for h in range(3)]for Z in G if set(Z).issubset(old)]
 QQ=[Z for Z in G if set(Z).issubset(old)]
 O=[pivots(S[x][h]for x in old)for h in range(3)]
 h=next(h for h in range(3)if not residue(S[i][h],O[h])and not residue(S[k][h],O[h]))
 P=coordinate_target([*R[0][h],*R[1][h]],S[i][h]);u=0 if all(a<len(R[0][h])for a in P)else 1
 v=1-u;B=coordinate_target([*R[0][h],*R[1][h]],S[k][h]);F={}
 for a,b in B.items():
    g=0 if a<len(R[0][h])else 1;l=a if g==0 else a-len(R[0][h])
    if g==v:m.add(F,R[g][h][l],b)
 far=next(t for t in QQ[v]if m.ray(S[t][h])==m.ray(F))
 param=next(g['j']for g in H if far in g['I'])
 samples=[]
 for v in (0,1,-2,2):
    T=[Q(v)]*6;T[param]=Q(0);T[(param+3)%6]=Q(0);X=make_eval(S,H,T)
    assert m.ray(X[far][h])==m.ray(F)
    q0=min(F);d=F[q0]/X[far][h][q0]
    for b in (Q(1),Q(-1),Q(2),Q(1,2),Q(-2)):
       try:P=plus(X[k],X[far],h,Q(1),d,Q(1),b)
       except AssertionError:continue
       Z=[X[t]for t in I if t not in (k,far)]+list(P);assert tensor(Z)==tensor([S[t]for t in I])
       samples.append((Z,[dict(ext=k,far=far,h=h,c=str(b),transfer=list(map(str,T)))]))
 return samples
def main():
 E=json.loads(Path('FMM-A1814-triple-anchor-localization-result.json').read_text())
 X=[e for e in E if tuple(map(len,e['groups']))==(23,10)]
 S,H=make();G=[[i for j in (d,d+3)for i in H[j]['I']]for d in []] # explicit below
 G=[list(H[j]['I'])+list(H[j+3]['I'])for j in range(3)]
 O=[];t0=time.monotonic()
 for q in (0,3):
    data=X[q];I=data['groups'][0];F=[S[i]for i in I];T=tensor(F)
    samples=start(data,S,G,H)
    W,path,C=search(samples,23,T,min(time.monotonic()+44,t0+94),1819+q)
    print(data['E'],len(samples),W is not None,dict(C),flush=True)
    O.append(dict(E=data['E'],I=I,starts=len(samples),tally=C,winning=path))
    if W is not None:
       V=[F for i,F in enumerate(S)if i not in I]+W
       assert m.brent(V)==36**3 and tensor(V)==tensor(S)and len(V)<=152
       m.dump_tape(f'FMM-A1819-verified-{len(V)}-product-six-square.json',V,dict(E=data['E'],path=path));break
 with Path('FMM-A1819-targeted-23-to-22-via-shared-exterior-ray-result.json').open('x')as file:json.dump(O,file,indent=2)
if __name__=='__main__':main()

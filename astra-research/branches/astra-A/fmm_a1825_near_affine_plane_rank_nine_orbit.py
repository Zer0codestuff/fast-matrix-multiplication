"""Look for exact rank9 on the only possible affine Koszul rank-drop planes."""
from pathlib import Path
import itertools as it,time,json,collections as co,random
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1823_affine_near_block_koszul_robustness import decode
from fmm_a1245_portal_jet_rank_cleanup import tensor,shorten,canon
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1445_exact_finite_flip_breakpoints import find_parameters,contact_parameters
from fmm_a1371_realize_connected_contact_cascade import flip
from fmm_a1373_bridge_local_flip_beam import factor_key
def search(F,limit,r):
 X=tensor(F);U=shorten(F);S=[(U,[])];seen=set();C=co.Counter()
 if len(U)<=9:return U,[],C
 for depth in range(3):
    R=[]
    for A,path in S:
       if time.monotonic()>limit:break
       G=co.defaultdict(list)
       for i,F in enumerate(A):
          for h,W in enumerate(F):G[h,m.ray(W)].append(i)
       V=[(h,i,j)for (h,k),L in G.items()for i,j in it.permutations(L,2)];r.shuffle(V)
       bank=[m.paired(A,h)for h in range(3)]
       for h,i,j in V[:18]:
          B,_=find_parameters(A,h,i,j,bank);K=contact_parameters(A,h,i,j);C['pencils']+=1
          for p in set(B)|set(K)|{Q(1),Q(-1)}:
             x,y=flip(A[i],A[j],h,p)
             U=shorten([x if k==i else y if k==j else F for k,F in enumerate(A)if all(x if k==i else y if k==j else F)])
             code=factor_key(U)
             if code in seen:continue
             seen.add(code);C['states']+=1
             W=[*path,[h,i,j,str(p),len(U)]]
             if len(U)<=9:
                assert tensor(U)==X
                return U,W,C
             R.append((len(U),-len(K.get(p,())),U,W))
    if not R:break
    R.sort(key=lambda t:t[:2]);S=[t[2:]for t in R[:4]]
 return None,[],C
def absc(X,u,v):
 i=X['exterior'][0]
 if i in (6,7,8):return ((1 if i==6 else -1),u,v,0)
 return ((u if i==9 else -u),(-1 if i!=11 else 1),u,v)
def main():
 S,_,_,_=frame();E=json.loads(Path('FMM-A1820-triple-anchor-exact-triangle-lift-result.json').read_text());rr=random.Random(1825);R=[];t0=time.monotonic()
 for X in E:
    I=X['near'];axis=X['axes'];aa,b=[decode(X[x])for x in ('a','near_b')]
    P=list(pivots(S[i][axis[2]]for i in I).values());assert len(P)==4
    F=[[S[i][h]for h in axis]for i in I]
    out=[];C=co.Counter()
    for i,(u,v)in enumerate(it.product(map(Q,(0,1,-1,2,-2,Q(1,2))),repeat=2)):
       z=absc(X,u,v);W={}
       for j,q in enumerate(z):m.add(W,P[j],Q(q))
       H=[*F,[aa,b,W]]
       J,path,B=search(H,min(t0+90,time.monotonic()+1.1),rr);C.update(B)
       if J is None:continue
       assert tensor(H)==tensor(J)
       data=dict(E=X['exterior'],v=[str(x)for x in z],count=len(J),path=path)
       m.dump_tape(f'FMM-A1825-near-rank9-E{X["exterior"][0]}-sample{i}.json',J,data.copy())
       out.append(data);print('RANK9',data,flush=True)
       if len(out)>=4:break
       if time.monotonic()>t0+90:break
    print(X['exterior'],'wins',len(out),'stats',dict(C),flush=True)
    R.append(dict(E=X['exterior'],wins=out,tally=C))
    if time.monotonic()>t0+90:break
 with Path('FMM-A1825-near-affine-plane-rank-nine-orbit-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()

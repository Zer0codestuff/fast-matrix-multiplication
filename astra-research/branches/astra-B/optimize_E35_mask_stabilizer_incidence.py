"""Certified mask-preserving elementary basis search, ranked by live prefix gate bound."""
from pathlib import Path
from itertools import product
from math import lcm
import json,sys,time
from sympy import Matrix,eye
import numpy as np
from compile_B_E35_column_aggregate_masked_cost import array
from compile_E35_odd_steiner import build_map,rebase,explicit_completion,drops
from compile_E35_punctured_band_cost import substitute
from complete_fmm_crop import rows
from evaluate_mod_fmm import live
from simplify_E35_mask_stabilizer_flags import chains,replay_masks,gauge_stats
KEYS=('short_basis_G0','inner_basis_G1','long_basis_G2')

def ints(M):
 d=lcm(*(int(s.q)for s in M)); return np.array([[int(v*d)for v in R]for R in M.tolist()],dtype=np.int64),d

def cost(A,B,M,L,ld,rd):
 an=(A!=0).astype(np.int64);bn=(B!=0).astype(np.int64)
 a0=(np.abs(A)>0)&(np.abs(A)!=ld);b0=(np.abs(B)>0)&(np.abs(B)!=rd)
 # All cost estimates count independently each nontrivial scalar site; no CSE.
 ap=an@M;apn=(ap>0).astype(np.int64)
 ac=(L@bn>0)&(ap>0)
 left=np.sum((np.maximum(ap-1,0)+a0@M)[ac])+np.sum((np.maximum(apn@bn.T-1,0)+apn@b0.T)[L])
 bp=M@bn.T;bpn=(bp>0).astype(np.int64)
 bc=(an.T@L>0)&(bp>0)
 right=np.sum((np.maximum(bp-1,0)+M@b0.T)[bc])+np.sum((np.maximum(an@bpn-1,0)+a0@bpn)[L])
 # Conservative nonunit estimate for flat mode; exact compilers split or reuse these.
 flat=np.sum((np.maximum(ap@bn.T-1,0)+a0@M@bn.T+an@M@b0.T)[L])
 return tuple(map(int,(flat,left,right)))

def search(cert,agg):
 t0=time.monotonic();f=Path(cert);J=json.loads(f.read_text());S=tuple(J['shape']);d=S[0]//2;n=2*d+1;assert S==(n-1,n,n)
 G0=[Matrix(J[t])if t in J else eye(S[i])for i,t in enumerate(KEYS)]
 MH=[set(divmod(x,S[(i+1)%3])for x in J.get(k+'_holes',[]))for i,k in enumerate('ABC')]
 M=[np.array([[int((i,j)not in MH[k])for j in range(S[(k+1)%3])]for i in range(S[k])],dtype=np.int64)for k in range(3)]
 P,Q=rebase(n);Fill,S0=explicit_completion(n,(0,));assert tuple(S0)==S
 dead=drops(d,(0,),True);N=J['source_rank'];raw=[];forms=[]
 for k in range(3):
    i=(k+1)%3;A=G0[k];B=G0[i].inv().T
    reach=[]
    for fused in (False,True):
        T,O=build_map(n,k,S0,Fill,P,Q,True,True,dead,tuned=True,fused=fused,column_aggregates=agg)
        assert len(O)==N
        aa=array(A.tolist());bb=array(B.tolist())
        coord=[tuple((x*S[i]+y,u*v)for x,u in a for y,v in b if M[k][x,y])for a,b in product(aa,bb)]
        U,O1=substitute(T,O,S[k]*S[i],coord);F=rows(U);kept=[bool(F(j))if j else False for j in O1]
        reach.append((T,O,kept))
    assert reach[0][2]==reach[1][2]
    raw.append(reach)
 keep=[i for i in range(N)if all(c[0][2][i]for c in raw)]
 for k,P0 in enumerate(raw):
    L=[]
    for T,O,active in P0:
        q=live(T,[O[i]for i in keep])[0]
        L.append(np.array([1+i in q for i in range(T.n)],dtype=np.bool_).reshape(S[k],S[(k+1)%3]))
    forms.append(L)
  # Strict product order transposition is encoded by the second implication.
 pairs=[]
 for k,nk in enumerate(S):
    r=(k+1)%3;l=(k+2)%3;out=chains(nk,S[r],MH[k],True);inc=chains(S[l],nk,MH[l],False)
    pairs.append([(p,q)for p in range(nk)for q in range(nk)if p!=q and all(q not in F or p in F for F in inc)and all(p not in F or q in F for F in out)])
 T0=[ints(U)for U in G0];U0=[ints(U.inv())for U in G0]
 GD=[x[1]for x in T0];HD=[x[1]for x in U0];G=[x[0]for x in T0];H=[x[0]for x in U0]
 def phase(k):
    j=(k+1)%3
    return tuple(cost(G[k],H[j].T,M[k],L,GD[k],HD[j])for L in forms[k])
 def support(k):
    return int(np.count_nonzero(G[k])+np.count_nonzero(H[k]))
 def val(L):return sum(min(min(x)for x in r)for r in L)
 L0=[phase(i)for i in range(3)];bench=val(L0);bench0=bench;Sp=[support(i)for i in range(3)];moves=[];hist=[]
 for t in range(30):
    best=(bench,sum(Sp));arg=None
    for k in range(3):
        h=(k+2)%3
        for p,q in pairs[k]:
            g=G[k][:,q].copy();j=H[k][p,:].copy()
            for v in (-2,-1,1,2):
                G[k][:,q]=g+v*G[k][:,p];H[k][p,:]=j-v*H[k][q,:]
                Pp,Ph=phase(k),phase(h);cp=support(k)
                obj=(bench-val((L0[k],L0[h]))+val((Pp,Ph)),sum(Sp)-Sp[k]+cp)
                if obj<best:
                    best=obj;arg=k,p,q,v,Pp,Ph,cp
            G[k][:,q]=g;H[k][p,:]=j
    if arg is None:break
    k,p,q,v,Pp,Ph,cp=arg;h=(k+2)%3
    G[k][:,q]+=v*G[k][:,p];H[k][p,:]-=v*H[k][q,:]
    L0[k]=Pp;L0[h]=Ph;Sp[k]=cp;bench=best[0];moves.append((k,p,q,v));hist.append(best)
 G1=[Matrix(z.tolist())/g for z,g in zip(G,GD,strict=True)]
 assert all(X*Matrix(Y.tolist())/h==eye(X.rows)for X,Y,h in zip(G1,H,HD,strict=True))
 checks=replay_masks(G0,G1,MH);B0=bench0
 K=dict(J,mask_subspace_exact_checks=checks,mask_stabilizer_base=f.name,mask_stabilizer_elementary_shears=moves)
 for k,X in zip(KEYS,G1,strict=True):K[k]=[[str(v)for v in a]for a in X.tolist()]
 root=f.name.removesuffix('-certificate.json');dst=f.with_name(root+'-incidence-certificate.json');dst.write_text(json.dumps(K,indent=2)+'\n')
 A=dict(source=f.name,certificate=dst.name,shape=S,rank=len(keep),pairs=[len(P)for P in pairs],elementary_shears=moves,history=hist,masked_image_checks=checks,prefix_prior=B0,prefix_new=bench,original_gauge=[gauge_stats(X)for X in G0],new_gauge=[gauge_stats(X)for X in G1],seconds=time.monotonic()-t0,scope='independent scalar upper proxy for live prefix with left/right and flat choices, no CSE; separate exact full compiler needed')
 f.with_name(root+'-incidence-scout.json').write_text(json.dumps(A,indent=2)+'\n');print(A,flush=True)
if __name__=='__main__':search(sys.argv[1],{int(k):tuple(map(int,v.split(',')))for a in sys.argv[2].split(';') if a for k,v in [a.split(':')]})

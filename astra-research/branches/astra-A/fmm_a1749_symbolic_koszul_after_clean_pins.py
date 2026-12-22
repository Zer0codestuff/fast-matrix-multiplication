"""Look for a nuisance-invariant Koszul minor on the smallest remaining literal cores."""
from pathlib import Path
import itertools as it,json,time,random,math
import sympy as sp
from flint import fmpq as Q,fmpq_mat as M
from fmm_a1748_small_core_affine_schur_probes import forms,probe,clean
from fmm_a1747_small_core_pin_routes import cv,fq
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact
def convert(A,d):
 return {t:z for t in it.product(*(range(v)for v in d))if (z:=A[t[0],d[2]*t[1]+t[2]])}
def build(T,d,h,F):
 a,b=(h+1)%3,(h+2)%3;n=len(F)
 assert n==3
 L=[sp.zeros(d[b],d[a])for _ in F]
 for (i,j,k),v in T.items():
    t=(i,j,k)
    for r,w in enumerate(F):
       if w[t[h]]:L[r][t[b],t[a]]+=w[t[h]]*v
 Z=sp.zeros(d[b],d[a]);A,B,C=L
 return sp.BlockMatrix([[B,-A,Z],[C,Z,-A],[Z,C,-B]]).as_explicit()
def elim(X,r):
 A=[list(v)for v in X.tolist()];U=list(range(X.rows));V=list(range(X.cols));proof=[]
 for t in range(r):
    opts=[(i,j)for i,j in it.product(range(t,X.rows),range(t,X.cols))if A[i][j]and not A[i][j].free_symbols]
    if not opts:return None
    r0={i:sum(bool(u)for u in A[i][t:])for i in range(t,X.rows)};c0={j:sum(bool(A[i][j])for i in range(t,X.rows))for j in range(t,X.cols)}
    i,j=min(opts,key=lambda k:(r0[k[0]]*c0[k[1]],r0[k[0]]+c0[k[1]],int(abs(A[k[0]][k[1]])!=1)))
    A[t],A[i]=A[i],A[t];U[t],U[i]=U[i],U[t]
    for row in A:row[t],row[j]=row[j],row[t]
    V[t],V[j]=V[j],V[t];x=A[t][t];proof.append(str(x))
    for k in range(t+1,X.rows):
       if not A[k][t]:continue
       v=A[k][t]/x;A[k][t]=0
       for l in range(t+1,X.cols):
          if A[t][l]:A[k][l]=(A[k][l]-v*A[t][l]).expand()
 return dict(rows=U[:r],cols=V[:r],pivots=proof)
def main():
 t0=time.monotonic();rr=random.Random(1749)
 P=json.loads(Path('FMM-A1746-new-small-core-rankone-pin-catalogue-result.json').read_text())
 D=json.loads(Path('FMM-A1747-small-core-pin-routes-result.json').read_text())
 _,S=read('FMM-A1725-six-reciprocal-contacts-t1-r153.json')
 H=[]
 for g,v in zip(P,D):
    assert g['I']==v['I'];I=g['I'];T,d=compact(tensor([S[i]for i in I]))
    D0=[dict(h=p['h'],f=cv(p['f']),paired=[cv(u)if u is not None else None for u in p['paired']])for p in g['pins']]
    R=[];found=False
    for z in v['tests'][:2]:
       L=[D0[i]for i in z['pins']];r=2*z['k']+1;E,B,X,dh,vs=forms(T,d,L,None)
       c,eq,meta=probe(E,B,X,z['k'])
       if c:raise RuntimeError('report Schur result instead')
       G=clean(eq,vs)
       if G['status']=='contradiction':raise RuntimeError('report Schur result instead')
       Y=B[0].subs(G['sub'],simultaneous=True);T0=convert(Y,dh);T1={j:v.subs(dict.fromkeys(G['variables'],0))for j,v in T0.items()}
       count=0;hit=None
       for h in range(3):
          C=[list(U)for U in it.combinations(range(dh[h]),3)];rr.shuffle(C)
          L=[[list(x)for x in sp.eye(dh[h])[U,:].tolist()]for U in C[:24]]
          L.extend([[[rr.randint(-1,1)for _ in range(dh[h])]for _ in range(3)]for _ in range(10)])
          for W in L:
             if fq(build(T1,dh,h,W)).rank()<r:continue
             count+=1;G0=elim(build(T0,dh,h,W),r)
             if G0:
                hit=dict(h=h,projection=[[int(x)for x in a]for a in W],per_term=2,**G0);found=True;break
          if found:break
       R.append(dict(pins=z['pins'],k=z['k'],attempts=count,hit=hit))
       if found:break
    print(I,'found',found, R if found else [u['attempts']for u in R],'sec',round(time.monotonic()-t0,1),flush=True)
    H.append(dict(I=I,closed=found,tests=R))
    if time.monotonic()-t0>93:break
 with Path('FMM-A1749-symbolic-koszul-after-clean-pins-result.json').open('x')as file:json.dump(H,file,indent=2)
if __name__=='__main__':main()

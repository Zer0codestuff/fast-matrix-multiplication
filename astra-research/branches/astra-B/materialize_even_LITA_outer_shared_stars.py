"""Exact masked leaf along an actual two-level outer Strassen/Winograd stencil."""
from pathlib import Path
from itertools import product
import sys,json,time,hashlib
from sympy import Matrix
from E35_even_gauge_control_materialize import basis,transfer
from E35_three_defect_triple_star_masks import archival
from materialize_even_LITA_star_masks import chart
from E35_even_star_tradeoff import candidates,geometry
from scout_even_LITA_shared_star_outer import rank_even
from scout_even_LITA_shared_star_outer import RULES,winograd_certificate,support
from compile_E35_odd_steiner import construct


def run(shape,path,capfile,pref=False,trade=False):
 J=next(x for x in json.loads(Path(capfile).read_text())['results']if x['shape']==list(shape));W=J['widths'];Q=tuple(map(len,W))
 if J['outer'] in ('Strassen','Winograd'):
    T=RULES if J['outer']=='Strassen'else winograd_certificate()['outer_signs'];T=tuple((a,b,(c[0],c[2],c[1],c[3]))for a,b,c in T)
 else:
    from fractions import Fraction as F
    from scout_E35_one_defect_outer_frontier import ROOT,read,check
    R=next(G for G in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if G.get('file')==J['outer']);T=tuple(tuple(tuple(F(str(v))for v in R)for R in V)for V in read(Q,R));check(T,Q)
 C=support(T,Q);t0=time.monotonic();chosen=next((int(x.split('=')[1])for x in sys.argv if x.startswith('--slot=')),None)
 for slot,Z in J['repairs']:
    if chosen is not None and slot!=chosen:continue
    n=Z['leaf'][0];d=n//2;assert Z['leaf']==[n]*3
    kk=[0]*3;ww=[0]*3
    for p,k,w,v in Z['masks']:kk[p]=k;ww[p]=w
    bands=[set(range(max((z for z in W[i]if z<n),default=0),n))for i in range(3)];plans=[]
    if trade:
        for i,(k,w)in enumerate(zip(kk,ww,strict=True)):
            V=[z for z in candidates(d,k,w)if z[2]!='zero-sum' or kk[(i+1)%3]<d];plans.append(V[0])
        P=[geometry(d,k,w,v)for k,w,v in zip(kk,ww,plans,strict=True)];bound=min(Z['rank'],rank_even(n)-sum(v[0]for v in plans))
    else:P=[chart(d,k,w)for k,w in zip(kk,ww,strict=True)];bound=Z['rank']
    R=[];H=[];G=[]
    for i in range(3):
        q=(P[i][0]*P[i-1][1].T).rank();r=set(sorted(bands[i])[:kk[i]]);c=set(sorted(r)[:q])|set(sorted(bands[i]-r)[:ww[i-1]-q]);assert len(r)==kk[i]and len(c)==ww[i-1]and len(r&c)==q,(i,r,c,bands[i]);R.append(r);H.append(c)
        G.append(basis(P[i][0],P[i-1][1],r,c,Matrix(construct.basis(d)[0].tolist())if pref else None))
    M=[{a*n+b for a,b in product(R[i],H[(i+1)%3])}for i in range(3)];
    for i,G0 in enumerate(C[slot]):
        j=(i+1)%3
        assert all(not any(a//n<W[i][r]and a%n<W[j][s]for r,s in G0)for a in M[i])
    print('gauge and routing guard complete',n,slot,bound,plans,flush=True)
    D,U=transfer(Path(path),G,M);assert D['rank']<=bound,(D,Z,bound);S='x'.join(map(str,[n]*3))+f'_m{D["rank"]}_Q_B-EVEN-LITA-OUTER-{Path(J["outer"]).stem[-22:]}-{shape[0]}x{shape[1]}x{shape[2]}-slot{slot}';print('exact rational projection ready',D,flush=True)
    Q=archival(n,U,S,M);D.update(shape=[n]*3,physical=Q,sha256_uncompressed=Q['sha256_uncompressed'],verification=Q['verification'],widths=ww,stars=kk,guaranteed=bound,tradeoff_plans=plans,outer_shape=shape,outer_slot=slot,A_holes=sorted(M[0]),B_holes=sorted(M[1]),C_holes=sorted(M[2]),gauge=[[[str(t)for t in V]for V in W.tolist()]for W in G],seconds=time.monotonic()-t0);Path(S+'-certificate.json').write_text(json.dumps(D,indent=2)+'\n');print({k:v for k,v in D.items()if k not in ('A_holes','B_holes','C_holes','gauge')},flush=True)
if __name__=='__main__':run(tuple(map(int,sys.argv[1:4])),sys.argv[4],sys.argv[5],'--adapt-free' in sys.argv,'--tradeoff' in sys.argv)

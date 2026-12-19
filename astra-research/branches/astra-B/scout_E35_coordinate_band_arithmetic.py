"""Enumerate coordinate-realized d*w cohorts and exact structured DAG counts."""
from pathlib import Path
from itertools import combinations
from collections import defaultdict
import gzip,sys,json,time
from install_E51_column_aggregate import load,read
from scout_band_hole_rankone import factor
from evaluate_mod_fmm import live
from compile_E35_punctured_band_cost import substitute
from compile_E35_odd_steiner import build_map,rebase,explicit_completion,drops
HERE=Path(__file__).resolve().parent

def run(name,width):
    t0=time.monotonic();pa=Path(name)
    with gzip.open(pa,'rt')as f:S,r=load(f);U=tuple(read(l)for l in f)
    d=S[0]//2;n=2*d+1;assert S==(2*d,2*d,n)
    A=json.loads(pa.with_name(pa.name.removesuffix('.txt.gz')+'-tags.json').read_text())
    K=defaultdict(list)
    for i,(tag,ij,slot)in enumerate(A):
        if tag!='column' or not ((slot==1 and ij[0]<d)or(slot==4 and ij[0]>0)):continue
        X,Y=factor(U[i][1][2],2*d);assert X==((2*d,1),);K[Y].append(i)
    V=tuple(sorted(K,key=lambda q:(len(q),q)));assert len(V)==2*d and all(len(K[v])==d for v in V)
    M=[sum(1<<j for j,z in v)for v in V]
    P,Q=rebase(n);Fill,S0=explicit_completion(n,(0,1));assert tuple(S0)==S
    dead=drops(d,(0,1),True)
    R=[build_map(n,k,S,Fill,P,Q,True,True,dead,tuned=True,fused=False)for k in range(3)]
    A0,O0=R[0];B0,P0=R[1];C0,Q0=R[2]
    assert len(O0)==len(P0)==len(Q0)==r
    I0=tuple((j,1)for j in range(C0.n));result=[];new=r-d*width
    for z in combinations(range(2*d),width):
        cut=sum(1<<j for j in z);ids=[j for j,v in enumerate(M)if cut&v==v]
        if len(ids)!=width:continue
        Gone={i for j in ids for i in K[V[j]]}
        Keep=[i for i in range(r)if i not in Gone];assert len(Keep)==new
        L0=live(A0,[O0[j]for j in Keep])[1];L1=live(B0,[P0[j]for j in Keep])[1]
        bad={4*d*d+j for j in z}
        L,C=substitute(C0,[Q0[j]for j in Keep],C0.n,tuple(()if j in bad else (x,)for j,x in enumerate(I0)))
        used,L2=live(L,C);adj=new-sum(0<i<=L.n for i in used)
        result.append(dict(coords=z,cohorts=ids,linear=sum(sum(H.values())for H in (L0,L1,L2))+adj,counts=[dict(H)for H in (L0,L1,L2)],transpose=adj))
    result.sort(key=lambda t:(t['linear'],t['coords']))
    O=dict(shape=S,width=width,d=d,rank=new,coordinate_subspaces=len(result),best=result[:30],last=result[-1],seconds=time.monotonic()-t0)
    (HERE/f'B-E35-STRONG-BAND-COORDINATE-ARITHMETIC-d{d}-w{width}.json').write_text(json.dumps(O,indent=2)+'\n')
    print({k:v if k!='best'else v[:4]for k,v in O.items()},flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]))

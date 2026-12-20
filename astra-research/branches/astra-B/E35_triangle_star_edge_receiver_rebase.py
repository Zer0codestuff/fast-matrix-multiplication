"""Remove duplicate face corrections on the two ordinary edge recipients."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
import gzip,json,sys,time
from install_E51_column_aggregate import load,read,normalize
from apply_E35_logical_potential_cover import add
from E35_odd_triangle_star_potential_materialize import verify

def run(cert):
    t0=time.monotonic();p=Path(cert);J=json.loads(p.read_bytes());src=Path(J['physical']['archive']);M=[J[v+'_holes']for v in 'ABC'];assert J['c_only']
    with gzip.open(src,'rt')as f:S,r=load(f);U=list(map(read,f));assert r==len(U)
    lineage=J['source_tags_and_A_C_scales'];assert len(lineage)==r
    I={(k,tuple(a),b):(position,F(c))for position,(_, (k,a,b), c) in enumerate(sorted(lineage))};stats=[];keep=list(U);dead=set()
    for h,k in product(J['cutset'],repeat=2):
        if h==k:continue
        L=I.get(('edge',(h,k),1));H=I.get(('edge',(h,k),6))
        if not L or not H:continue
        i,c=L;j,v=H;w,(A,B,C)=U[i];z,(D,E,F0)=U[j];assert C==F0
        # The same normalized C direction bears the two recipients.
        # Both coefficient-scaled B rows were incremented identically.
        R={h:x*c for h,x in A};add(R,dict(D),v)
        S0={h:x*z for h,x in E};add(S0,dict(B),-v*w/c)
        cr,Ar=normalize(R);cs,Bs=normalize(S0)
        if cr:keep[i]=(cr*w/c,(tuple(Ar),B,C))
        else:dead.add(i)
        if cs:keep[j]=(cs,(D,tuple(Bs),C))
        else:dead.add(j)
        stats.append(dict(arc=(h,k),old_B_nnz=(len(B),len(E)),new_B_nnz=(len(B),len(Bs)),old_A_nnz=(len(A),len(D)),new_A_nnz=(len(Ar),len(D))))
    V=[W for j,W in enumerate(keep)if j not in dead];rank=len(V)
    name=src.name.removesuffix('.txt.gz').replace(f'_m{r}_',f'_m{rank}_')+'-edge-receiver-rebase'
    R=verify(S,V,name,M);H=dict(shape=S,rank=rank,original=r,certificate=cert,physical=R,edge_changes=stats,seconds=time.monotonic()-t0,**{v+'_holes':J[v+'_holes']for v in 'ABC'})
    Path(name+'-certificate.json').write_text(json.dumps(H,indent=2)+'\n');print({k:v if k!='edge_changes' else {'count':len(v),'B_before_after':[sum(sum(V[key])for V in v)for key in ('old_B_nnz','new_B_nnz')],'A_before_after':[sum(sum(V[key])for V in v)for key in ('old_A_nnz','new_A_nnz')]}for k,v in H.items()if k not in ('A_holes','B_holes','C_holes')},flush=True)
if __name__=='__main__':run(sys.argv[1])

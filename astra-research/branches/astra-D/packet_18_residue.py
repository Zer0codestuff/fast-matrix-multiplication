"""Principal part after admitting the only B-contact packet, in saturated bases."""
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as Q
import contextlib,io,json,sys,math
from verify_tensor import read
from invariant_gauge import val3,norm
with contextlib.redirect_stdout(io.StringIO()):
 from packet_six_tangent_rank import flatten,echelon,span1
sys.path.insert(0,str(Path('../astra-A').resolve()))
from fmm_a26_integral_smith_basis import smith
F=Path('FMM-D13-313-35-dirty-scheme.json');dims,T,_,_,h=read(F)
T=[norm(f,w) for w,*f in T]
src=[65,117,147,306,287,270,71]
targets=[z['packet'] for w in json.load(open('packet_D13_span_wave_result.json'))['waves'] if w['wave'] in (4,5) for z in w['slack']]
ns=[dims[k]*dims[(k+1)%3] for k in range(3)]
out=[]
for ids in targets:
    R=[]
    for ax,n in enumerate(ns):
        V=[dict(T[j][1][ax]) for j in ids]
        s,B,C=smith([[v.get(i,0) for v in V] for i in range(n)])
        R.append([[s[i]*c[j] for i,c in enumerate(C)] for j in range(len(V))])
    d=[len(r[0]) for r in R]
    o={};nnz=0
    for z in product(*(range(k) for k in d)):
        v=sum(3*T[j][0]*R[0][i][z[0]]*R[1][i][z[1]]*R[2][i][z[2]] for i,j in enumerate(ids))
        assert v.denominator==1
        o[z]=int(v)%3;nnz+=bool(o[z])
    ft=[]
    for ax in range(3):
        F0=echelon(flatten(o,ax,d));x=len(F0);f=dict(rank=x,R=F0)
        if x<=8:
            y,z=span1(F0,d[(ax+1)%3],d[(ax+2)%3]);f.update(rank1_span=y,rank1_lines=z)
        ft.append(f)
    info=dict(ids=ids,dims=d,dirty=sum(val3(T[j][0])<0 for j in ids),L=ft,nnz=nnz)
    out.append(info)
    print({**info,'L':[{k:v for k,v in x.items() if k!='R'} for x in ft]},flush=True)
Path('packet_18_residue_result.json').write_text(json.dumps(dict(sha=h,rows=out),indent=2)+'\n')

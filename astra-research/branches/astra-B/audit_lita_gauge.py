"""Independently replay LITA traced gauges: no generator, NumPy, or search dependencies."""
from pathlib import Path
from fractions import Fraction as F
import csv,gzip,hashlib,json,sys
from collections import Counter
from scheme_source import by_file
root=Path(__file__).absolute().parents[3]
def sync(row,V):
 d={}
 for i,c in row:
    for j,k in V[i].items():d[j]=d.get(j,0)+c*k
 return {j:c for j,c in d.items() if c}

def row_cost(row,a,S):
 for i,c in row:
    if abs(c)!=1:S.add((i,abs(c)))
 return a+len(row)-1

def circuit(D,n):
 Z={i:{i:1} for i in range(n)};A=0;S=set()
 for i,(u,v,c,d) in enumerate(D['helpers'],n):
    row=[(u,c),(v,d)];Z[i]=sync(row,Z);A=row_cost(row,A,S)
 W=[]
 for row in D['final_rows']:
    assert row
    W.append(sync(row,Z));A=row_cost(row,A,S)
 R=[{k:s*c for k,c in W[j].items()} for j,s in D['aliases']]
 assert A==D['additions'] and len(S)==D['scalars'] and len(R)==D['source_outputs']
 return R,A,len(S)

def entry(D,n,E):
 if D['method']=='ratio':return circuit(E,n)
 assert D['method']=='forest'
 V,A,S=circuit(E['residual_circuit'],n);T={}
 for d,(j,p,s,score) in zip(V,E['forest_tree'],strict=True):
    if p<0:T[j]=d
    else:T[j]=sync([(0,1),(1,s)],[d,T[p]]);A+=1
 assert A==E['additions'] and S==E['scalars']
 return [{k:s*c for k,c in T[j].items()} for j,s in E['forest_aliases']],A,S

def check(fname):
 D=json.loads(Path(fname).read_text());m,n,p=D['format'];r=D['rank'];src=D['source']
 f,ref,alias=by_file(src)
 dig=hashlib.sha256(gzip.open(f,'rb').read()).hexdigest();assert dig==ref['sha256_uncompressed'] and r==int(ref['products'])
 data=gzip.open(f,'rt');assert data.readline().strip()==f'FMMQ1 {m} {n} {p} {r}'
 Fs=[[],[],[]];weights=[]
 for line in data:
    q=list(map(int,line.split()));weights.append(F(*q[:2]));at=2
    for rows in Fs:
        length=q[at];at+=1
        rows.append(dict(zip(q[at:at+2*length:2],q[at+1:at+2*length:2])))
        at+=2*length
    assert at==len(q)
 assert len(weights)==r
 choices=D['choices'];gauges=[];AA=0;SS=0
 for t,(X,n0,B,tag) in enumerate(zip(Fs,[m*n,n*p,p*m],D['slots'],choices,strict=True)):
    assert tag!='existing','This standalone certificate auditor expects a traced circuit for each slot'
    data=B['physical_entry_circuit'];E,A,S=entry(data,n0,data['data'])
    opts={x['tag']:x for x in B['gauge_options']};choice=opts[tag];U={i:F(x) for i,x in choice['gauges']}
    Z0=dict(zip(B['entry_node_ids'],E,strict=True));Z={};scale=set();cnt=0
    for i,rec in B['trace_nodes']:
        g=U[i];assert g>0
        if rec is None:
            Z[i]={j:g*c for j,c in Z0[i].items()}
            if g!=1:S+=1
        else:
            R=rec if isinstance(rec[0],list) else zip(rec[::2],rec[1::2]);row=[(a,F(c)*g/U[a]) for a,c in R]
            Z[i]=sync(row,Z);cnt=row_cost(row,cnt,scale)
    tsc=S+len(scale);A+=cnt+(r-n0 if t==2 else 0)
    assert A==choice['additions'] and tsc==choice['scalars']
    mag=list(map(F,B.get('output_magnitudes',['1']*r)));assert all(q>0 for q in mag)
    for i,s,f0,a in zip(B['normalized_output_ids'],B['outputs_signs'],X,mag,strict=True):
        assert Z[i]=={j:s*U[i]*a*c for j,c in f0.items()}
    G=[U[i]*a for i,a in zip(B['normalized_output_ids'],mag,strict=True)];assert G==list(map(F,choice['output_gauges']))
    gauges.append(G);AA+=A;SS+=tsc
 count=0
 for w,p0,p1,p2 in zip(weights,*gauges,strict=True):
    nw=w/(p0*p1*p2);count+=int(abs(nw)!=1)
    assert nw*p0*p1*p2==w
 assert count==D['adjusted_weight_count'] and AA+SS+count==D['best_linear_mix']
 print(f'{src}: {r} products; {AA} add/sub, {SS} trace scalings, {count} term scalings; total {AA+SS+count}. SHA and exact gauged forms check.')
if __name__=='__main__':check(sys.argv[1])

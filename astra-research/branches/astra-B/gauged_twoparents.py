"""Convert a certified two-parent circuit to arbitrary exact node gauges."""
from pathlib import Path
import sys,json
from rectangular_cse import load

def run(shape,prefix='SHIFT-'):
 f=Path(f'{prefix}TWO-PARENTS-{shape}.json');P=json.loads(f.read_text());B=json.loads(Path(P.get('forest_file',f'FOREST-{shape}-certificate.json')).read_text())
 D,r,Fs,w,file=load(shape);m,n,p=D;slots=[]
 for t,(X,n0,Y) in enumerate(zip(B['circuits'],(m*n,n*p,p*m),P['variants'])):
    assert X['orientation']=='direct'
    H=X['residual_circuit']['helpers'];ss=n0+len(H)
    W={i:None for i in range(n0)};out=[]
    for i,(u,v,c,d) in enumerate(H,n0):W[i]=[(u,c),(v,d)]
    for j,row in Y['recipes']:
        i=ss+j;W[i]=row
        assert all(k in W and k!=i for k,c in row)
    need={ss+j for j,s in X['forest_aliases']}
    for i,rec in reversed(W.items()):
        if i not in need or rec is None:continue
        need.update(k for k,c in rec)
    trace=[(i,r0) for i,r0 in W.items() if i in need]
    E=[i for i in range(n0) if i in need];A=sum(len(row)-1 for i,row in trace if row is not None)+(r-n0 if t==2 else 0)
    Si={(j,abs(c)) for i,row in trace if row is not None for j,c in row if abs(c)!=1};sc=len(Si)
    assert A==Y['additions'] and sc==Y['scalars']
    Z=[(ss+j,s) for j,s in X['forest_aliases']]
    data=dict(helpers=[],final_rows=[[(i,1)] for i in E],aliases=[(j,1) for j,i in enumerate(E)],additions=0,scalars=0,source_outputs=len(E))
    opt=dict(tag='raw',additions=A,scalars=sc,gauges=[(i,'1') for i,row in trace],output_gauges=['1']*len(Z))
    slots.append(dict(normalized_output_ids=[j for j,s in Z],outputs_signs=[s for j,s in Z],trace_nodes=trace,entry_node_ids=E,
                      physical_entry_circuit=dict(method='ratio',data=data),gauge_options=[opt]))
 c=sum(abs(x)!=1 for x in w);total=sum(x['gauge_options'][0]['additions']+x['gauge_options'][0]['scalars'] for x in slots)+c
 DD=dict(format=D,rank=r,source=file,choices=['raw']*3,best_linear_mix=total,adjusted_weight_count=c,slots=slots,original_certificate=f.name)
 Path(f'{prefix}DAG-GAUGE-{shape}.json').write_text(json.dumps(DD,separators=(',',':'))+'\n')
 print(file,total)
if __name__=='__main__':run(sys.argv[1],(sys.argv[2] if len(sys.argv)>2 else 'SHIFT-'))

"""Merge true proportional signals, absorbing output ratios at the bilinear layer."""
from collections import Counter,defaultdict
from fractions import Fraction as F
import json,sys,math
from pathlib import Path
from audit_rect_tools import synth_local
from rectangular_cse import load

def primitive(d):
 c=math.lcm(*(x.denominator for x in d.values()))
 word=tuple((j,int(x*c)) for j,x in sorted(d.items()));den=math.gcd(*(x for j,x in word))
 if word[0][1]<0:den=-den
 return tuple((j,x//den) for j,x in word),F(den,c)

def run(shape,prefix='SHIFT-DAG-GAUGE',style='proportional'):
 inp=Path(f'{prefix}-{shape}.json');A=json.loads(inp.read_text());dims,r,Fs,w0,src=load(shape)
 ops=0;all_mags=[]
 for t,X in enumerate(A['slots']):
    E=X['physical_entry_circuit']['data'];assert E['additions']==E['scalars']==0 and X['gauge_options'][0]['tag']=='raw'
    expected=dict(zip(X['entry_node_ids'],(u[0][0] for u in E['final_rows']),strict=True))
    real={};where={};ratio={};W={}
    for j,row in X['trace_nodes']:
        val={expected[j]:F(1)} if row is None else synth_local(real,[(i,F(c)) for i,c in row]);real[j]=val
        assert val
        key,h=primitive(val)
        if style=='equal':key=(key,abs(h));h=F(1 if h>0 else -1)
        if key in where:
            u,b=where[key];ratio[j]=u,h/b
        else:
            where[key]=j,h;ratio[j]=j,F(1)
            if row is None:W[j]=None;continue
            dd=defaultdict(F)
            for i,c in row:
                k,f=ratio[i];dd[k]+=f*F(c)
            W[j]=[(k,str(c)) for k,c in sorted(dd.items()) if c]
            assert W[j]
    Z0=X['normalized_output_ids'];S0=X['outputs_signs'];Z1=[];S1=[];M=[]
    for j,s in zip(Z0,S0):
        u,v=ratio[j];Z1.append(u);S1.append(s*(1 if v>0 else -1));M.append(1/abs(v))
    all_mags.append(M);need=set(Z1);Aop=0;SC=set()
    for j,row in reversed(W.items()):
        if row is None or j not in need:continue
        Aop+=len(row)-1
        for k,c in row:
            need.add(k);v=abs(F(c))
            if v!=1:SC.add((k,v))
    trace=[(j,row) for j,row in W.items() if j in need];en=[j for j,row in trace if row is None]
    data=dict(helpers=[],final_rows=[[(expected[i],1)] for i in en],aliases=[(j,1) for j,i in enumerate(en)],additions=0,scalars=0,source_outputs=len(en))
    off=(r-dims[0]*dims[2]) if t==2 else 0
    op=dict(tag='raw',additions=Aop+off,scalars=len(SC),gauges=[(i,'1') for i,row in trace],output_gauges=list(map(str,M)))
    X.update(trace_nodes=trace,normalized_output_ids=Z1,outputs_signs=S1,output_magnitudes=list(map(str,M)),entry_node_ids=en,
             physical_entry_circuit=dict(method='ratio',data=data),gauge_options=[op]);ops+=op['additions']+op['scalars']
    print(t,len(real)-len(trace),op['additions'],op['scalars'],flush=True)
 term=sum(abs(w/(a*b*c))!=1 for w,a,b,c in zip(w0,*all_mags,strict=True))
 A.update(choices=['raw']*3,adjusted_weight_count=term,best_linear_mix=ops+term,derived_from=inp.name)
 Path(f'MERGE-{prefix}-{shape}.json').write_text(json.dumps(A,separators=(',',':'))+'\n')
 print('best ungauged after merge',ops+term,flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2] if len(sys.argv)>2 else 'SHIFT-DAG-GAUGE',sys.argv[3] if len(sys.argv)>3 else 'proportional')

"""Export E12 group-template circuit into the independent exact trace format."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from pathlib import Path
import math,json,sys
from e12_circuit import circuit
from rectangular_cse import load
from merge_linear_signals import primitive

def build(d=13,mode='proportional'):
    shape,C,out,W,*_=circuit(d)
    name='x'.join(map(str,shape));dim,r,Fs,w0,src=load(name);assert tuple(shape)==dim
    ops=0;mags=[];slots=[];check=[];sg=[]
    for p,(c,outs,arch) in enumerate(zip(C,out,Fs,strict=True)):
        live,ops0=c.live(outs);real={};where={};ratio={};nodes={}
        def accum(q,idx,v,w=F(1)):
            for k,x in v[idx].items():q[k]+=x*w
        for j in sorted(live):
            if not j:continue
            if j<=c.n:v={j-1:F(1)};row=None
            else:
                op,a,b=c.code[j]
                row=[(abs(a),F(1 if a>0 else -1))]
                if op=='A':row.append((abs(b),F(1 if b>0 else -1)))
                else:row[0]=(abs(a),b*(1 if a>0 else -1))
                vv=defaultdict(F)
                for k,s in row:accum(vv,k,real,s)
                v={i:x for i,x in vv.items() if x}
            real[j]=v
            if not v:ratio[j]=0,F(0);continue
            key,q=primitive(v)
            if mode=='equal':key=(key,abs(q));q=F(1 if q>0 else -1)
            if key in where and mode!='none':
                a,h=where[key];ratio[j]=a,q/h
            else:
                where[key]=j,q;ratio[j]=j,F(1)
                if row is None:nodes[j]=None;continue
                vv=defaultdict(F)
                for k,w in row:
                    j0,x=ratio[k]
                    if x:vv[j0]+=w*x
                nodes[j]=[(k,str(x)) for k,x in vv.items() if x]
        targets=[];signs=[];mag=[]
        for i,base in zip(outs,arch,strict=True):
            j,x=ratio[abs(i)];v=real[j]
            x0,c0=base[0];q=v[x0]/c0
            assert v=={a:q*b for a,b in base},(p,i)
            targets.append(j);mag.append(abs(q));signs.append(1 if q>0 else -1)
            ep=(1 if i>0 else -1)*x*q
            sg.append((p,ep))
        mags.append(mag)
        needed=set(targets);SC=set();adds=0
        for j,row in reversed(nodes.items()):
            if row is None or j not in needed:continue
            assert row;adds+=len(row)-1
            for k,v in row:
                needed.add(k);v=abs(F(v))
                if v!=1:SC.add((k,v))
        if p==2:adds+=r-c.n
        trace=[(j,row) for j,row in nodes.items() if j in needed];entries=[j for j,row in trace if row is None]
        assert len(entries)==c.n
        data=dict(helpers=[],final_rows=[[(j-1,1)] for j in entries],aliases=[(j,1) for j in range(len(entries))],additions=0,scalars=0,source_outputs=len(entries))
        slot=dict(trace_nodes=trace,normalized_output_ids=targets,outputs_signs=signs,output_magnitudes=list(map(str,mag)),entry_node_ids=entries,
             physical_entry_circuit=dict(method='ratio',data=data),gauge_options=[dict(tag='raw',additions=adds,scalars=len(SC),gauges=[(i,'1') for i,row in trace],output_gauges=list(map(str,mag)))])
        slots.append(slot);ops+=adds+len(SC);check.append(dict(p=p,adds=adds,scales=len(SC),gates_eliminated=len(real)-len(trace)))
        print(check[-1],flush=True)
    for i,w in enumerate(W):
        assert w*sg[i][1]*sg[r+i][1]*sg[2*r+i][1]==w0[i],(i,w,w0[i])
    term=sum(abs(w/(a*b*c))!=1 for w,a,b,c in zip(w0,*mags,strict=True))
    data=dict(format=dim,rank=r,source=src,slots=slots,choices=['raw']*3,adjusted_weight_count=term,best_linear_mix=ops+term,verified_terms=r,build=check)
    p=Path(f'E12-TRACE-{mode.upper()}-{name}.json');p.write_text(json.dumps(data,separators=(',',':'))+'\n')
    print(p,data['best_linear_mix'],flush=True)
    Path(f'E12-NATURAL-RATIOS-{name}.json').write_text(json.dumps(dict(source=src,rank=r,ratios=[[str(k) for _,k in sg[j*r:(j+1)*r]] for j in range(3)]),separators=(',',':'))+'\n')
if __name__=='__main__':build(int(sys.argv[1]) if len(sys.argv)>1 else 13,sys.argv[2] if len(sys.argv)>2 else 'proportional')

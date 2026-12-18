"""Compile a rational projective target forest and audit the resulting gauged circuit."""
from fractions import Fraction as F
from pathlib import Path
import sys,subprocess,json,math
from rectangular_cse import load,canonical,optimize
from audit_rect_tools import synth_local

def run(shape,w,threshold,optweight):
 dims,r,Fs,w0,src=load(shape);m,n,p=dims;T=[];prefix=f'PROJECTIVE-{w}-{threshold}-{optweight}'
 for t,(X,n0) in enumerate(zip(Fs,(m*n,n*p,p*m))):
    raw=[];Q={};alias=[]
    for R in X:
        Z,s=canonical(R)
        if Z not in Q:Q[Z]=len(raw);raw.append(Z)
        alias.append((Q[Z],s))
    text=str(len(raw))+'\n'+'\n'.join(str(len(v))+' '+' '.join(f'{i} {c}' for i,c in v) for v in raw)+'\n'
    ps=subprocess.run(['./target_projective.run',str(w),str(threshold),'5'],input=text,stdout=subprocess.PIPE,text=True,check=True)
    W=[];rows=[];parents={};rational=0
    for line in ps.stdout.splitlines():
        u,v,a,b,price=map(int,line.split());assert b>0 and (v<0 or a);D={i:b*c for i,c in raw[u]}
        if v>=0:
            assert v in parents
            rational+=int(abs(a)!=b)
            for i,c in raw[v]:D[i]=D.get(i,0)-a*c
        D={i:c for i,c in D.items() if c};g=math.gcd(*D.values());assert g>0
        W.append(tuple(sorted((i,c//g) for i,c in D.items())))
        rows.append((u,v,a,b,g));parents[u]=len(rows)
    assert len(rows)==len(raw)
    C=optimize(W,n0,2,optweight);hh=C['helpers'];off=n0+len(hh);offset=off+len(C['final_rows']);G={i:None for i in range(n0)}
    for j,(a,b,c,d) in enumerate(hh,n0):G[j]=[(a,F(c)),(b,F(d))]
    for j,terms in enumerate(C['final_rows'],off):G[j]=[(i,F(c)) for i,c in terms]
    for (u,v,a,b,g),(x,s) in zip(rows,C['aliases'],strict=True):G[offset+u]=[(off+x,F(g*s,b))]+([(offset+v,F(a,b))] if v>=0 else [])
    target=[offset+u for u,s in alias];z=set(target);ac=0;sc=set()
    for j,rr in reversed(G.items()):
        if rr is None or j not in z:continue
        ac+=len(rr)-1
        for i,k in rr:
            z.add(i)
            if abs(k)!=1:sc.add((i,abs(k)))
    assert all(i in z for i in range(n0))
    E=[i for i in range(n0)];en=dict(helpers=[],final_rows=[[(i,1)] for i in E],aliases=[(j,1) for j,i in enumerate(E)],additions=0,scalars=0,source_outputs=n0)
    ac+=r-n0 if t==2 else 0
    trace=[(i,[(j,str(c)) for j,c in rr] if rr is not None else None) for i,rr in G.items() if i in z]
    opt=dict(tag='raw',additions=ac,scalars=len(sc),gauges=[(i,'1') for i,rr in trace],output_gauges=['1']*len(target))
    T.append(dict(trace_nodes=trace,normalized_output_ids=target,outputs_signs=[s for j,s in alias],entry_node_ids=E,
                  physical_entry_circuit=dict(method='ratio',data=en),gauge_options=[opt]))
    print(t,'rational edges',rational,'cost',ac,len(sc),flush=True)
 weight=sum(abs(w)!=1 for w in w0);full=weight+sum(v['gauge_options'][0]['additions']+v['gauge_options'][0]['scalars'] for v in T)
 D=dict(format=dims,rank=r,source=src,choices=['raw']*3,best_linear_mix=full,adjusted_weight_count=weight,slots=T)
 Path(f'{prefix}-{shape}.json').write_text(json.dumps(D,separators=(',',':'))+'\n');print(full,flush=True)
if __name__=='__main__':run(sys.argv[1],*(map(int,sys.argv[2:]) if len(sys.argv)>2 else (4,3,4)))

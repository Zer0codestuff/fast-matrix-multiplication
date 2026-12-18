"""Optimize admissible reduction of a rational DAG into F_p, p an odd prime.

Produces an exact modular witness. The additive/scalar count is an upper bound
from retaining the original DAG; products whose original terms vanish are
reported but never silently used to claim a rank gain.
"""
from collections import Counter,defaultdict
from fractions import Fraction as F
import random,sys,math,json
from pathlib import Path
from rectangular_cse import load

def run(shape,p,prefix,passes=6):
 assert p>=3 and all(p%d for d in range(2,math.isqrt(p)+1))
 src=Path(f'{prefix}-{shape}.json');D=json.loads(src.read_text());dims,r,Fs,W,fn=load(shape);m,n,q=dims
 def mod(x):f=F(x);assert f.denominator%p;return (f.numerator*pow(f.denominator,-1,p))%p
 def canon(x):x%=p;return min(x,p-x)
 def amp(x):return canon(x)>1
 def scaled(x,y,a):return x*y*pow(a,-1,p)%p # a nonzero residue
 assert all(mod(w)!=0 for w in W)
 C=[];E=[];T=[];P=[];I=[];O=[];J=[];g=[];Z=[];A=0;L=[]
 for t,X in enumerate(D['slots']):
    n0=(m*n,n*q,q*m)[t];entry=X['physical_entry_circuit']['data'];assert entry['additions']==entry['scalars']==0
    nodes=[];parents={};offs=defaultdict(list);S=Counter();E0=set()
    for i,rec in X['trace_nodes']:
        nodes.append(i)
        if rec is None:parents[i]=[];E0.add(i);continue
        rr=rec if isinstance(rec[0],list) else zip(rec[::2],rec[1::2]);P0=[(j,k) for j,c in rr if (k:=mod(c))]
        parents[i]=P0;A+=max(0,len(P0)-1)
        for j,c in P0:
            offs[j].append((i,c));z=canon(c)
            if amp(z):S[j,z]+=1
    assert len(E0)==n0
    Z0=X['normalized_output_ids'];J0=defaultdict(list)
    for j,k in enumerate(Z0):J0[k].append(j)
    assert all(c=='1' for c in X.get('output_magnitudes',['1']*r))
    A+=r-n0 if t==2 else 0
    C.append(S);E.append(E0);I.append(parents);O.append(offs);J.append(J0);g.append({j:1 for j in nodes});Z.append(Z0)
 V=[mod(w) for w in W]
 assert all(any(c%p for i,c in row) for X in Fs for row in X)
 def ops():return A+sum(len(c)+sum(amp(G[j]) for j in e) for c,G,e in zip(C,g,E))+sum(amp(v) for v in V)
 start=ops();coords=[(t,i) for t,GG in enumerate(g) for i in GG];rng=random.Random(741);steps=[]
 for k in range(passes):
    rng.shuffle(coords);gain=0
    for t,i in coords:
        G=g[t];o=G[i];best=0;choice=None
        for x in range(1,(p+1)//2):
            if x==o:continue
            delta=Counter();score=int(i in E[t])*(amp(o)-amp(x))
            for j,c in I[t][i]:
                u=canon(scaled(c,o,G[j]));v=canon(scaled(c,x,G[j]));
                if amp(u):delta[j,u]-=1
                if amp(v):delta[j,v]+=1
            for j,c in O[t][i]:
                u=canon(scaled(c,G[j],o));v=canon(scaled(c,G[j],x));
                if amp(u):delta[i,u]-=1
                if amp(v):delta[i,v]+=1
            for key,d in delta.items():
                prev=C[t][key];assert prev+d>=0;score+=(prev>0)-(prev+d>0)
            tau=[(j,scaled(V[j],o,x)) for j in J[t][i]];score+=sum(amp(V[j])-amp(v) for j,v in tau)
            if score>best:best=score;choice=x,delta,tau
        if choice is None:continue
        x,dd,tau=choice;G[i]=x;C[t].update(dd)
        for key in dd:
            if C[t][key]==0:del C[t][key]
        for j,v in tau:V[j]=v
        gain+=best
    steps.append(gain);assert ops()==start-sum(steps)
    print(k,'cost',ops(),'gain',gain,flush=True)
    if gain==0:break
 # Independently certify unit-adjusted factors against all source rows modulo p.
 for t,X in enumerate(D['slots']):
    e=X['physical_entry_circuit']['data'];U={j:e['final_rows'][h][0][0] for h,j in enumerate(X['entry_node_ids'])};gauge=g[t];V0={}
    for j,parents in I[t].items():
        if j in U:V0[j]={U[j]:gauge[j]};continue
        out=defaultdict(int)
        for u,h in parents:
            w=scaled(h,gauge[j],gauge[u]);
            for k,c in V0[u].items():out[k]=(out[k]+c*w)%p
        V0[j]={k:c for k,c in out.items() if c}
    for j,s,orig in zip(Z[t],X['outputs_signs'],Fs[t],strict=True):
        assert V0[j]=={i:s*gauge[j]*c%p for i,c in orig if c%p}
 for j,(w,h) in enumerate(zip(W,V,strict=True)):
    assert h*math.prod(g[t][Z[t][j]] for t in range(3))%p==mod(w)
 out=dict(shape=dims,rank=r,prime=p,source=fn,raw_dag=src.name,ungauged_modular_linear=start,final_modular_linear=ops(),
          additions=A,scalars=sum(len(c)+sum(amp(G[j]) for j in e) for c,G,e in zip(C,g,E)),product_scalings=sum(amp(v) for v in V),
          modular_gauges=[sorted(G.items()) for G in g],modular_weights=V,passes=steps,exact_rows_verified=True)
 print({k:v for k,v in out.items() if k not in ('modular_gauges','modular_weights')},flush=True)
 Path(f'MODULAR-{p}-{shape}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),sys.argv[3],int(sys.argv[4]) if len(sys.argv)>4 else 6)

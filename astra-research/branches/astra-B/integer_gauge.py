"""Constrain signal gauges to an integer circuit with shared output denominator.

The only divisions when multiplying integer matrices are the final m*p exact
divisions by D = lcm of the original term denominators. The integer cost
account is deliberately separate from the rational comparison in B-FMM.md.
"""
from collections import Counter,defaultdict
from functools import lru_cache
from fractions import Fraction as F
from pathlib import Path
import sys,json,math,random
from rectangular_cse import load
from modular_rank_scan import factor

@lru_cache(maxsize=40000)
def ds(n):
 if n==0:return (1,)
 Q=[1]
 for p in sorted(factor(n)):
    a=[];t=1
    while n%p==0:
        t*=p;n//=p;a.extend(x*t for x in Q if x*t<=10**7)
    Q.extend(a)
 return tuple(sorted(Q))

def run(shape,prefix,passes):
 fn=Path(f'{prefix}-{shape}.json');D=json.loads(fn.read_text());dims,r,Fs,W,src=load(shape);m,n,p=dims
 Den=math.lcm(*(w.denominator for w in W));X0=[int(abs(w)*Den) for w in W];G=[];E=[];I=[];O=[];J=[];Z=[];A=0;C=[]
 for t,X in enumerate(D['slots']):
    start=next(o for o in X['gauge_options'] if o['tag']=='raw');assert all(v=='1' for i,v in start['gauges'])
    Xg=X['physical_entry_circuit']['data'];assert Xg['additions']==Xg['scalars']==0
    g={i:1 for i,c in start['gauges']};G.append(g);E0=set();pp={};oo=defaultdict(list);jj=defaultdict(list);cache=Counter()
    for i,rec in X['trace_nodes']:
        if rec is None:E0.add(i);pp[i]=[];continue
        rr=rec if isinstance(rec[0],list) else zip(rec[::2],rec[1::2]);A0=[(j,abs(F(c))) for j,c in rr];assert all(c.denominator==1 for j,c in A0)
        pp[i]=[(j,int(c)) for j,c in A0];A+=len(A0)-1
        for j,c in pp[i]:
            oo[j].append((i,c))
            if c!=1:cache[j,c]+=1
    if t==2:A+=r-m*p
    z=X['normalized_output_ids'];Z.append(z)
    for j,i in enumerate(z):jj[i].append(j)
    E.append(E0);I.append(pp);O.append(oo);J.append(jj);C.append(cache)
 def objective():return A+sum(len(c)+sum(g[i]!=1 for i in e) for c,g,e in zip(C,G,E))+sum(w!=1 for w in X0)
 init=objective();coords=[(t,i) for t,g in enumerate(G) for i in g];rng=random.Random(67);log=[]
 for step in range(passes):
    rng.shuffle(coords);score=0
    for t,i in coords:
        v=G[t];o=v[i];out=[c*v[k] for k,c in O[t][i]]+[X0[j]*o for j in J[t][i]]
        N=math.gcd(*out);L0=math.lcm(*(v[k]//math.gcd(v[k],c) for k,c in I[t][i]));assert N%o==0 and o%L0==0
        best=0;row=None
        for q in ds(N):
            if q==o or q%L0:continue
            delta=Counter();gain=int(i in E[t])*(int(o!=1)-int(q!=1));cache=C[t]
            for k,c in I[t][i]:
                b=c*o//v[k];e=c*q//v[k]
                if b!=1:delta[k,b]-=1
                if e!=1:delta[k,e]+=1
            for k,c in O[t][i]:
                b=c*v[k]//o;e=c*v[k]//q
                if b!=1:delta[i,b]-=1
                if e!=1:delta[i,e]+=1
            for key,dx in delta.items():
                x=cache[key];assert x+dx>=0;gain+=(x>0)-(x+dx>0)
            n0=[(j,X0[j]*o//q) for j in J[t][i]];gain+=sum((X0[j]!=1)-(w!=1) for j,w in n0)
            if gain>best:best=gain;row=q,delta,n0
        if row is None:continue
        q,delta,n0=row;C[t].update(delta)
        for k in delta:
            if C[t][k]==0:del C[t][k]
        v[i]=q
        for j,w in n0:X0[j]=w
        score+=best
    log.append(score);assert objective()==init-sum(log);print(shape,step,score,objective(),flush=True)
    if score==0:break
 K=[F(w)/(G[0][i]*G[1][j]*G[2][k]) for w,i,j,k in zip(W,*Z,strict=True)];assert all((w*Den).denominator==1 and abs(w*Den)==a for w,a in zip(K,X0,strict=True))
 for t,X in enumerate(D['slots']):
    st=next(o for o in X['gauge_options'] if o['tag']=='raw');GG=G[t];option=dict(tag='integer-lift',additions=st['additions'],scalars=len(C[t])+sum(GG[i]!=1 for i in E[t]),
        gauges=[(i,str(g)) for i,g in sorted(GG.items())],output_gauges=[str(GG[i]) for i in Z[t]])
    X['gauge_options'].append(option)
 count=sum(abs(w)!=1 for w in K);D.update(choices=['integer-lift']*3,adjusted_weight_count=count,
      best_linear_mix=A+sum(X['gauge_options'][-1]['scalars'] for X in D['slots'])+count,integer_denominator=Den,
      integer_linear_before_final_divisions=objective(),integer_linear_including_final_divisions=objective()+m*p,
      integer_term_scalings=sum(w!=1 for w in X0),exact_final_divisions=m*p,raw_certificate=fn.name)
 path=Path(f'INTEGER-{prefix}-{shape}.json');path.write_text(json.dumps(D,separators=(',',':'))+'\n')
 print({k:v for k,v in D.items() if k not in ('slots','choices')},flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2],int(sys.argv[3]) if len(sys.argv)>3 else 7)

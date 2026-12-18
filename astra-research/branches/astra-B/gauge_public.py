"""Optimize binary rescaling over three fixed addition DAGs and all rank-term gauges."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
import json,sys
sys.path.insert(0,str(Path('_deps').resolve()))
import z3
from slp_tools import parse,prune,transpose,fmt,calc,SCALE,tensor_ok,info

def exp2(c):
 c=abs(c);a,b=c.numerator,c.denominator
 assert a&(a-1)==b&(b-1)==0
 return a.bit_length()-b.bit_length()

def collapse(D):
 n=D['nin'];N=list(D['nodes'][:n]);ptr=[(i,1,0) for i in range(n)]
 def expand(edge):
  u,s=edge;a,sg,e=ptr[u]
  return a,sg*(1 if s>0 else -1),e+exp2(s)
 for op,a,b in D['nodes'][n:]:
  if op=='sca':ptr.append(expand((a,b)));continue
  assert op=='add'
  ptr.append((len(N),1,0));N.append(('add',expand(a),expand(b)))
 return n,N,[expand(x) for x in D['outputs']]

def main():
 cap=int(sys.argv[1]) if len(sys.argv)>1 else 3
 span=int(sys.argv[2]) if len(sys.argv)>2 else 3
 timeout=int(sys.argv[3]) if len(sys.argv)>3 else 20
 D=[prune(parse('sources/201_L.slp',16,48)),prune(parse('sources/201_R.slp',16,48)),transpose(parse('sources/201_P.slp',48,16))]
 DD=list(map(collapse,D)); S=z3.Solver();S.set(timeout=timeout*1000);all_scales=[];Gs=[];Ts=[]
 for m,(n,N,O) in enumerate(DD):
  G=[z3.IntVal(0)]*n+[z3.Int(f'G{m}_{i}') for i in range(n,len(N))]
  T=[z3.Int(f'T{m}_{i}') for i in range(len(O))];Gs.append(G);Ts.append(T)
  for v in G[n:]+T:S.add(v>=-span,v<=span)
  usage=defaultdict(list)
  for j,(_,a,b) in enumerate(N[n:],n):
   for i,_,e in (a,b):usage[i].append(e+G[j]-G[i])
  for k,(i,s,e) in enumerate(O):usage[i].append(e+T[k]-G[i])
  for i,asgn in usage.items():
   for e in range(-2*span-1,2*span+2):
    if e==0:continue
    x=z3.Bool(f'S_{m}_{i}_{e}');all_scales.append(x)
    S.add(x==z3.Or(*(a==e for a in asgn)))
 for L,R,P in zip(*Ts):S.add(L+R+P==0)
 S.add(z3.PbLe([(v,1) for v in all_scales],cap))
 count=int(sys.argv[4]) if len(sys.argv)>4 else 1
 all_out=[]
 for iteration in range(count):
  res=S.check();out={'cap':cap,'exponent_span':span,'result':str(res),'timeout_s':timeout,'id':iteration}
  if res==z3.unknown:out['reason']=S.reason_unknown()
  if res==z3.sat:
   M=S.model();v=lambda x:M.eval(x,model_completion=True).as_long();ops=[];Cir=[]
   for m,(n,N,O) in enumerate(DD):
    U=list(N[:n]);H={i:i for i in range(n)};cache={};gs=list(map(v,Gs[m]));ts=list(map(v,Ts[m]))
    def scaled(i,c,e):
     j=H[i]
     if not e:return j,F(c)
     if (i,e) not in cache:cache[i,e]=len(U);U.append(('sca',j,F(2)**e))
     return cache[i,e],F(c)
    for j,(_,a,b) in enumerate(N[n:],n):
     xx,yy=[scaled(i,s,e+gs[j]-gs[i]) for i,s,e in (a,b)]
     H[j]=len(U);U.append(('add',xx,yy))
    outputs=[scaled(i,s,e+ts[k]-gs[i]) for k,(i,s,e) in enumerate(O)]
    data=prune(dict(nin=n,nodes=U,outputs=outputs))
    assert calc(data)[1]==[SCALE(x,F(2)**g) for x,g in zip(calc(D[m])[1],ts)]
    dp=transpose(data) if m==2 else data
    tag=['L','R','Pt'][m];ops.append(info(dp));Cir.append(dp)
    Path(f'gauge-public-{cap}-{iteration}-{tag}.slp').write_text(fmt(data))
   assert sum(t['sca'] for t in ops)<=cap
   out['slot_ops']=ops;out['total_other_ops']=sum(sum(t.values()) for t in ops);out['tensor_order']=tensor_ok(*(calc(c)[1] for c in Cir))
   out['gauges']=[list(map(v,g)) for g in Gs];out['output_gauges']=[list(map(v,t)) for t in Ts]
   choices=[x for G,T,(n,_,_) in zip(Gs,Ts,DD) for x in G[n:]+T]
   S.add(z3.Or(*(x!=v(x) for x in choices)))
  all_out.append(out)
  print({k:v for k,v in out.items() if k not in ('gauges','output_gauges')},flush=True)
  if res!=z3.sat:break
 Path(f'gauge-public-{cap}-span{span}-enum{count}.json').write_text(json.dumps(all_out,indent=2)+'\n')
if __name__=='__main__':main()

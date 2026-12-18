"""Exact shared-additive compiler for an explicit FMMQ1 factorization."""
import gzip,sys,json,subprocess
from fractions import Fraction as F
from collections import Counter,defaultdict
from pathlib import Path
from scheme_source import FMM,by_name,by_file

def load(name):
    path,ref=by_name(name)
    with gzip.open(path,'rt') as f:
        x,m,n,p,r=f.readline().split();assert x=='FMMQ1'
        dims=tuple(map(int,(m,n,p)));r=int(r);m,n,p=dims
        factors=[[],[],[]];w=[]
        for line in f:
            q=list(map(int,line.split()));w.append(F(*q[:2]));k=2
            for j in range(3):
                l=q[k];k+=1;vals=tuple(zip(q[k:k+2*l:2],q[k+1:k+2*l:2]))
                factors[j].append(vals);k+=2*l
            assert k==len(q)
    assert len(w)==r==int(ref['products']);return dims,r,factors,w,path.name

def canonical(R):
    assert R
    sign=1 if R[0][1]>0 else -1
    return tuple((i,sign*v) for i,v in R),sign
def transpose(w,n):
    out=[[] for _ in range(n)]
    for i,R in enumerate(w):
        for j,c in R:out[j].append((i,c))
    assert all(out);return list(map(tuple,out))
def optimize(W,n,mode,weight):
    order={};aliases=[];raw=[]
    for r in W:
        x,sgn=canonical(r)
        if x not in order:order[x]=len(raw);raw.append(x)
        aliases.append((order[x],sgn))
    z=[f'{n} {len(raw)} {mode} -1 {weight}']
    z.extend(str(len(r))+' '+ ' '.join(f'{a} {b}' for a,b in r) for r in raw)
    x=subprocess.run(['./cse_ratio.run'],input='\n'.join(z)+'\n',stdout=subprocess.PIPE,text=True,check=True)
    rr=x.stdout.splitlines();L,rows,keys=map(int,rr[0].split());assert rows==len(raw)
    helpers=[tuple(map(int,t.split())) for t in rr[1:1+L]]
    Z=[list(map(int,t.split())) for t in rr[1+L:]];assert all(r[0]*2+1==len(r) for r in Z)
    Z=[list(zip(z[1::2],z[2::2])) for z in Z]
    R=[{j:1} for j in range(n)];mul=set();adds=0
    def synth(terms):
        nonlocal adds
        d={}
        adds+=len(terms)-1
        for j,c in terms:
            if abs(c)!=1:mul.add((j,abs(c)))
            for t,u in R[j].items():d[t]=d.get(t,0)+u*c
        return {k:v for k,v in d.items() if v}
    for i,j,x,y in helpers:R.append(synth([(i,x),(j,y)]))
    Y=[synth(x) for x in Z]
    assert all(dict(r)=={i:s*v for i,v in Y[j].items()} for r,(j,s) in zip(W,aliases))
    return dict(additions=adds,scalars=len(mul),ops=adds+len(mul),helpers=helpers,final_rows=Z,aliases=aliases,
                source_inputs=n,source_outputs=len(W),interned_pair_keys=keys)
def run(name,modes=(0,1,2),both=False):
    dims,r,F,w,file=load(name);m,n,p=dims
    ns=[m*n,n*p,p*m]
    assert all(max(i for row in f for i,c in row)<n0 for f,n0 in zip(F,ns))
    weights=sum(abs(x)!=1 for x in w)
    out={}
    for mode in modes:
      selected=[]
      for t,(rows,n0) in enumerate(zip(F,ns)):
        orientations=[False] if not both else [False,True]
        avail=[]
        for reverse in orientations:
          X,nx=(transpose(rows,n0),r) if reverse else (rows,n0)
          if reverse and sum(len(y)*(len(y)-1)//2 for y in X)>5_000_000:continue
          q=optimize(X,nx,mode,2)
          q['orientation']='transpose' if reverse else 'direct'
          q['matrix_source_additions']=q['additions']+(n0-r if reverse else 0)
          q['matrix_source_scalars']=q['scalars']
          # L and R use shapes n0->r; P uses the transpose r->n0.
          delta=(r-n0) if t==2 else 0
          q['circuit_additions']=q['matrix_source_additions']+delta
          q['circuit_ops']=q['circuit_additions']+q['scalars']
          avail.append(q)
          print(name,mode,t,q['orientation'],q['circuit_additions'],q['scalars'],flush=True)
        selected.append(min(avail,key=lambda p:p['circuit_ops']))
      adds=sum(x['circuit_additions'] for x in selected);scalars=sum(x['scalars'] for x in selected)+weights
      out[str(mode)]=dict(additions=adds,scalars=scalars,total_linear=adds+scalars,
                         slots=[{k:v for k,v in x.items() if k not in ('helpers','final_rows','aliases')} for x in selected])
      if mode:
        Path(f'CSE-{name}-mode{mode}-certificate.json').write_text(json.dumps(
           dict(scheme=file,rank=r,weight_scalings=weights,certified_ops=out[str(mode)],circuits=selected),
           separators=(',',':'))+'\n')
    P=dict(format=dims,rank=r,source=str(file),weight_scalings=weights,same_tensor_verified_by_form_equality=True,
        sign_negation_free=True,mode0='independent canonical sums with scalar cache',
        mode1='shared parallel signed pairs with scalar cache',mode2='shared proportional pairs with scalar cache',
        results=out)
    Path(f'CSE-{name}-summary.json').write_text(json.dumps(P,indent=2)+'\n')
    print(json.dumps({k:v if k!='results' else {k:w['total_linear'] for k,w in v.items()} for k,v in P.items()}),flush=True)
if __name__=='__main__':run(sys.argv[1] if len(sys.argv)>1 else '13x14x14',both='--both' in sys.argv)

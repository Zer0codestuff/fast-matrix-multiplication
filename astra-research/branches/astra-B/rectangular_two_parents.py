"""One-gate closure where a target may be a sum of two already-built targets."""
from pathlib import Path
import json,sys,subprocess
from fractions import Fraction as F
import random
from rectangular_cse import load,transpose
from audit_rect_tools import *
MASK=(1<<64)-1
def run(name,prefix=""):
    meta_file=f'{prefix}META-FOREST-{name}.json';forest_file=f'{prefix}FOREST-{name}-certificate.json'
    meta=json.loads(Path(meta_file).read_text())
    base=json.loads(Path(forest_file).read_text())
    dims,r,F,w,file=load(name);m,n,p=dims
    ns=[m*n,n*p,p*m];results=[]
    for t,(X,B,MM,n0) in enumerate(zip(F,base['circuits'],meta['variants'],ns)):
        inv=B['orientation']=='transpose'
        if inv:X=transpose(X,n0)
        nx=r if inv else n0
        C=B['residual_circuit'];help=C['helpers'];R=[{i:1} for i in range(nx)]
        for i,j,c,d in help:R.append(synth_local(R,[(i,c),(j,d)]))
        old={};T={};SS=len(R)
        for j,p,sgn,V in MM['recipe']:
            z=synth_local(R,V)
            if p>=0:z=synth_local([T[p],z],[(0,sgn),(1,1)])
            assert j not in old
            old[j]=(p,sgn,V)
            T[j]=z
        assert all(dict(v)=={k:s*c for k,c in T[j].items()} for v,(j,s) in zip(X,B['forest_aliases']))
        q=random.Random(606)
        seeds=[[q.getrandbits(64),q.getrandbits(64)] for j in range(nx)]
        def signa(val):return [sum(seeds[j][a]*d for j,d in val.items())&MASK for a in range(2)]
        src=[f'{SS} {len(T)}']+[' '.join(map(str,signa(v))) for v in R+[T[i] for i in range(len(T))]]
        for j in range(len(T)):
            p,_,e=old[j];src.append(f'{p} {len(e)-1+(p>=0)+sum(abs(c)!=1 for i,c in e)}')
        ret=subprocess.run(['./mix_goal_gates.run'],input='\n'.join(src)+'\n',stdout=subprocess.PIPE,text=True,check=True)
        New={};A=0;sc=set();req=set();recipes=[];pairs=0
        for line in ret.stdout.splitlines():
            j,a,ca,b,cb=map(int,line.split())
            if a<0:
                p,s0,e=old[j]
                row=e+([(SS+p,s0)] if p>=0 else [])
            else:
                row=[(a,ca)]+([(b,cb)] if b>=0 else [])
                pairs+=int(a>=SS and b>=SS)
            value={}
            for i,c in row:
                x=R[i] if i<SS else New[i-SS]
                for h,y in x.items():value[h]=value.get(h,0)+c*y
                if abs(c)!=1:sc.add((i,abs(c)))
                if i<SS:req.add(i)
            value={x:c for x,c in value.items() if c}
            assert value==T[j],(t,j,a,b)
            A+=len(row)-1
            New[j]=value;recipes.append([j,row])
        assert New==T
        for j in range(len(help)-1,-1,-1):
            if nx+j not in req:continue
            u,v,c,d=help[j];req.update([u,v]);A+=1
            if abs(c)!=1:sc.add((u,abs(c)))
            if abs(d)!=1:sc.add((v,abs(d)))
        off=(n0-r if inv else 0)+(r-n0 if t==2 else 0)
        res=dict(slot=t,additions=A+off,scalars=len(sc),total=A+off+len(sc),two_target_ops=pairs,recipes=recipes,
                 live_helpers=sum(j>=nx for j in req),previous=min(B['circuit_ops'],MM['total']))
        results.append(res)
        print({k:v for k,v in res.items() if k!='recipes'},flush=True)
    total=base['weight_scalings']+sum(min(z['previous'],z['total']) for z in results)
    out=dict(shape=dims,rank=r,source=file,best=total,old_best=meta['best'],gain=meta['best']-total,forest_file=forest_file,meta_file=meta_file,variants=results)
    Path(f'{prefix}TWO-PARENTS-{name}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print({k:v for k,v in out.items() if k!='variants'},flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2] if len(sys.argv)>2 else "")

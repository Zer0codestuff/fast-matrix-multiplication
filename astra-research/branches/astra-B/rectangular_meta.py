"""Cancellation with already available one/two-helper differences."""
import json,sys,subprocess
from pathlib import Path
from collections import Counter
import random
from rectangular_cse import load,transpose
from audit_rect_tools import *
MASK=(1<<64)-1
def addscaled(a,b,s):
    out=a.copy()
    for i,c in b.items():out[i]=out.get(i,0)+s*c
    return {i:c for i,c in out.items() if c}
def run(name,prefix=""):
    forest_file=f'{prefix}FOREST-{name}-certificate.json'
    meta=json.loads(Path(forest_file).read_text())
    dims,r,F,w,file=load(name);m,n,p=dims
    ns=[m*n,n*p,p*m]
    variants=[]
    for t,(item,x,n0) in enumerate(zip(meta['circuits'],F,ns)):
        inv=item['orientation']=='transpose'
        if inv:x=transpose(x,n0)
        nx=r if inv else n0
        circuit=item['residual_circuit'];help=circuit['helpers']
        rng=random.Random(304)
        W0=[[rng.getrandbits(64),rng.getrandbits(64)] for i in range(nx)]
        def signa(x):return x&MASK
        def fingerprint(rows):
            return [signa(sum(int(v)*W0[i][a] for i,v in rows)) for a in range(2)]
        R=[{j:1} for j in range(nx)]
        for i,j,c,d in help:
            X={k:v*c for k,v in R[i].items()};R.append(addscaled(X,R[j],d))
        H=[fingerprint(r.items()) for r in R]
        assert len(H)==len(R)
        dead=Counter(u for t0 in circuit['final_rows'] for u,c in t0)
        pool=sorted(range(len(R)),key=lambda i:(-dead[i],i))[:384]
        # Map original tree residual rows to helper recipes, retaining sign aliases.
        sources=None;Y={};old=[]
        for i0,(j,p,s,score) in enumerate(item['forest_tree']):
            k0,sgn=circuit['aliases'][i0];u=[(x,sgn*c) for x,c in circuit['final_rows'][k0]]
            old.append((j,p,s,u))
            y=synth_local(R,u)
            if p>=0:y=addscaled(y,Y[p],s)
            Y[j]=y
        assert all(dict(v)=={k:s*c for k,c in Y[j].items()} for v,(j,s) in zip(x,item['forest_aliases']))
        src=[f'{len(R)} {len(Y)} {len(pool)}',' '.join(map(str,pool))]
        # The C++ header reads fingerprints before the pair pool.
        src=[src[0]]+[' '.join(map(str,h)) for h in H]+[' '.join(map(str,fingerprint(Y[i].items()))) for i in range(len(Y))]+[src[1]]
        for j,p,s,u in old:src.append(f'{j} {p} {s} {len(u)-1+(p>=0)+sum(abs(c)!=1 for i,c in u)}')
        text=subprocess.run(['./target_helper_forest.run'],input='\n'.join(src)+'\n',stdout=subprocess.PIPE,text=True,check=True)
        New={};A=0;S=set();reach=set();recipe=[]
        for line in text.stdout.splitlines():
            j,p,s,typ,id0,ori,i,c,k,d=map(int,line.split())
            if typ:
                row=[(i,c)]+([(k,d)] if k>=0 else [])
            else:
                row=[(x,ori*z) for x,z in old[id0][3]]
            value=synth_local(R,row)
            if p>=0:value=addscaled(value,New[p],s)
            if value!=Y[j]:raise ArithmeticError('hash miss on claimed identity')
            New[j]=value
            A+=len(row)-1+(p>=0)
            for x,b in row:
                if abs(b)!=1:S.add((x,abs(b)))
                reach.add(x)
            recipe.append([j,p,s,row])
        assert New==Y
        for j in range(len(help)-1,-1,-1):
            if nx+j not in reach:continue
            u,v,c,d=help[j];reach.update([u,v]);A+=1
            if abs(c)!=1:S.add((u,abs(c)))
            if abs(d)!=1:S.add((v,abs(d)))
        off=(n0-r if inv else 0)+(r-n0 if t==2 else 0)
        res=dict(slot=t,additions=A+off,scalars=len(S),total=A+off+len(S),recipe=recipe,live_helpers=sum(j>=nx for j in reach),
                 previous=item['circuit_ops'])
        print({k:v for k,v in res.items() if k!='recipe'},flush=True)
        variants.append(res)
    A=sum(min(r['total'],old['circuit_ops']) for r,old in zip(variants,meta['circuits']))+meta['weight_scalings']
    ans=dict(shape=dims,rank=r,source=meta['scheme'],baseline=meta['certified_ops']['total_linear'],best=A,
             gain=meta['certified_ops']['total_linear']-A,forest_file=forest_file,variants=variants)
    Path(f'{prefix}META-FOREST-{name}.json').write_text(json.dumps(ans,separators=(',',':'))+'\n')
    print({k:v for k,v in ans.items() if k!='variants'},flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2] if len(sys.argv)>2 else "")

"""Near-palette arbitrary exact helper pairs and exact SLP replay."""
from pathlib import Path
from fractions import Fraction as F
import sys,time,json,subprocess
from slp_tools import parse,prune,transpose,fmt,calc,info,tensor_ok
from synth_DPS48_nonbaseline_helpers import build
def load(prefix):
    if prefix=='201':return [parse(Path('sources')/f'201_{x}.slp',16,48)for x in ('L','R')]+[parse('201-Pt.slp',16,48)]
    return [parse(f'{prefix}-{x}.slp',16,48)for x in ('L','R','Pt')]
def run(prefix,k,pol):
    T=load(prefix);S=T[k]
    L,n,R,H,target,outs,C,ALL,prim,ratio,D=build(S)
    Vec=list(H);j0=len(L)
    p=Path(f'DPS48-NONPALETTE-PAIR-{prefix}-{k}-input.txt')
    V=[f'{n} {j0} {len(Vec)} {len(R)}']+[f'{(target>>i)&1} '+' '.join(map(str,W))for i,W in enumerate(L)]
    V.extend(f'{q} {a} {b}' if len(o)==5 else f'{q} {a} -1'for m,t,o in R for q,a,*r in (o,) for b in (r[0],))
    for X in Vec:
        S0,S1=H[X];Z=[(j0,a,b)for a,b,_,_ in S0]
        Z.extend((j0,j,-1)for j in C.get(prim(X),[]))
        Z.extend((q,j0,r[0]if len(r)==3 else -1)for q,*r in S1)
        V.append(str(len(Z))+' '+' '.join(map(str,X)))
        V.extend(' '.join(map(str,v))for v in Z)
    p.write_text('\n'.join(V)+'\n')
    t0=time.monotonic();Q=subprocess.run(['./synth_DPS48_nonbaseline_'+('three'if pol==3 else 'two')+'.run',str(pol)],stdin=p.open(),text=True,stdout=subprocess.PIPE,check=True)
    print(Q.stdout,flush=True)
    lines=Q.stdout.splitlines();Z=dict(phase=k,source=prefix,policy=pol,summary=lines,seconds=time.monotonic()-t0)
    if any(v.startswith(('FOUND ','FOUND3 '))for v in lines):
        f,*slots=next(v.split()for v in lines if v.startswith(('FOUND ','FOUND3 ')));L0=[*L,*(Vec[int(a)]for a in slots[:3 if f=='FOUND3'else 2])]
        G=list(T[k]['nodes'][:n]);M={i:i for i in range(n)}
        for v in lines:
            if not v.startswith('RULE '):continue
            _,l,i,j=v.split();l,i,j=map(int,(l,i,j))
            if j<0:
                q=ratio(L0[l],L0[i]);assert tuple(q*x for x in L0[i])==L0[l];a=('sca',M[i],q)
            else:
                s,t=next((x,y)for x in (-1,1)for y in (-1,1)if tuple(x*v+y*w for v,w in zip(L0[i],L0[j],strict=True))==L0[l])
                a=('add',(M[i],F(s)),(M[j],F(t)))
            M[l]=len(G);G.append(a)
        new=prune(dict(nin=n,nodes=G,outputs=[(M[i],F(s))for i,s in outs]))
        assert calc(new)[1]==calc(T[k])[1]
        T[k]=new;assert tensor_ok(calc(T[0])[1],calc(T[1])[1],calc(transpose(T[2]))[1])==[0,0,0]
        for j,U in zip(('L','R','Pt','P'),(*T,transpose(T[2])),strict=True):Path(f'DPS48-NONPALETTE-PAIR-{prefix}-{k}-{j}.slp').write_text(fmt(U))
        Z.update(total=sum(sum(info(A).values())for A in T)+32,tensor_ok=True)
    Path(f'DPS48-NONPALETTE-PAIR-{prefix}-{k}-policy{pol}.json').write_text(json.dumps(Z,indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))

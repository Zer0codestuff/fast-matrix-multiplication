"""Join commuting A/C pair-kernel gauges before exact common-factor compression."""
from collections import defaultdict, Counter
from fractions import Fraction as F
from pathlib import Path
import json,sys
from C22_pair_optimize import BASE,PRIMES,external_scan,wire_read,raw_rows,partition,plan,inverse
from C22_affine_gauge import affected,collect,lower
from lita_exact_block_rank import dense,normalize,add,block,compress,write

def shifts(D,axis,V,P,R):
    X=[R[i][1] for i in P]
    U=inverse([R[i][0] for i in P]);assert U is not None
    V=[{} for _ in X]
    for i,c in enumerate(zip(*U)):
        for p,B in zip(c,X):
            if p:add(V[i],B,p)
    return V

def weighted(W,V,fac):
    for k,H in zip(W,V):
        if k:add(fac,H,-k)
    return normalize(fac)

def apply(D,C,QA,QC):
    Y=[];dead=[]
    for i,((w,a,b,c),(v,Cw)) in enumerate(zip(D,C)):
        A,wa=normalize({k:z*w-v.get(k,0) for k,z in dense(a).items()} | {k:-vv for k,vv in v.items() if k not in dense(a)}) if v else (a,w)
        Cz,wc=weighted(Cw,QC,{k:z*w for k,z in dense(c).items()}) if Cw else (c,w)
        if not wa or not wc:dead.append(i);continue
        Y.append((wa*wc/w,A,b,Cz))
    return Y,dead

def run():
    f=BASE/'22x28x28_m9129_C22_target_r3_from9130.txt.gz'
    S,D=wire_read(f);V,_,W=external_scan(f,D); x,=V
    pts,L,_=affected(D,0,x);q=collect(pts,L);Z=raw_rows(D,2,W)
    print('gauge prospects',len(q),flush=True)
    PP=partition(Z);cells=list(PP.values());top=plan(D,2,W,22)
    bc=defaultdict(list)
    for u,L in PP.items():bc[u[0]].append(L)
    print('C cells',len(cells),'directions',[(str(u),len(v),Counter(map(len,v))) for u,v in bc.items()], 'pivots',top[:10],flush=True)
    # Model actual affected blocks after A update. Then vary C without rewriting
    # unaffected blocks. A⊗B pair columns depend only on A shifts, hence this
    # grouping is independent of the C gauge parameters.
    QAs=[]
    for score,qA,h,z in q[:48]:
        if score<3:break
        QA=dict(qA);Ap={};A0=[];g=defaultdict(list);deadA=set()
        for i,(w,a,b,c) in enumerate(D):
            if i in x:
                fac={k:z*w for k,z in dense(a).items()};add(fac,QA,-x[i]);a,wa=normalize(fac)
            else:wa=w
            if not wa:deadA.add(i);A0.append(None);continue
            A0.append((wa,a,b,c));g[a].append(i)
        candidates=[]
        for _,P in top:
            QC=shifts(D,2,W,P,Z);Y={};lost=set()
            for i,(coeff,f) in Z.items():
                f=f.copy();C,wc=weighted(coeff,QC,f);Y[i]=(C,wc)
                if not wc:lost.add(i)
            K=sorted(deadA|lost);n=len(D)-len(K);steps=[]
            if n>9125:continue
            iso=[]
            for a,ids in g.items():
                if len(ids)<2:continue
                ids=[i for i in ids if i not in lost];R=[]
                for i in ids:
                    w0,aa,b,c=A0[i];cc,wc=Y.get(i,(c,D[i][0]));R.append((w0*wc/D[i][0],aa,b,cc))
                if len(R)<2:continue
                rc=block(R,0)
                if len(rc)<len(R):n-=len(R)-len(rc);steps.append([ids,len(rc)])
                if score>=3 and n<=9124 and any(i in Z for i in ids):iso.append((ids,len(R),len(rc)))
            info=dict(rank=n,Apoint=[(i,str(v)) for i,v in qA],C_pivots=P,dead=K,blocks=steps)
            if not QAs or n<min(v['rank'] for v in QAs):print('BEST',score,h,z,info,flush=True)
            QAs.append(info)
            if n<9124:
                R=[]
                for i,r in enumerate(A0):
                    if i in deadA or i in lost:continue
                    w,a,b,c=r;c,wc=Y.get(i,(c,D[i][0]));R.append((w*wc/D[i][0],a,b,c))
                T,logs=compress(R);assert len(T)<=n
                name=f'22x28x28_m{len(T)}_C22_joint_affine_Q.txt.gz';write(BASE/name,S,T)
                info.update(output=name,compression=logs);break
        if QAs and QAs[-1]['rank']<9124:break
    with (BASE/'C-FMM-24-joint-affine-search.json').open('x') as out:json.dump(QAs,out,indent=2);out.write('\n')

if __name__=='__main__':run()

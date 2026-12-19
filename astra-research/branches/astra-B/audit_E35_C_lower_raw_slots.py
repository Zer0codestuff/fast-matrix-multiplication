"""Independent exact one-defect C lower packets and B boundary19 homogeneous ray checks."""
from pathlib import Path
import gzip,sys,json
from materialize_E35_one_defect_C_lower_staircase import load,read,factor
from install_E51_column_aggregate import norm

def run(names):
 J=[]
 for name in names:
    p=Path(name);T=json.loads(p.with_name(p.name.removesuffix('.txt.gz')+'-tags.json').read_text());I={(k,tuple(v),r):j for j,(k,v,r)in enumerate(T)}
    with gzip.open(p,'rt')as f:S,r=load(f);U=tuple(read(l)for l in f)
    d=S[0]//2;X=d*2;L=d-1;n=X+1;assert S==(X,n,n)
    flat=lambda A:norm(tuple((i,x)for i,x in sorted(A.items())if x))[0]
    def rho(j,t):return {t+j:1} if j<L else {t+i:(1 if i==L else -1)for i in range(d)}
    def add(A,B):return {i:A.get(i,0)+B.get(i,0)for i in A.keys()|B.keys()}
    def eq(k,t,Lf,Rf):
        q=I[t];Z=factor(U[q][1][k],S[(k+1)%3]);assert Z==(flat(Lf),flat(Rf)),(d,k,t,Z,flat(Lf),flat(Rf));return q
    C=[];B=[]
    for h in range(d):
        B.append(eq(1,('boundary',(h,),19),rho(h,0),{X:1}))
        if not (1<=h<L and h!=2):continue
        cf={d:1,d+h:-1};B.append(eq(1,('column',(h,0),5),{X:1},{h:1,L:1,d+h:-1,X:1}))
        for i in range(d):
            if i!=h:
                C.append(eq(2,('edge',(h,i),1),cf,rho(i,d)));C.append(eq(2,('edge',(h,i),4),cf,add(rho(i,d),rho(h,d))));C.append(eq(2,('column',(h,i),5),cf,rho(i,d)))
        for t in (2,4):C.append(eq(2,('vert',(h,),t),cf,rho(h,d)))
        C.append(eq(2,('column',(h,d),5),cf,{2*d-1:1}));C.append(eq(2,('boundary',(h,),16),cf,{2*d-1:1}))
    R=dict(shape=S,d=d,rank=r,raw_C_slots=len(C),raw_B_slots=len(B),overlap_of_tested_tags=len(set(C)&set(B)),source=p.name);J.append(R);print(R,flush=True)
 Path('B-E35-C-LOWER-RAW-SLOTS.json').write_text(json.dumps(J,indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1:])

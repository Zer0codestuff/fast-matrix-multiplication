"""Audit all exact one-leg cocoons for a lower rank of their two-leg aggregate."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from pathlib import Path
import gzip,sys,json,time
HERE=Path(__file__).resolve().parent
E=HERE.parent/'astra-E';sys.path.insert(0,str(E))
from merge_weighted_pairs_exact import load,read,norm
from scout_E43_local_multicolor_pair import eliminate

def run(path):
    start=time.monotonic();P=65521
    with gzip.open(path,'rt') as s:
        S,n=load(s);Q=tuple(read(l) for l in s)
    tpath=path.with_name(path.name.removesuffix('.txt.gz')+'-tags.json');tags=json.loads(tpath.read_text()) if tpath.exists() else None
    shapes=[];all_examples=[]
    for j in range(3):
        H=defaultdict(list)
        for i,(w,F0) in enumerate(Q):
            X,s=norm(F0[j]);H[X].append((i,s*w))
        G=[J for J in H.values() if len(J)>1];a,b=(j+1)%3,(j+2)%3;metrics=Counter();examples=[]
        for U in G:
            h=len(U);X={i:dict(Q[i][1][a]) for i,_ in U};Y={i:dict(Q[i][1][b]) for i,_ in U};rx,ry=(eliminate(W,P)[0] for W in (X,Y))
            if rx==ry==h:
                metrics['full_pair_ranks_modP']+=1
                continue
            LX,LY=[eliminate(W)[0] if r<h else h for W,r in ((X,rx),(Y,ry))]
            if LX==LY==h:
                metrics['modular_false_deficit']+=1
                continue
            row_matrix=defaultdict(lambda:defaultdict(F))
            for i,w in U:
                for u,v in X[i].items():
                    for p0,t in Y[i].items():row_matrix[p0][u]+=w*t*v
            columns={j:{i:w for i,w in V.items() if w} for j,V in row_matrix.items()};r0,ker=eliminate(columns);assert r0<=min(LX,LY)<h
            metrics['deficient_groups']+=1;metrics['saving_if_all_groups_on_this_leg']=metrics.get('saving_if_all_groups_on_this_leg',0)+h-r0
            row=dict(mode=j,size=h,rankA=LX,rankB=LY,combined_rank=r0,terms=[i for i,w in U],tags=[tags[i] for i,w in U] if tags else None);examples.append(row);all_examples.append(row)
        shapes.append(dict(leg=j,group_sizes=dict(Counter(len(J) for J in G)),metrics=dict(metrics),deficits=examples));print(j,len(G),dict(metrics),'sample',examples[:2],flush=True)
    out=dict(artifact=path.name,shape=S,initial_rank=n,scope='same normalized exact leg vectors; full factor column ranks cert via F65521; exact Q aggregate certificates for any deficit',per_leg=shapes,seconds=time.monotonic()-start)
    (HERE/f'B-COMMON-FACTOR-RANK-{path.name.removesuffix(".txt.gz")}.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':run(Path(sys.argv[1]))

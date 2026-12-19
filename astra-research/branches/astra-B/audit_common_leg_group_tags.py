"""Recover actual tagged parent supports and exact left/right dependencies."""
from pathlib import Path
from collections import defaultdict
from fractions import Fraction as F
import gzip,sys,json
from compress_projected_common_leg import one,coords
from install_E51_column_aggregate import load,read,norm

def run(cert):
 J=json.loads(Path(cert).read_text());p=Path(J['source']);refs=[p.with_name(p.name.removesuffix('.txt.gz')+'-tags.json'),Path('../astra-E')/(p.name.removesuffix('.txt.gz')+'-tags.json')];raw=json.loads(next(a for a in refs if a.is_file()).read_text());remaining=[i for i in range(J['source_rank'])if i not in set(J['dropped'])];assert len(remaining)==J['rank']
 with gzip.open(J['archive'],'rt')as f:S,r=load(f);U=list(map(read,f));assert r==len(U)
 ids=tuple((i,)for i in remaining);V=[]
 for leg in range(3):
    H=defaultdict(list)
    for i,(w,W)in enumerate(U):
        a,g=norm(W[leg]);Q=list(W);Q[leg]=a;H[a].append((i,(w*g,tuple(Q))))
    P={};keep=set();N=[];NI=[]
    for a,G in H.items():
        if len(G)<2:continue
        Y=one([r for _,r in G],leg)
        if Y is None:continue
        old=[i for i,w in G];I=[q for i in old for q in ids[i]];allidx=tuple(sorted(set(I)));N0=[]
        for k in range(3):
            if k==leg:continue
            B,C=coords([W[k]for _,(w,W)in G]);N0.append(dict(leg=k,dimension=len(B),coordinates=[[(i,str(x))for i,x in R.items()]for R in C]))
        V.append(dict(leg=leg,common=a,rank_before=len(old),rank_after=len(Y),member_indices=old,source_tag_lineages=[[raw[q]for q in ids[i]]for i in old],exact_factor_coordinates=N0))
        P[old[0]]=(Y,allidx);keep.update(old)
    for i,t in enumerate(U):
        if i not in keep:N.append(t);NI.append(ids[i])
        elif i in P:
            Z,X=P[i];N.extend(Z);NI.extend(X for z in Z)
    U=N;ids=tuple(NI)
 Out=dict(source=J['archive'],source_rank=r,replayed_rank=len(U),group_count=len(V),groups=V)
 f=Path(J['archive'].removesuffix('.txt.gz')+'-tagged-common-leg-groups.json');f.write_text(json.dumps(Out,indent=2)+'\n')
 print({k:v if k!='groups'else [(u['leg'],u['rank_before'],u['rank_after'],u['source_tag_lineages'])for u in v]for k,v in Out.items()},flush=True)
if __name__=='__main__':
 for p in sys.argv[1:]:run(p)

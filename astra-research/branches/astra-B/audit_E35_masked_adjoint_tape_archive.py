"""Independent exact replay of all three bilinear maps from a factored output tape."""
from pathlib import Path
from itertools import product
import gzip,json,hashlib,sys,time
from audit_E35_compiled_tape import replay
from install_E51_column_aggregate import load,read,normalize

def run(path):
 p=Path(path);t0=time.monotonic()
 with gzip.open(p,'rt')as f:J=json.load(f)
 rank=J['products'];S=tuple(J['shape']);A,B=map(replay,(J['A'],J['B']));D=J['out'];alive=[i for i,j in enumerate(D['outputs'])if j];assert set(range(len(D['outputs'])))-set(alive)==set(J['masks'][2])
 out,ops,_=replay(dict(D,outputs=[D['outputs'][i]for i in alive]));C=[{}for _ in range(rank)]
 for i,(s,V)in zip(alive,out,strict=True):
    for j,x in V:C[j][i]=s*x
 Cs=[normalize(V)for V in C];assert D['n']==rank and len(A[0])==len(B[0])==rank
 a=p.with_name(J['source_archive']);h=hashlib.sha256();n=0
 with gzip.open(a,'rb')as f:
    header=f.readline();h.update(header);assert header.decode().strip()==' '.join(map(str,('FMMQ1',*S,rank)))
    for i,line in enumerate(f):
        h.update(line);w,V=read(line.decode());Q=(A[0][i],B[0][i],Cs[i]);z=Q[0][0]*Q[1][0]*Q[2][0]
        assert z==w and all(tuple(G)==tuple(U[1])for G,U in zip(V,Q,strict=True)),i
        n+=1
 assert h.hexdigest()==J['source_archive_digest'] and n==rank
 T=[A[1],B[1],ops];assert all(x.get(k,0)==y.get(k,0)for x,y in zip(T,J['counts'],strict=True)for k in('A','S'));cost=sum(sum(x.values())for x in T);assert cost==J['linear']
 O=dict(shape=S,products=rank,linear=cost,verified_factors=3*rank,counts=T,physical_unmasked_outputs=len(alive),seconds=time.monotonic()-t0,scope='independent exact expansion of the archived forward A/B and factored reverse output maps, all normalized factors/weights compared to the independently Brent-verified archive')
 p.with_name(p.name.removesuffix('.json.gz')+'-independent-audit.json').write_text(json.dumps(O,indent=2)+'\n');print(O,flush=True)
if __name__=='__main__':run(sys.argv[1])

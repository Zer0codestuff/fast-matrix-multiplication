"""Scout dual long-axis direction pairs for simultaneous A-input/C-output band holes."""
from pathlib import Path
from collections import defaultdict,Counter
from fractions import Fraction as F
import sys,time,json,gzip
from scout_band_hole_rankone import factor,Echelon
from install_E51_column_aggregate import load,read
HERE=Path(__file__).resolve().parent

def run(name,cap):
    start=time.monotonic();pa=Path(name)
    with gzip.open(pa,'rt')as f:S,r=load(f);U=tuple(read(l)for l in f)
    d=S[0]//2;assert S==(2*d,2*d,2*d+1)
    tf=pa.with_name(pa.name.removesuffix('.txt.gz')+'-tags.json')
    tags=json.loads(tf.read_text());Ti={(k,tuple(v),z):i for i,(k,v,z)in enumerate(tags)}
    G=defaultdict(list);H=defaultdict(list)
    for i,(w,W) in enumerate(U):
        z=factor(W[1],S[2])
        if z:G[z[1]].append((z[0],i))
        z=factor(W[2],S[0])
        if z:H[z[0]].append((z[1],i))
    def info(D):
        O=[]
        for v,T in D.items():
            B=Echelon();J=[]
            for u,i in sorted(T,key=lambda q:(len(q[0]),q[0],q[1])):
                if len(J)<cap and B.add(u):J.append(u)
            K=[i for u,i in T if not B.reduce(u)]
            O.append((v,J,K,len(T)))
        return sorted(O,key=lambda Q:(-len(Q[2]),-Q[3],Q[0]))
    G2,H2=info(G),info(H)
    witness=[]
    for a,z,u,t in G2[:60]:
        A=dict(a)
        for b,y,v,s in H2[:60]:
            c=sum(A.get(i,0)*w for i,w in b)
            overlap=len(set(u)&set(v))
            witness.append(dict(output_row_direction=a,input_row_covector=b,dot=c,out_rank_saving=len(u),in_rank_saving=len(v),combined_saving=len(u)+len(v)-overlap,overlap=overlap,out_column_basis=z,in_column_basis=y,output_terms=u,input_terms=v))
    witness.sort(key=lambda t:(-t['combined_saving'],-t['out_rank_saving']))
    out=dict(d=d,source_rank=r,source=name,cap=cap,output_groups=len(G2),input_groups=len(H2),best=[next(t for t in witness if bool(t['dot'])==a)for a in [False,True]],secs=time.monotonic()-start)
    (HERE/f'B-E35-TWO-INCIDENT-BAND-SCOUT-d{d}-cap{cap}.json').write_text(json.dumps(out,indent=2)+'\n')
    print({k:v if k!='best'else [{u:w for u,w in d.items()if u not in ('out_column_basis','in_column_basis','output_terms','input_terms')}for d in v]for k,v in out.items()},flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]))

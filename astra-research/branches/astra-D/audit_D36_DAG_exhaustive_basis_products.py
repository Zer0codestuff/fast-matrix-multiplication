"""Standalone bilinear DAG correctness on every elementary pair, bypassing factor data."""
from pathlib import Path
import json,sys,hashlib

def eval(D,src):
 assert len(src)==D['source_inputs']
 L=[0,*src]
 for a,b in D['gates_signed_binary_adds']:
    assert a and b and max(abs(a),abs(b))<len(L)
    L.append((L[a]if a>0 else -L[-a])+(L[b]if b>0 else -L[-b]))
 return [L[x]if x>=0 else -L[-x]for x in D['outputs_signed_refs']]

def basis(n):
 return [[int(i==j)for i in range(n)]for j in range(n)]

def run(P,O):
 raw=P.read_bytes();J=json.loads(raw);Z=[]
 for q in J['schemes']:
    D=q['stages'];assert len(D)==3 and D[0]['source_inputs']==49 and D[1]['source_inputs']==63 and D[2]['source_inputs']==313
    U=[eval(D[0],x)for x in basis(49)];V=[eval(D[1],x)for x in basis(63)]
    assert all(len(x)==313 for x in U+V)
    for i,a in enumerate(U):
      ri,rj=divmod(i,7)
      for j,b in enumerate(V):
       sj,sk=divmod(j,9)
       Z0=eval(D[2],[u*v for u,v in zip(a,b,strict=True)])
       assert len(Z0)==63
       want=[0]*63
       if rj==sj:want[sk*7+ri]=1
       assert Z0==want,(q['source'],i,j)
    k=[len(s['gates_signed_binary_adds'])for s in D];assert sum(k)==q['linear_additions']
    R=dict(scheme=q['source'],elementary_input_pairs=49*63,exact_output_coefficients=49*63*63,signed_add_counts=k,total_additions=sum(k),multiplications=313)
    print(R,flush=True);Z.append(R)
 O.write_text(json.dumps(dict(dag=P.name,dag_sha256=hashlib.sha256(raw).hexdigest(),scheme_results=Z),indent=2)+'\n')

if __name__=='__main__':run(Path(sys.argv[1]),Path(sys.argv[2]))

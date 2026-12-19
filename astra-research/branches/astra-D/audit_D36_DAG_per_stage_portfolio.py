"""Combine independently valid stage DAGs only for literally identical factor schemes."""
from pathlib import Path
import json,sys,hashlib
from audit_D36_ternary313_linear_DAG import expand
from verify_tensor import read,check

def run(root,output,paths):
 A=json.loads(root.read_text());targets=[A['u'],A['v'],[list(t)for t in zip(*A['w'],strict=True)]];M=[None]*3
 for p in paths:
   J=json.loads(p.read_text())
   for q in J.get('schemes',[]):
      if 'stages'not in q:continue
      # Coefficient verification itself is the equality test, even when source paths differ.
      if any(expand(S)!=U for S,U in zip(q['stages'],targets,strict=True)):continue
      for i,S in enumerate(q['stages']):
         if M[i] is None or S['additions']<M[i][0]['additions']:
             M[i]=S,p.name,q['source']
 assert all(M)
 shape,T,_,_,sha=read(root);p=check(shape,T,'ZT');assert p['active_products']==313 and p['violations']==0
 Z=[k[0]for k in M];src=[(k[1],k[2])for k in M]
 O=dict(model="Explicit signed binary additions/subtractions; zero, sign and aliases are free; no hidden scalar operations.",schemes=[dict(source=str(root),source_sha256=sha,multiplications=313,stages=Z,stage_sources=src,naive_direct_additions=p['naive_additions_total'],linear_additions=sum(q['additions']for q in Z))])
 output.write_text(json.dumps(O,indent=2)+'\n');print([q['additions']for q in Z],src,O['schemes'][0]['linear_additions'],flush=True)
if __name__=='__main__':run(Path(sys.argv[1]),Path(sys.argv[2]),list(map(Path,sys.argv[3:])))

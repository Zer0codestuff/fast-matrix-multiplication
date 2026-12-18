"""Independent end-to-end execution of the signed integer DAGs."""
import argparse,json,random,hashlib
from pathlib import Path

def run(D,inputs):
 assert len(inputs)==D['source_inputs'];A=[0]+list(inputs)
 def val(i):return A[i] if i>=0 else -A[-i]
 for u,v in D['gates_signed_binary_adds']:
    assert u and v and max(abs(u),abs(v))<len(A)
    A.append(val(u)+val(v))
 return [val(i) for i in D['outputs_signed_refs']]

def main():
 p=argparse.ArgumentParser();p.add_argument('DAG',type=Path);p.add_argument('out',type=Path);p.add_argument('--trials',type=int,default=80);a=p.parse_args();b=a.DAG.read_bytes();Z=json.loads(b);Q=[];g=random.Random(74118582)
 for W in Z['schemes']:
    P=json.loads(Path(W['source']).read_bytes());m,n,k=P['n'];D=W['stages'];assert [d['stage'] for d in D]==[0,1,2]
    for i in range(a.trials):
       if i%4==0:
          A=[(i==j)*(i+1) for j in range(m*n)];B=[((i+4)% (n*k)==j)*(-i-2) for j in range(n*k)]
       else:A=[g.randrange(-10**12,10**12) for _ in range(m*n)];B=[g.randrange(-10**12,10**12) for _ in range(n*k)]
       U=run(D[0],A);V=run(D[1],B);assert len(U)==len(V)==P['m'];C=run(D[2],[u*v for u,v in zip(U,V)]);
       assert [[C[j*m+i] for j in range(k)] for i in range(m)]==[[sum(A[i*n+l]*B[l*k+j] for l in range(n)) for j in range(k)] for i in range(m)]
    nadd=sum(len(d['gates_signed_binary_adds']) for d in D);assert nadd==W['linear_additions'];Q.append(dict(scheme=W['source'],products=P['m'],verified_additions=nadd,exact_integer_matrix_trials=a.trials))
 with a.out.open('x') as q:json.dump(dict(DAG=a.DAG.name,DAG_SHA256=hashlib.sha256(b).hexdigest(),results=Q),q,indent=2);q.write('\n')
 print(Q,flush=True)
if __name__=='__main__':main()

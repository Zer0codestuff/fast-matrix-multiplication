"""Freeze known integer leaves; all two-level width differences and exact unimodular profiles."""
from pathlib import Path
from itertools import permutations
import sys,json,time,subprocess
D=Path(__file__).resolve().parent
RAW=D.parents[2]/'.local/ref/renew'

def run(N):
 t=time.perf_counter()
 Z=[(a,b,c)for a in range(1,N+1)for b in range(a,N+1)for c in range(b,N+1)]
 A={}
 def add(q,r,n):
    if not r or len(q)!=3:return
    q=tuple(sorted(map(int,q)))
    if q not in A or A[q][0]>r:A[q]=(r,n)
 for k,x in json.loads((RAW/'perminov.json').read_text()).items():
    for s,r in x['ranks'].items():
      if s in ('Z','ZT'):add(k.split('x'),int(r),'Perminov Z')
 for d in json.loads((RAW/'solven.json').read_text())['schemes']:
    if 'Z'in d['fields']and not d.get('commutative')and not d.get('border'):add(d['format'],d['rank'],'Solven Z')
 for d in json.loads((RAW/'solven_docs_cited-bounds.json').read_text())['entries']:
    if 'Z'in d['field'].split('/')and not d.get('commutative') and not d.get('border'):add(d.get('format',[]),d.get('rank'),'cited Z')
 for d in json.loads((RAW/'avivorly_matmulcatalog-index.json').read_text())['schemes']:
    if d['class']in ('Z','ZT','integer'):add(d['format'],d['rank'],'Orly Z')
 add((7,7,9),313,'A209')
 def closure(r):
    s=''.join(f'{a} {b} {c} {x} 1\n'for (a,b,c),x in r.items())
    P=subprocess.run([str(D/'audit_E_close.run'),str(N),'pad','allranks'],input=s,text=True,stdout=subprocess.PIPE,check=True)
    return {tuple(q[:3]):q[3]for q in json.loads(P.stdout)}
 K=closure({q:r for q,(r,s)in A.items()});X=K
 for name,W in [('integer-closure-base',K)]:
    Path(f'audit_D51_{name}-cap{N}.txt').write_text(' '.join(str(W[q])for q in Z)+'\n')
 J=json.loads((D/'audit_D51_integral_mask_tables_result.json').read_text());S=[];C=[]
 for r in J:
    m=r['source'];Q=m['shape'];k=m['rank']
    for p in permutations(range(3)):
      q=[Q[i]for i in p];S.append((r['source_id'],p,q,k))
      C.append(' '.join(map(str,(*q,k,len(S)-1))))
      for j in p:
       for V in r['flags'][j]:C.append(str(len(V))+' '+' '.join(str(v)+' '+str(i)for i,(v,g)in enumerate(V)))
 tail='\n'.join(C)+'\n';allW={};rounds=[]
 for h in range(10):
    head=f'{N} {len(S)} {N}\n'+' '.join(str(X[q])for q in Z)+'\n'
    cmd=subprocess.run([str(D/(sys.argv[2] if len(sys.argv)>2 else 'audit_D51_integral_full_two_level.run'))],input=head+tail,text=True,stdout=subprocess.PIPE,check=True)
    W=[]
    for a,b,c,b0,n,j,A0,B0,C0,x0,x1,x2,y0,y1,y2,m0,m1,m2,*K0 in json.loads(cmd.stdout):
      assert X[a,b,c]==b0 and n<b0
      i,p,q,k=S[j];x=(x0,x1,x2);y=(y0,y1,y2)
      assert len(K0)==8 and sum(K0)==k
      assert sum(v*X[tuple(sorted(y[j]if z>>j&1 else x[j]for j in range(3)))]for z,v in enumerate(K0))==n
      R=dict(shape=[a,b,c],prior=b0,gauged=n,savings=b0-n,source_id=i,permutation=p,outer_shape=q,small_widths=x,large_widths=y,large_counts=(m0,m1,m2),flags=(A0,B0,C0),leaf_profile=K0)
      allW[a,b,c]=R;W.append(R)
    rounds.append(dict(round=h+1,direct=len(W),seconds=time.perf_counter()-t))
    print(rounds[-1],flush=True)
    if not W:break
    for z in W:A[tuple(z['shape'])]=(z['gauged'],'integer two-level exact')
    X=closure({q:r for q,(r,s)in A.items()})
    Path(f'audit_D51_integer-closure-after-round{h+1}-cap{N}.txt').write_text(' '.join(str(X[q])for q in Z)+'\n')
 assert not rounds[-1]["direct"],"closure did not stabilize"
 Path(f'audit_D51_integer-closure-two-level-cap{N}.txt').write_text(' '.join(str(X[q])for q in Z)+'\n')
 O=dict(cap=N,scope='Z/ZT fixed public catalogue atom bounds plus A209, GLp(Z) paired prefixes, all widths, with same ordinary closure each round',sources=len(J),rounds=rounds,direct=len(allW),closed_improved=sum(X[q]<K[q]for q in Z),recipes=list(allW.values()))
 Path(f'audit_D51_integer_full_two_levels_cap{N}_result.json').write_text(json.dumps(O,indent=2)+'\n')
 print({k:v if k!='recipes'else v[:2]for k,v in O.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))

"""Re-derive exact closure recipe for three F17 fallback leaves."""
from pathlib import Path
import json,subprocess
from E45_adaptive_outer_scan import D,base,outer
p=Path(__file__).parent
def run():
  N=20;base(N);A=D.run();O,M=outer()
  footer=[]
  for Q,L,i,pi in O:
      footer.append(' '.join(map(str,(*Q,len(L),i))));footer.extend(' '.join(str(t) for a in q for t in a) for q in L)
  goals=['8x16x16','9x16x16','16x16x18']
  ledger=[]
  for depth in range(8):
      r=subprocess.run([str(p/'E45_adaptive_outer.run')],input=f'{N} {len(O)}\n'+' '.join(str(A[a,b,c])for a in range(1,N+1)for b in range(a,N+1)for c in range(b,N+1))+'\n'+'\n'.join(footer)+'\n',text=True,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,check=True)
      old=A;RR=[]
      for a,b,c,b0,n,j,A0,B0,C0,*K in json.loads(r.stdout):
          name='adaptive-'+str(depth)
          F,L,i,pi=O[j]
          RR.append(dict(shape=(a,b,c),rank=n,prior=b0,src=M[i],orientation=pi,fmt=F,mask=(A0,B0,C0),leaf_counts=K,leaves=[(q,A[q])for q in []]))
          D.A.put(name,(a,b,c),n)
      if not RR:break
      A=D.run();ledger.append(RR)
      print(depth,len(RR),[(g,A[tuple(map(int,g.split('x')))])for g in goals],flush=True)
  T={k:v for k,v in D.A.tables.items()if 'permissive' not in k}
  text=''.join(f'{a} {b} {c} {v} {i}\n'for i,(k,V)in enumerate(sorted(T.items()),1)for (a,b,c),v in V.items())
  q=subprocess.run([str(p.parent/'astra-D'/'audit_E_close.run'),str(N),'pad',*goals],input=text,text=True,stdout=subprocess.PIPE,check=True)
  J=json.loads(q.stdout);J['sources']={i:k for i,k in enumerate(sorted(T),1)};J['adaptive_ledger']=ledger
  (p/'F19-F17-LEAF-PROVENANCE.json').write_text(json.dumps(J,indent=2)+'\n')
  print({k:v for k,v in J.items()if k not in ('adaptive_ledger','sources')},flush=True)
if __name__=='__main__':run()

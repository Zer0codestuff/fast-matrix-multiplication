"""Lossless GF2 screen, GF32749 independence certificates, then exact rank."""
from pathlib import Path
from collections import Counter
import json,sys,subprocess
from flint import nmod_mat,fmpq_mat
from E80_smirnov_336_exact_flip import native
P=Path(__file__).parent
def run(cap):
   Q,T,src=native(22)
   Z=[[list(t[k])for t in T]for k in (1,2,3)];assert all(isinstance(z,int) for W in Z for v in W for z in v)
   assert max(len(v)for W in Z for v in W)<=24
   p0=32749
   rows=[[sum((a%2)<<j for j,a in enumerate(v))for v in W]for W in Z]
   J=dict(tried=Counter(),all_mode_deficient_subsets=[])
   V=subprocess.Popen([str(P/'E99_short_packet_candidates35.run')],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=10000)
   V.stdin.write(str(cap)+'\n'+'\n'.join(' '.join(map(str,v))for v in rows)+'\n')
   rows3=[[q for v in W for q in (sum((a%3==1)<<j for j,a in enumerate(v)),sum((a%3==2)<<j for j,a in enumerate(v)))]for W in Z]
   V.stdin.write('\n'.join(' '.join(map(str,v))for v in rows3)+'\n')
   V.stdin.close()
   for raw in V.stdout:
      ids=tuple(map(int,raw.split()));n=len(ids)
      J['tried'][n]+=1
      L=[[W[a]for a in ids] for W in Z]
      for v in L:
         if nmod_mat(v,p0).rank()==n:break
      else:
         q=[fmpq_mat(v).rank()for v in L]
         if all(x<n for x in q):J['all_mode_deficient_subsets'].append(dict(ids=ids,span=q))
      if sum(J['tried'].values())%250000==0:print(J['tried'],len(J['all_mode_deficient_subsets']),flush=True)
   assert V.wait()==0
   J['all_mode_deficient_subsets'].sort(key=lambda t:(len(t['ids']),t['ids']))
   (P/f'E99-SMIRNOV-336-ALL-DEFICIENT-THROUGH-{cap}.json').write_text(json.dumps(J,indent=2)+'\n')
   print(J['tried'],len(J['all_mode_deficient_subsets']),flush=True)
if __name__=='__main__':run(int(sys.argv[1]))

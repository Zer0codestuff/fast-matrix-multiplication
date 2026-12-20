"""Look for original eight-product subsets that are a disguised 2×2×2 tile."""
from pathlib import Path
from collections import Counter,defaultdict
from itertools import product,combinations
import json,time,sys,subprocess
from flint import fmpq,fmpq_mat,nmod_mat
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod,pv,cols0
from F175_r45_independent_receiver_atlas import p

def run(name,field,k,ceil):
 tt=time.perf_counter();q,T=get(name);D=[q[j]*q[(j+1)%3]for j in range(3)];n=len(T);Z=list(zip(*T,strict=True))
 pr=251 if field=='Q'else 2;A0=[[rational_mod(w,pr)for X in L for w in X]for L in Z]
 txt=f'{k} {n} '+' '.join(map(str,D))+'\n'+'\n'.join(' '.join(map(str,U))for U in A0)+'\n'
 path=p/('F297_low_dimensional_packets.run'if field=='Q'else 'F297_binary_low_dimensional_packets.run')
 data=json.loads(subprocess.check_output([path,str(ceil)],input=txt,text=True))
 print('finite subsets',field,k,'ceiling',ceil,'eligible',data['all_defective'],'prefixes',data['counts'],time.perf_counter()-tt,flush=True)
 O=[];ct=Counter()
 for S in data['simultaneous_defects']:
    if field=='Q':
      L=[fmpq_mat(D[j],len(S),[Z[j][i][u]for u in range(D[j])for i in S])for j in range(3)];r=[V.rank()for V in L]
      if max(r)>ceil:ct['mod rank artifact']+=1;continue
      X=[rows(V,ys(V.transpose())).transpose().tolist()for V in L]
      A,B,C=r; W=[fmpq_mat(B,C)for j in range(A)]
      for R in zip(*X,strict=True):
         for i,x in enumerate(R[0]):
           if x:
             for j,l in product(range(B),range(C)):W[i][j,l]+=x*R[1][j]*R[2][l]
      table=Counter()
      if r==[4]*3:
         for a in product(range(-1,2),repeat=4):
           if not any(a):continue
           M=sum((w*r0 for w,r0 in zip(a,W)if w),fmpq_mat(4,4));table[M.rank()]+=1
         m=dict(slots=S,ranks=r,slice_ranks=table)
         if not table[1]and not table[3]:O.append(m);print(m,flush=True)
    else:
      L=[nmod_mat(D[j],len(S),[rational_mod(Z[j][i][u],2)for u in range(D[j])for i in S],2)for j in range(3)];r=[V.rank()for V in L]
      X=[cols0(V.transpose(),pv(V.transpose()),2).tolist()for V in L]
      A,B,C=r;W=[nmod_mat(B,C,2)for j in range(A)]
      for R in zip(*X,strict=True):
         for i,x in enumerate(R[0]):
           if x:
             for j,l in product(range(B),range(C)):W[i][j,l]=(int(W[i][j,l])+int(R[1][j])*int(R[2][l]))%2
      table=Counter()
      if r==[4]*3:
         for a in product(range(2),repeat=4):
           if not any(a):continue
           M=sum((r0 for w,r0 in zip(a,W)if w),nmod_mat(4,4,2));table[M.rank()]+=1
         m=dict(slots=S,ranks=r,slice_ranks=table)
         if dict(table)=={2:9,4:6}:O.append(m);print(m,flush=True)
    ct[str(r)]+=1
 out=dict(source=name,field=field,arity=k,rank_ceiling=ceil,mod_candidates=data['all_defective'],whole_ranks=ct,strassen_possible=O,seconds=time.perf_counter()-tt,
    scope='All fixed subsets with three exact factor-span dimensions at most ceiling, by mod-prime filtering. A disguised concise MM(2,2,2) has all three dims4, in Q every slice rank even, and in F2 the nine rank2 and six rank4 nonzero A-slices. Positive signature is necessary, not sufficient.')
 (p/f'F297-STRASSEN-PACKET-CENSUS-{field}-{k}-{Path(name).stem}.json').write_text(json.dumps(out,indent=2)+'\n');print({a:b if a!='strassen_possible'else len(b)for a,b in out.items()},flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]))

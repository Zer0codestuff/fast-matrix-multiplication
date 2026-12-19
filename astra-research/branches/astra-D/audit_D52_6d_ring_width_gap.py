"""Numerical GL_Z vs dyadic gauge gap on fixed Smirnov 6D outer-axis context."""
from pathlib import Path
from functools import lru_cache as memo
from sympy import Matrix
import subprocess,json,time,sys
from audit_D38_multilevel_outer_flags import flags,read_atom,E,D0

def run():
 t=time.perf_counter();N=96;mode='expanded_astra'
 G=[(a,b,c)for a in range(1,N+1)for b in range(a,N+1)for c in range(b,N+1)]
 A={k:int(r)for k,r in zip(G,(E/f'E48-rank-table-{mode}-adaptive-cap{N}.txt').read_text().split(),strict=True)}
 J0A={}
 for file in [f'E48-gauged-outer-{mode}-cap{N}.json',f'E49-strassen-unbalanced-{mode}-d10-cap{N}.json',f'E50-all-unbalanced-outer-{mode}-d5-cap{N}.json']:
    for x in json.loads((E/file).read_text())['winners']:
       k,v=(tuple(x['shape']),x['gauged'])if isinstance(x,dict)else(tuple(x[:3]),x[4]);A[k]=min(A[k],v)
       if file.startswith('E50'):J0A[k]=x
 raw=''.join(f'{a} {b} {c} {v} 1\n'for (a,b,c),v in A.items())
 C=subprocess.run([str(D0/'audit_E_close.run'),'96','pad','allranks'],input=raw,text=True,stdout=subprocess.PIPE,check=True)
 A={tuple(r[:3]):r[3]for r in json.loads(C.stdout)}
 D={z.get('file'):z for z in json.load(open(D0.parents[2]/'.local/ref/renew/solven.json'))['schemes']if z.get('file')}
 M=next(q for q in json.loads(Path('audit_D38_multilevel_outer_flags_p4_p6_fast_result.json').read_text())if q['source_id']==14)
 X=M['source'];Q=X['shape'];T=read_atom(Q,D[X['file']]);mask=M['complete_flags'][2];assert all(k[3:]==[0,0]for k,H in mask)
 J=json.loads(Path('audit_D41_retarget_unbalanced_expanded_astra_d5_s12-14-19-20_result.json').read_text())
 targ=[w for w in J['winners']if w['shape']in ([26,52,94],[27,52,94])]
 onlyq='--only-q' in sys.argv
 O=json.loads(Path('audit_D52_6d_ring_width_gap_result.json').read_text()) if onlyq else []
 for label,P in [('Q',None)] if onlyq else [('Z',()),('Z[1/2]',(2,)),('Q',None)]:
   if P is None:S=[(m[:3],g)for m,g in mask]
   else:S,log=flags(T,2,(1,2,3),unit_primes=P)
   R=[{'masks':m,'gauge':g}for m,g in S];Result=[]
   for Y in targ:
      K=tuple(Y['shape']);A1,A2=[Matrix(v)for v in Y['axis_gauges'][:2]];P0=Y['partitions']
      V=[A1.inv()*T0[0]*A2 for T0 in T]
      W=[(A2.inv()*U[1],U[2]*A1)for U in T]
      ext=[]
      for T0,(B,C)in zip(V,W,strict=True):
        a=min(max(P0[0][j]for j in range(3)if any(T0[j,:])),max(P0[0][j]for j in range(3)if any(C[:,j])))
        b=min(max(P0[1][j]for j in range(3)if any(B[j,:])),max(P0[1][j]for j in range(3)if any(T0[:,j])))
        ext.append((a,b))
      Z=[[sum(bool(k>>j&1)for k in u)for j in range(len(T))]for u,p in S]
      h=K[2]
      B=' '.join(map(str,[h,6,len(T),len(Z),*(A[tuple(sorted((a,b,v)))]for a,b in ext for v in range(1,h+1)),*(x for z in Z for x in z)]))
      v,i,*width=map(int,subprocess.check_output([str(D0/'audit_D43_exact_axis_budget_dp.run')],input=B,text=True).split())
      Result.append(dict(shape=K,cost=v,width=width,gauge=R[i]['gauge'],mask=R[i]['masks']))
   Q0=dict(ring=label,maximal_6d_profiles=len(S),targets=Result,elapsed=time.perf_counter()-t)
   O.append(Q0);print({**Q0,'targets':[({k:v for k,v in q.items()if k!='gauge'})for q in Result]},flush=True)
   Path('audit_D52_6d_ring_width_gap_result.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':run()

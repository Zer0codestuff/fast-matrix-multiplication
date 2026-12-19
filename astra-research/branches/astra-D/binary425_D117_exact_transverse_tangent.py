"""Exact rational transverse tangent of the rectangular AlphaEvolve factors."""
from binary425_D116_alphaevolve_jacobian_orbit import J_cols,gauges,Z
from pathlib import Path
import math,json,time
from flint import nmod_mat,fmpz_mat
def main():
 t=time.time(); Q=list(J_cols());G=list(gauges());p=101
 M,rank=nmod_mat(G,p).rref();assert rank==106
 P=[next(j for j in range(len(Q)) if M[i,j])for i in range(rank)]
 assert len(set(P))==106
 I=[i for i in range(len(Q))if i not in set(P)];assert len(I)==1110
 print('begin exact nullspace',len(I),time.time()-t,flush=True)
 M=fmpz_mat([Q[i]for i in I]).transpose()
 K,n=M.nullspace()
 print('nonnull over Q',n,'t',time.time()-t,flush=True)
 assert 0<=n<=6
 N=[]
 for j in range(n):
    w=[0]*len(Q)
    for k,i in enumerate(I):w[i]=int(K[k,j])
    d=math.gcd(*w);assert d
    w=[x//d for x in w]
    if next(v for v in w if v)<0:w=[-x for x in w]
    assert all(sum(x*Q[i][e] for i,x in enumerate(w)if x)==0 for e in range(1600))
    N.append(w)
 R=nmod_mat(N,101).rank() if N else 0
 out={'gauge_pivot_coordinates':P,'coordinates':{'u':[0,8],'v':[8,28],'w':[28,38],'num_terms':32},'gauge_dimension':106,'transverse_dimension_Q':n,'transverse_dimension_mod101_from_primitive_Q':R,'primitive_Q_basis':[[[i,x]for i,x in enumerate(w)if x]for w in N],'max_bits':max((abs(x).bit_length()for w in N for x in w),default=0),'seconds':time.time()-t}
 Path('binary425-D117-alphaevolve-exact-transverse-tangent.json').write_text(json.dumps(out,indent=2)+'\n')
 print('verified',n,'basis sizes',[sum(bool(x)for x in w)for w in N],'coefficient bits',out['max_bits'],flush=True)
if __name__=='__main__':main()

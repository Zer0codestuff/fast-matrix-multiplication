"""Look for a rank-one-spanned hyperplane through the target in its 74-space at nonlinear poles."""
from collections import Counter
from itertools import product,combinations
from random import Random
from flint import fmpq,fmpq_poly,fmpq_mat
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys,null
from F299_stock_268_oblique_crop_completion import merge,canonical
from F318_double_axis_crop_full_B_border_completion import put_exact
from F353_orly74_nonlinear_arc_all_rational_endpoints import primitive
from F175_r45_independent_receiver_atlas import p
import json,time,sys,subprocess
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod

def stack(A,B):return fmpq_mat([a+b for a,b in zip(A.tolist(),B.tolist(),strict=True)])
def study(goal,A0,C0,Astock,tag,cap):
  a,c=len(A0[0]),len(C0[0]);n=len(A0)
  V=fmpq_mat([[A0[g][i]*C0[g][j]for g in range(n)]for i,j in product(range(a),range(c))]);J=ys(V);r=len(J);VX=cols(V,J)
  G=stack(VX,goal);K=ys(G);m=len(K)
  if m!=74:return [],dict(rank=r,combined=m,skip=True)
  C=cols(G,K);I=ys(C.transpose());II=sorted(set(range(a*c))-set(I));PI=rows(C,I).inv();CO=rows(C,II)
  D=PI*rows(goal,I);K0=null(D.transpose())
  pool=[];seen=set();ct=Counter()
  def bank(T,axis):
    for W in T:
       w=canonical(W)[0]
       if w is None or (axis,w)in seen:continue
       seen.add((axis,w));M=fmpq_mat(a*c,a if axis==0 else c)
       for i,j in product(range(a),range(c)):
          if axis==0:M[i*c+j,i]=w[j]
          else:M[i*c+j,j]=w[i]
       Q=PI*rows(M,I);Z=rows(M,II)-CO*Q;E=null(Z);d=E.ncols()
       if d:pool.append((axis,w,E,Q*E));ct[axis,d]+=1
  bank(C0,0);bank(A0,1);bank(Astock,1)
  # Deduplicate lines shared across an A-fixed and a C-fixed fibre.
  H=[]
  for x in pool:
    axis,w,E,Y=x
    I0=tuple(tuple(V)for V in Y.transpose().tolist())
    if Y.ncols()==1:
       can=canonical(I0[0])[0]
       if ('span',can) in seen:continue
       seen.add(('span',can))
    H.append(x)
  rigid=[Q.entries()for axis,w,E,Q in H if Q.ncols()==1];flex=[(axis,w,E,Q)for axis,w,E,Q in H if Q.ncols()>1]
  meta=dict(rank=r,combined=m,tag=tag,dims=[(list(k),v)for k,v in sorted(ct.items())],rigid=len(rigid),flexible=len(flex),normals=0)
  print('pole data',meta,flush=True)
  S0={};rng=Random(358)
  def add(x,tag):
     X=canonical(x)[0]
     if X is not None:S0.setdefault(X,tag)
  def remaining(J):
     W=fmpq_mat([rigid[i]for i in range(len(rigid))if i not in J]);K=K0*null(W*K0)
     for U in K.transpose().tolist():add(U,('remove_rigid',J))
  # Exact low-support normals in the rigid ray basis, using a modular lower
  # certificate to discard full-rank row subsets.
  if len(rigid)==74 and fmpq_mat(rigid).rank()==74:
     U=fmpq_mat(rigid).transpose();Ui=U.inv();M=Ui*D;pr=251
     Y=[rational_mod(w,pr)for w in M.entries()];line=' '.join(map(str,Y))
     for k in range(2,min(cap,6)+1):
        content=f'{k} 74 48 48 48\n'+('\n'.join([line]*3))+'\n'
        r0=json.loads(subprocess.check_output([p/'F334_simultaneous_packet_defects.run'],input=content,text=True))
        before=len(S0)
        for J0 in r0['simultaneous_defects']:
           S=null(rows(M,J0).transpose())
           for z in S.transpose().tolist():
              w=[fmpq(0)]*74
              for i,v in zip(J0,z,strict=True):w[i]=v
              add((fmpq_mat([w])*Ui).entries(),('low_support',J0))
        meta[f'k{k}_mod_candidates']=r0['all_defective'];meta[f'k{k}_exact_extra_normals']=len(S0)-before
  else:
     meta['rigid_rank']=fmpq_mat(rigid).rank()
     remaining(())
     for i in range(len(rigid)):remaining((i,))
     for i,j in combinations(range(len(rigid)),2):remaining((i,j))
  for x in K0.transpose().tolist():add(x,'basis')
  for l,tag0 in S0.items():
      meta['normals']+=1
      F=fmpq_mat([l]);V=[];shape=[]
      for ax,w,E,Q in H:
         v=F*Q
         if Q.ncols()==1 and v[0,0]:continue
         L=null(v);N=Q*L;C0=E*L
         for x,y in zip(N.transpose().tolist(),C0.transpose().tolist(),strict=True):
            V.append(x);shape.append((y,w)if ax==0 else(w,y))
      S=fmpq_mat(V).transpose();J0=ys(S);Z=cols(S,J0);I0=ys(Z.transpose())
      Y=rows(Z,I0).inv()*rows(D,I0)
      if Z*Y!=D:continue
      ans=[[shape[i][0],v,shape[i][1]]for i,v in zip(J0,Y.tolist(),strict=True)];assert len(ans)<=73
      return ans,meta
  return [],meta

def run(name,endpoint,cap):
   X=json.loads((p/name).read_text());S=json.loads((p/endpoint).read_text());q,T=get(X['source']);A,B,C=[[U[j]for U in T]for j in range(3)];n=len(T);a,b,c=[len(U[0])for U in (A,B,C)]
   O=fmpq_mat([[A[g][i]*C[g][j]for g in range(n)]for i,j in product(range(a),range(c))]);B0=fmpq_mat(B);goal=O*B0
   tt=time.perf_counter();R=[]
   for P in X['arc_records']:
      if not P.get('exact'):continue
      tag=P['tag'];L=next(z for z in S['records']if z['tag']==tag);V=[]
      for U in P['numerators'][:n*a]:
         Q=fmpq_poly()
         for i,w in U:Q[i]=fmpq(w)
         V.append(Q)
      W=[primitive(V[g*a:(g+1)*a])for g in range(n)]
      for t,p0,r in L['all_candidates']:
         if p0 is not None or r!=73:continue
         L0=[[u(fmpq(t))for u in V]if t!='None' else [u[max(U.degree()for U in V)]for u in V]for V in W]
         Y,meta=study(goal,L0,C,A,tag,cap);meta['parameter']=t;R.append(meta);print(meta,time.perf_counter()-tt,flush=True)
         if Y:
            Y,_=merge(Y);n0=len(Y);file=f'2x6x8_m{n0}_Q_F360-augmented-pole-span-{tag}.txt.gz';h0=put_exact(q,Y,file);meta.update(archive=file,raw_sha=h0,products=n0);print('FOUND',meta,flush=True)
      (p/'F360-ORLY74-SPARSE-POLE-HYPERPLANES.json').write_text(json.dumps(dict(records=R,source=name,seconds=time.perf_counter()-tt,
       scope='At screened incompatible poles with combined dyad/target span dim74, search rank-one-spanned hyperplanes through target using all available fixed-C and known A-axis fibres inside that 74-space. Finite exact choices of normals; no rank lower global.'),indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1],sys.argv[2],int(sys.argv[3]))

"""Exact whole-pivot matrix redistribution with arbitrary coupled recipient scalar coefficients."""
from pathlib import Path
from itertools import product,combinations,permutations
from collections import Counter,defaultdict
import time,sys,json
from flint import fmpq_mat,fmpq_poly
from F40_cross_group_rank_substitution import cols,rows,rankfactor,null,sha,replay,try_column,ys
from F196_groupwise_row_column_exact_lines import interpolate
from F86_compile_five_stock_sources import exported
from F176_full_tensor_nine_columns_cross_group import unpack,shape_back
from F68_block_channel_transfer_scout import check_q
from compose_E20_exact_rectangular import permute
from F04_materialize_grouped_outer import put
from F175_r45_independent_receiver_atlas import p
from five_cut_transport import ROOT

def pencil(M,P):
    X=fmpq_mat([x+y for x,y in zip(M.tolist(),P.tolist(),strict=True)])
    U=ys(X.transpose())
    Y=fmpq_mat(M.tolist()+P.tolist())
    V=ys(Y)
    A,B=[rows(cols(Z,V),U)for Z in (M,P)]
    H=[A+t*B for t in range(1,min(A.nrows(),A.ncols())+2)]
    rr=[F.rank()for F in H];g=max(rr)
    if not g:return 0,{}
    F=H[rr.index(g)];I=ys(F);J=ys(cols(F,I).transpose());A0=rows(cols(A,I),J);B0=rows(cols(B,I),J)
    f=interpolate([(A0+t*B0).det()for t in range(g+1)])
    assert f
    cases={x:(A+x*B).rank()for x,w in f.roots()if x}
    cases={x:y for x,y in cases.items()if y<g}
    return g,cases

def solve(M,U,Pr,cap=300000):
    m=len(M);t=time.perf_counter();r=[X.rank()for X in M];start=sum(Pr[g][v]for g,v in enumerate(r));best=start;bestx=None;C=Counter();cert=[]
    A=[[U[j,g]for j in range(U.nrows())]for g in range(m)]
    for p0,P in enumerate(M):
       if not r[p0]:continue
       dif=Pr[p0][r[p0]]-Pr[p0][0];B=[]
       for g,L in enumerate(M):
          if g==p0:continue
          k,ex=pencil(L,P);assert k>=r[g]
          nom=Pr[g][k]-Pr[g][r[g]]
          B.append((g,nom,{c:Pr[g][v]-Pr[g][r[g]]for c,v in ex.items()}))
       E0=[(g,nom,S)for g,nom,S in B if S];regular=[(g,nom)for g,nom,S in B if not S]
       core=[g for g,v in regular if not v];positive=[(g,a)for g,a in regular if a]
       rem=[0]*(len(E0)+1)
       for j in range(len(E0)-1,-1,-1):rem[j]=rem[j+1]+min(0,*E0[j][2].values())
       cnt=Counter();N0=len(A[0])
       def leaf(basel,discrete,extra,v0):
          nonlocal best,bestx
          # With componentwise monotone rank prices, any zero-cost coordinates may remain
          # unrestricted; evaluated substitutions can only decrease their generic costs.
          L=core+extra;R=positive
          avail=dif-(start-best)-basel
          C0=Counter()
          def sub(j,spent,Z):
             nonlocal best,bestx
             if spent>=avail or C['linear']>=cap:return
             C['linear']+=1
             I=L+Z
             W=fmpq_mat([[A[g][h]for g in I]for h in range(N0)])
             Y=fmpq_mat([[v]for v in v0]);K=try_column(W,Y)
             if K is not None:
                z=discrete|{I[i]:x for i,x in K};z[p0]=-1
                H=[D+z.get(g,0)*P for g,D in enumerate(M)]
                value=sum(Pr[g][D.rank()]for g,D in enumerate(H))
                if value<best:
                   replay(U,M,H);best=value;bestx=H,dict(pivot=p0,rank=best,deltas=[(g,r[g],D.rank())for g,D in enumerate(H)if z.get(g,0)],scalars={g:str(x)for g,x in z.items() if x})
                   print('found',best,bestx[1],flush=True)
             for k in range(j,len(R)):
                g,a=R[k]
                if a+spent<avail:sub(k+1,spent+a,Z+[g])
          sub(0,0,[])
       def dfs(j,price,disc,extra,t):
          if C['linear']>=cap or price+rem[j]>=dif-(start-best):return
          if j==len(E0):leaf(price,disc,extra,t);return
          g,nom,F=E0[j]
          dfs(j+1,price,disc,extra,t)
          for z,v in F.items():
             dfs(j+1,price+v,disc|{g:z},extra,[a-z*b for a,b in zip(t,A[g],strict=True)])
          dfs(j+1,price+nom,disc,extra+[g],t)
       dfs(0,0,{},[],A[p0])
       cert.append(dict(pivot=p0,group_rank=r[p0],exceptional_groups=len(E0),negative_exceptions=sum(v<0 for g,a,F in E0 for v in F.values()),zero_generic=len(core),space_C=len(positive)))
       if C['linear']>=cap:break
    return bestx,dict(before=start,after=best,checked_pivots=cert,counts=C,capped=C['linear']>=cap,seconds=time.perf_counter()-t)

def run(f):
    path=ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'/f;q,X=exported(path);T=unpack(q,X);assert check_q(q,T);OUT=[]
    for h in range(3):
       Q=q[h:]+q[:h];T0=[W[h:]+W[:h]for W in T];W=[next(a for a in Z[0].entries()if a)for Z in T0];N=[Z[0]/v for Z,v in zip(T0,W,strict=True)];A=defaultdict(list)
       for i,L in enumerate(N):A[tuple(L.entries())].append(i)
       G=list(A.values());d,e=Q[1]*Q[2],Q[2]*Q[0]
       U=fmpq_mat([[N[X[0]].entries()[j]for X in G]for j in range(Q[0]*Q[1])])
       M=[]
       for g in G:
          F=fmpq_mat(d,e)
          for k in g:F+=fmpq_mat([[W[k]*x*y for y in T0[k][2].entries()]for x in T0[k][1].entries()])
          M.append(F)
       X,F=solve(M,U,[list(range(min(d,e)+1))for g in G])
       R=dict(axis=h,shape=Q,statistics=F)
       if X:
          MM,cert=X;H,Z=shape_back(Q,MM,G,N);D1,Z=permute((H,Z),next(v for v in permutations(range(3))if tuple(H[j]for j in v)==(3,3,9)))
          assert check_q(D1,unpack(D1,Z));dest=f'3x3x9_m{len(Z)}_Q_F201-whole-pivot.txt.gz';R.update(witness=cert,archive=dest,raw_sha=put(p/dest,D1,len(Z),iter(Z)))
       OUT.append(R);print('Done',h,{k:v for k,v in F.items()if k!='checked_pivots'},flush=True)
       (p/'F201-3x3x9-WHOLE-PIVOT-EXACT-PENCIL-SCOUT.json').write_text(json.dumps(dict(records=OUT,scope='Every full pivot matrix update, simultaneous scalar recipients. Generic positive contributions and isolated exact pencil exceptions enumerated with exact conservation. The capped search does not cover arbitrary unrelated receiver matrices, nor global rank.'),indent=2)+chr(10))
if __name__=='__main__':run(sys.argv[1]if len(sys.argv)>1 else 'ZT/3x3x9_m63_ZT.json')

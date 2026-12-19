"""Price every transferred F40 label with exact enlarged support spaces at a shared finite A/B gauge menu."""
import json,sys,time,subprocess
from itertools import product
from collections import defaultdict,Counter
from sympy import Matrix
from flint import fmpq,fmpq_mat
from audit_D65_joint_all_axes_coordinate_descent import D,E,G2,group,prices,shape
from audit_D64_joint_p2_p7_exact_price import G1
from audit_D81_cross_group_exact_AB_flags import raw,J,S
from audit_D82_nonexpanded_joint_repricing import M
P=(D/'audit_D82_transfer_support_equivalence_result.json');J0=json.loads(P.read_text())
F0=defaultdict(list)
for z in J0['transferred']:F0[json.dumps(z['supports'],separators=(',',':'))].append(z)
def cv(R):return fmpq_mat([[fmpq(str(x)) for x in U]for U in R])
A=[cv(raw(i)[0].tolist())for i,j in J['groups']]
A0=[((m,g),cv(Matrix(g).inv().tolist()))for m,g in G1]
B0=[((m,g),cv(g),cv(Matrix(g).inv().tolist()))for m,g in G2]
def allprofiles():
    cache={}
    for si,(k,U)in enumerate(F0.items()):
      H0=json.loads(k);U0=[(cv(X),cv(Y))for X,Y in H0]
      left=[]
      for (m,G),X in A0:
        u=[]
        for (P,Q),R in zip(U0,A,strict=True):
          Rh=X*R;C=Q*X.inv();t0=min(i for i in range(2)if any(Rh[i,j]for j in range(Rh.ncols())));t1=min(i for i in range(2)if any(C[j,i]for j in range(C.nrows())));u.append(max(t0,t1))
        left.append(tuple(u))
      right=[]
      for (m,G),X,I in B0:
        u=[]
        for (P,Q),R in zip(U0,A,strict=True):
          Rh=R*X;B=I*P.transpose();t0=min(i for i in range(4)if any(Rh[j,i]for j in range(Rh.nrows())));t1=min(i for i in range(4)if any(B[i,j]for j in range(B.ncols())));u.append(max(t0,t1))
        right.append(tuple(u))
      labs={tuple(z['new_ranks']):z['basis']for z in U};cache[si]=(H0,labs,left,right)
      if si%9==0:print('physical clipping',si,len(labs),flush=True)
    return cache

def run(a,b,n,q,h,banks):
    t0=time.time();best=[];O=[];X0=M.b_cases(b,3);T0=[[b//4+int(i<b%4)for i in range(4)]]
    for G,w in X0.values():
      if w not in T0:T0.append(w)
    price0=M.P;g1=M.CA;G2g={}
    for i,(m,g)in enumerate(G2):G2g.setdefault(json.dumps(g,separators=(',',':')),i)
    for si,(R,labs,H,V) in banks.items():
      c0='\n'.join(' '.join(map(str,z))for z in labs);cA='\n'.join(' '.join(str(1-i)for i in z)for z in H);aux={}
      p=min(labs,key=sum);Q=[2*q+h*v for v in p];C=[[prices[shape((max(1,a//2),j,z))]for j in range(1,b+1)]for z in Q]
      oo=[' '.join(map(str,(b,4,23,1,*(v for s in C for v in s),*g)))for g in V]
      rr=subprocess.check_output([D/'audit_D43_exact_axis_budget_dp.run'],input='\n'.join(oo)+'\n',text=True).splitlines()
      for i,(g,line)in enumerate(zip(V,rr,strict=True)):
         u,j,*w=map(int,line.split());z=tuple(w[k]for k in g);aux.setdefault(z,(u,i,w))
         for w in T0:
           z=tuple(w[k]for k in g)
           if z not in aux:aux[z]=(sum(O[v-1]for O,v in zip(C,z,strict=True)),i,w)
      sel=sorted(aux.items(),key=lambda z:z[1][0])[:220]
      data='\n'.join([f'96 {a} {q} {h} {len(H)} {len(labs)} {len(sel)} 1000000000',price0,cA,c0,*(' '.join(map(str,x))for x,_ in sel)])+'\n'
      vals=subprocess.check_output([D/'audit_D80_nested_AB_F44_control.run'],input=data,text=True).splitlines();v,i,lo,j,k=map(int,vals[0].split());x,(_,bi,w)=sel[i];g=G1[j][1];b0=G2[bi][1];l=list(labs)[k];part=[[a-lo,lo],w,[q+h]*5+[q]*2];aa=[part[0][u]for u in H[j]]
      K=Counter((y,x,2*q+h*z)for y,x,z in zip(aa,x,l,strict=True));assert v==sum(prices[shape(k)]*w for k,w in K.items())
      r=dict(rank=v,basis=labs[l],profile=l,gauges=[g,b0],partitions=part,signature=si,leaf_histogram=[(k,w,prices[shape(k)])for k,w in sorted(K.items())],repriced_ab=len(sel));O.append(r)
      if si==0 or v<min(p['rank']for p in O[:-1]):print((a,b,n,q,h),si,r,time.time()-t0,flush=True)
    return dict(orientation=[a,b,n],q=[q,h],best=min(O,key=lambda z:z['rank']),scope='all certificate labels and exact expanded clipping at 6 p2 and 220 chosen p4 width/gauge profiles per signature',results=O,seconds=time.time()-t0)
if __name__=='__main__':
    p=(D/'audit_D85_physical_AB_profile_bank.json')
    if not p.exists():
      X=allprofiles();p.write_text(json.dumps({i:(R,list(L.items()),H,V)for i,(R,L,H,V)in X.items()},separators=(',',':'))+'\n')
    else:X={int(z):(R,{tuple(k):v for k,v in L},H,V)for z,(R,L,H,V)in json.loads(p.read_text()).items()}
    # Label storage is represented as a list of profiles to keep JSON keys portable.
    W=[];t0=time.time()
    for arg in sys.argv[1:]:
      a,b,n,q,h=map(int,arg.split(','));assert n==7*q+5*h;W.append(run(a,b,n,q,h,X));(D/'audit_D85_expanded_transfer_repricing_result.json').write_text(json.dumps(dict(cases=W,seconds=time.time()-t0),indent=2)+'\n')

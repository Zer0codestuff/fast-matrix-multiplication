"""Use kernel bases adapted to all actual prescribed factors, then exact affine rank witnesses."""
from pathlib import Path
import itertools as it,json,random,time,collections as co
import sympy as sp
from fmm_a1747_small_core_pin_routes import cv,sets,flatmat,fq
from fmm_a1748_small_core_affine_schur_probes import probe,clean
from fmm_a1749_symbolic_koszul_after_clean_pins import elim,build,convert
from fmm_a1738_new_10cubed_two_flag_clean_pins import apply,mat
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact
def forms(T,d,J,orders):
 U=[];Q=[];x=[]
 for h in range(3):
    R=[p['f'].T for p in J if p['h']==h]
    if R:
       M=sp.Matrix.vstack(*R);P=list(M.rref()[1]);Y=sp.eye(d[h])[:,P]*M[:,P].inv()
       I=[J[i]['paired'][h]for i in orders[h]if J[i]['h']!=h];assert all((M*v).is_zero_matrix for v in I)
       A=sp.Matrix.hstack(*I,*M.nullspace());D=sp.Matrix.hstack(*A.columnspace())
       W=D.row_join(Y).inv()[:D.cols,:]
    else:
       I=[J[i]['paired'][h]for i in orders[h] if J[i]['h']!=h];A=sp.Matrix.hstack(*I,*sp.eye(d[h]).columnspace());D=sp.Matrix.hstack(*A.columnspace());W=D.inv()
    U.append(W);x.append(W.rows)
 V=T.copy()
 for h in range(3):V=apply(V,h,U[h])
 F=[flatmat(V,h,x)for h in range(3)];G=[A.copy()for A in F];Y=[set()for _ in range(3)];vs=[]
 for i,p in enumerate(J):
    h=p['h'];W=[[(k,v)for k,v in enumerate(U[g]*p['paired'][g])if v]if g!=h else [(j,sp.Symbol(f'w{i}_{j}'))for j in range(x[g])]for g in range(3)]
    vs.extend(v for j,v in W[h])
    for (a,u),(b,v),(c,w)in it.product(*W):
       t=(a,b,c);z=u*v*w
       for g in range(3):
          q=(g+1)%3;r=(g+2)%3;i0=t[g];j0=t[q]*x[r]+t[r];G[g][i0,j0]+=z;Y[g].add((i0,j0))
 return F,G,Y,x,vs
def run():
 rr=random.Random(1751);t0=time.monotonic()
 P=json.loads(Path('FMM-A1746-new-small-core-rankone-pin-catalogue-result.json').read_text())
 D=json.loads(Path('FMM-A1749-symbolic-koszul-after-clean-pins-result.json').read_text());prev={tuple(z['I']):z['closed']for z in D}
 _,S=read('FMM-A1725-six-reciprocal-contacts-t1-r153.json')
 H=[]
 for A in P:
    I=A['I']
    if prev.get(tuple(I),False):continue
    V=[dict(h=p['h'],f=cv(p['f']),paired=[cv(u)if u is not None else None for u in p['paired']])for p in A['pins']]
    R=sets(V);T,d=compact(tensor([S[i]for i in I]));M0=[];Q0=0;F0=0
    for J0 in R[:4]:
       n=len(J0);J=[V[i]for i in J0];k=len(I)-1-n
       for ord0 in range(5):
          O=[list(range(n))for h in range(3)]
          if ord0:
             for z in O:rr.shuffle(z)
          F,G,Y,x,vs=forms(T,d,J,O)
          Q0+=1;Z,eq,meta=probe(F,G,Y,k)
          if Z:M0.append(dict(pins=J0,orders=O,k=k,shape=x,schur=Z));break
          L=clean(eq,vs)
          if L['status']=='contradiction':
             M0.append(dict(pins=J0,orders=O,k=k,shape=x,linear_contradiction=True));break
          W=[Z.subs(L['sub'],simultaneous=True)for Z in G]
          for h in range(3):
             if fq(W[h].subs(dict.fromkeys(L['variables'],0))).rank()<=k:continue
             R0=elim(W[h],k+1)
             if R0:
                M0.append(dict(pins=J0,orders=O,k=k,shape=x,flatten=dict(h=h,**R0),linear=len(L['sub'])));break
          if M0:break
          if ord0>0 or len(I)>12:continue
          T0=convert(W[0],x);T1={j:v.subs(dict.fromkeys(L['variables'],0))for j,v in T0.items()}
          for h in range(3):
             groups=list(it.combinations(range(x[h]),3));rr.shuffle(groups)
             for ids in groups[:6]:
                G0=[list(map(int,z))for z in sp.eye(x[h])[ids,:].tolist()]
                if fq(build(T1,x,h,G0)).rank()<=2*k:continue
                F0+=1;tt=elim(build(T0,x,h,G0),2*k+1)
                if tt:M0.append(dict(pins=J0,orders=O,k=k,shape=x,koszul=dict(h=h,projection=G0,**tt),linear=len(L['sub'])));break
             if M0:break
          if M0:break
       if M0:break
    print(I,'certificates',M0,'probes',Q0,F0,'sec',round(time.monotonic()-t0,1),flush=True)
    H.append(dict(I=I,certificates=M0,probes=[Q0,F0]))
    if time.monotonic()-t0>114:break
 with Path('FMM-A1751-adapted-kernel-small-core-affine-minors-result.json').open('x')as file:json.dump(H,file,indent=2)
if __name__=='__main__':run()

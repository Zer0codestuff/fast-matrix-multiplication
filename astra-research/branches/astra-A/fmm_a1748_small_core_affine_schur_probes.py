"""Look for exact width obstructions after the strongest compatible literal pins."""
from pathlib import Path
import itertools as it,json,time,collections as co
import sympy as sp
from flint import fmpq as Q,fmpq_mat as M
from fmm_a1747_small_core_pin_routes import cv,kernel,flatmat,fq,echelon
from fmm_a1738_new_10cubed_two_flag_clean_pins import apply
from fmm_a1740_eight_pin_rank5_completion_ideal import clean
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact
def forms(T,d,J,H):
 U=[kernel(J,h,d[h])for h in range(3)];d0=[W.rows for W in U];Y=T.copy()
 for h in range(3):Y=apply(Y,h,U[h])
 W=[dict(h=p['h'],paired=[U[h]*T if T is not None else None for h,T in enumerate(p['paired'])])for p in J]
 E=[flatmat(Y,h,d0)for h in range(3)];B=[K.copy()for K in E];X=[set()for _ in range(3)]
 vs=[]
 for i,p in enumerate(W):
    a=p['h'];C=[[(j,z)for j,z in enumerate(v)if z]if v is not None else [(j,sp.Symbol(f'w{i}_{j}'))for j in range(d0[h])]for h,v in enumerate(p['paired'])]
    vs.extend(z for j,z in C[a])
    for (i,u),(j,v),(k,w)in it.product(*C):
       t=(i,j,k);s=u*v*w
       for h in range(3):
          q=(h+1)%3;r=(h+2)%3;I=t[h];J0=t[q]*d0[r]+t[r];B[h][I,J0]+=s;X[h].add((I,J0))
 return E,B,X,d0,vs
def fixed_pivots(A,B,k,cap=8):
    n,d=A.shape;R=set()
    for r in range(n,k-1,-1):
     for I in it.combinations(range(n),r):
       V=[j for j in range(d)if all((i,j)not in B for i in I)]
       if len(V)<k:continue
       E=fq(A.extract(I,V));J0=echelon(E)
       if len(J0)<k:continue
       q=[V[i]for i in J0[:k]]
       I0=echelon(fq(A.extract(I,q)).transpose())
       Z=(tuple(I[i]for i in I0),tuple(q))
       if Z not in R:
          R.add(Z)
          if len(R)>=cap:return sorted(R)
    return sorted(R)
def probe(E,B,X,k):
 EQ=[];D=[]
 for h in range(3):
    for U,V in fixed_pivots(E[h],X[h],k):
       A=B[h].extract(U,V)
       assert A.det()and not A.free_symbols
       R=B[h]-B[h][:,list(V)]*A.inv()*B[h][list(U),:]
       D.append(dict(h=h,U=U,V=V))
       for i,j in it.product(range(R.rows),range(R.cols)):
          p=R[i,j].expand()
          if p:
             if not p.free_symbols:return dict(h=h,U=U,V=V,entry=[i,j],constant=str(p),det=str(A.det()*p)),[],D
             EQ.append(p)
       if EQ:break # one invertible pivot supplies all rank equations in this mode
 return None,EQ,D
def main():
 P=json.loads(Path('FMM-A1746-new-small-core-rankone-pin-catalogue-result.json').read_text())
 D=json.loads(Path('FMM-A1747-small-core-pin-routes-result.json').read_text())
 _,S=read('FMM-A1725-six-reciprocal-contacts-t1-r153.json')
 H=[]
 for g,v in zip(P,D):
    assert g['I']==v['I'];I=g['I'];T,d=compact(tensor([S[i]for i in I]))
    D0=[dict(h=p['h'],f=cv(p['f']),paired=[cv(u)if u is not None else None for u in p['paired']])for p in g['pins']]
    R=[];found=False
    for z in v['tests']:
       L=[D0[i]for i in z['pins']];k=z['k'];E,B,X,dh,vs=forms(T,d,L,None);assert dh==z['shape']
       c,eq,meta=probe(E,B,X,k);J=dict(pins=z['pins'],k=k,shape=dh,constant=c,forms=len(meta),equations=len(eq),vars=len(vs))
       if c:
          found=True;R.append(J);break
       if eq:
          M0=clean(eq,vs);J['status']=M0['status'];J['substitutions']=len(M0['sub'])
          if M0['status']=='contradiction':
             found=True;R.append(J);break
          J['remaining']=len(M0['ideal'])
          if M0['ideal'] and len(M0['variables'])<=20 and len(M0['ideal'])<=120:
             G=sp.groebner(M0['ideal'],*M0['variables'],order='grevlex',method='f5b')
             if list(G)==[1]:J['status']='GB contradiction';found=True;R.append(J);break
       R.append(J)
    print(I,'closed',found,R,flush=True)
    H.append(dict(I=I,closed=found,tests=R))
 with Path('FMM-A1748-small-core-affine-schur-probes-result.json').open('x')as file:json.dump(H,file,indent=2)
if __name__=='__main__':main()

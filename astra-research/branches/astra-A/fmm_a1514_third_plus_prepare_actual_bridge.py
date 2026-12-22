"""Install W and a second dependent d-axis via a targeted preparatory plus."""
from pathlib import Path
import itertools as it,json,collections as co,time
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read,diff
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1371_realize_connected_contact_cascade import plus,flip
from fmm_a1245_portal_jet_rank_cleanup import tensor,shorten,canon
from fmm_a1373_bridge_local_flip_beam import factor_key
def coeff(F,G,W):
    z=coordinate_target([F,G],W)
    if z is None or z.keys()!={0,1}:return
    return z[0],-z[1]
def native(X,g,h,W):
 for i,j in it.permutations(range(len(X)),2):
    if (q:=coeff(X[i][h],X[j][h],W))is not None:yield i,j,q
def near_hit(A,B,k,g,D):
 a,b=flip(A,B,k,Q(0));u,v=flip(A,B,k,Q(1))
 for who,Y,Z in [(0,a[g],diff(u[g],a[g])),(1,b[g],diff(v[g],b[g]))]:
    if not Z:continue
    q=coordinate_target([Y,Z],D)
    if q is None or not q.get(0):continue
    t=q.get(1,0)/q[0]
    A1,B1=flip(A,B,k,t)
    if m.ray((A1 if who==0 else B1)[g])==m.ray(D):yield t,who,A1,B1
def run():
 _,S=read('FMM-A1457-full-r153-core-variant-0.json');T=S[-21:];F=S[:-21]
 A=json.loads(Path('FMM-A1470-local-multiplus-closure-and-seed-contacts-result.json').read_text())
 M={k:[T[i]for i in J]for k,J in enumerate(A['packets'])};D=M[14][0];W={15:Q(1),20:Q(1)}
 Z=[[F for j in I for F in M[j]]for I in (range(7),range(7,14))]
 tt=time.monotonic();R=[];C=co.Counter();best=21;seen=set();precount=0
 for h,g in it.permutations(range(3),2):
  for side in range(2):
    X,Y=Z[side],Z[1-side];P=pivots(V[g]for V in Y);d0=residue(D[g],P)
    for i,j,(a,b) in native(X,g,h,W):
        e=residue(X[i][g],P);q=coordinate_target([e],d0)
        if q is None or not q.get(0):continue
        L=D[g].copy();m.add(L,X[i][g],-q[0])
        if not L:continue
        C['native+desired_line']+=1
        for k,l in it.permutations(range(len(Y)),2):
            c=coeff(Y[k][g],Y[l][g],L)
            if not c:continue
            for scale in (Q(1),Q(-1),Q(2),Q(1,2)):
                try:G=plus(Y[k],Y[l],g,*c,scale,1)
                except AssertionError:continue
                Y0=[*G,*(U for s,U in enumerate(Y)if s not in (k,l))]
                if not all(all(z for z in A)for A in Y0):continue
                for m0,U in enumerate(Y0):
                    if m0==0:continue
                    d=coeff(Y0[0][h],U[h],W)
                    if not d:continue
                    C['full_three_plus_ready']+=1
                    for u,v in it.product([Q(1),Q(-1),Q(2)],repeat=2):
                        if time.monotonic()-tt>100:break
                        try:H0=plus(X[i],X[j],h,a,b,u,1);H1=plus(Y0[0],U,h,*d,v,1)
                        except AssertionError:continue
                        for t,who,F0,F1 in near_hit(H0[0],H1[0],h,g,D[g]):
                            C['actual_d_contact']+=1
                            O=D;G0=F0 if who==0 else F1
                            for q0 in (Q(1),Q(-1),Q(2),Q(1,2)):
                                U0,V0=flip(G0,D,g,q0)
                                Q0=[U0 if who==0 else F0,V0 if who==1 else F1,V0,*H0[1:],*H1[1:],
                                        *(F0 for k0,F0 in enumerate(X)if k0 not in (i,j)),
                                        *(F0 for k0,F0 in enumerate(Y0)if k0 not in (0,m0))]
                                Q0=[A0 for A0 in Q0 if all(A0)]
                                assert tensor(Q0)==tensor(T)
                                H=shorten(Q0);assert tensor(H)==tensor(T)
                                j0=factor_key(H)
                                if j0 in seen:continue
                                seen.add(j0)
                                if len(H)<=21:
                                    assert m.brent([*F,*H])==36**3
                                    L0=dict(h=h,g=g,side=side,native=[i,j],prep=[k,l],scales=list(map(str,(scale,u,v,t,q0))),local_rank=len(H))
                                    best=min(best,len(H));print('physical',L0,flush=True)
                                    m.dump_tape(f'FMM-A1514-actual-bridge-end-{len(R)}-rank{len(F)+len(H)}.json',[*F,*H],L0.copy());R.append(L0)
                                if best<21:return
 print('counts',C,'best',best,flush=True)
 with Path('FMM-A1514-third-plus-actual-bridge-result.json').open('x')as file:json.dump(dict(tally=C,hits=R,best=best),file,indent=2)
if __name__=='__main__':run()

#!/usr/bin/env python3
'''Couple the nonnative17 curve to all three persistent full-tape contacts.'''
from pathlib import Path
from itertools import product,combinations,permutations
from fractions import Fraction as Q
from collections import defaultdict,Counter
import argparse,json,math,time,sympy as sp
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2160_exact_nonnative17_curve import banks,param,plus
from fmm_a2168_exact_curve_multiway_circuit_census import basis_poly,symbolic
from fmm_a2158_verify_alternate_r17_and_full_6square import exact_tensor,vec_dic
from fmm_a1245_portal_jet_rank_cleanup import shorten,tensor as expand
from fmm_a1371_realize_connected_contact_cascade import flip
from fmm_a1445_exact_finite_flip_breakpoints import paircols,find_parameters
from fmm_a2130_independent_lifted_width8_exact import replay


def subtract(a,b):return [x-y for x,y in zip(a,b)]
def row(v,k=36):return [v.get(i,Q(0))for i in range(k)]

def main():
 p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=95);p.add_argument('--tag',default='scan0');Q0=p.parse_args();u=time.monotonic()
 src,F=next(load());Z=json.load(open('FMM-A2150-actual-rational-compact-cores-result.json'))[-1];assert src==Z['source'];I0=set(Z['active']);U=[[[Q(v.get(i,0))for i in range(36)]for v in t]for i,t in enumerate(F)if i not in I0];p0=len(U);C=json.load(open('FMM-A2175-full-153-curve-persistent-contacts-result.json'));assert p0==C['alt_start'];W,I=basis_poly();
 BM=[[{int(i):Q(z)for i,z in D.items()}for D in v]for v in Z['bases']]
 def emb(t):return [[sum(x*BM[h][l].get(j,0)for l,x in enumerate(v))for j in range(36)]for h,v in enumerate(t)]
 L=[[(x,[Q(0)]*36)for x in t]for t in U]
 L.extend([list(zip(emb([x for x,y in t]),emb([y for x,y in t])))for t in W]);
 # Actual rational tape (not merely projective numerators).
 G=json.load(open('FMM-A2159-nonnative17-atom5-result.json'));T=json.load(open('FMM-A2157-r17-alternate-chart-lift-result-TERNARY-EXACT-0.json'));P=[[[Q(x)for x in v]for v in t]for t in zip(*(T[k]for k in 'uvw'))]
 for h in range(3):G['basis'][h]=[[Q(v.get(str(j),0))for j in range(len(P[0][h]))]for v in G['basis'][h]]
 def full(t):
    S=[v.copy()for v in P]
    for i,x in zip(I,banks(G,t)):S[i]=x
    return U+[emb(x)for x in S]
 t=sp.Symbol('t');perm=[(v,(-1)**sum(v[i]>v[j]for i in range(3)for j in range(i+1,3)))for v in permutations(range(3))];C0=[];stats=Counter();P0=[]
 for W0 in C['persistent']:
    h=W0['h'];a,b=(h+1)%3,(h+2)%3
    for i,j in [(W0['i'],W0['j']),(W0['j'],W0['i'])]:
        for g,l in [(a,j),(b,i)]:
            v=L[i][g];w=L[j][g]
            for k,T0 in enumerate(L):
                if k in (i,j):continue
                V=[v,w,T0[g]];active=[k0 for k0 in range(36)if any(a0[k0]or b0[k0]for a0,b0 in V)];
                g0,m=symbolic(V,combinations(active,3),perm,t);stats['screens']+=1
                if g0 is False:continue
                if g0 is None:
                    P0.append([i,j,h,g,l,k]);stats['persistent triples']+=1
                    continue
                for f,n in sp.factor_list(g0)[1]:
                    if f.degree()!=1:continue
                    w0,w1=f.all_coeffs();r=Q(str(-w1/w0));
                    if r==-1:continue
                    C0.append([i,j,h,g,l,k,str(r)]);stats['finite triples']+=1
 print('triple contacts',dict(stats),'t values',sorted(set(c[-1]for c in C0)),'persistent',P0,flush=True)
 # Test exact λ at every isolated rational contact. For the persistent
 # cases use matched values + actual pair-column rank-drop pencils.
 T0=exact_tensor(full(Q(0)));seen=set();O=[];best=153
 for i,j,h,g,l,k,t in C0+[[i,j,h,g,l,k,str(t)]for i,j,h,g,l,k in P0 for t in (Q(-2),Q(1),Q(2),Q(3),Q(-1,2),Q(2,3))]:
    if time.monotonic()-u>Q0.seconds:break
    r=Q(t);S0=full(r);S=[list(map(vec_dic,x))for x in S0];A,B=flip(S[i],S[j],h,Q(0));C,D=flip(S[i],S[j],h,Q(1));y=A if l==i else B;z=C if l==i else D
    W=param(row(y[g]),subtract(row(z[g]),row(y[g])),S0[k][g]);stats['lambda possible']+=len(W)
    for w in W:
       if not w or (i,j,h,r,w)in seen:continue
       seen.add((i,j,h,r,w));A,B=flip(S[i],S[j],h,w);X=[A if v==i else B if v==j else z for v,z in enumerate(S)];
       if not all(A)or not all(B):X=[x for x in X if all(x)];
       # Try the active embedded atom, the two moved terms and the
       # contact as a physical subsystem; if it is literal small,
       # compare all three paired decompositions exactly.
       active=set([p0+x for x in I]+[i,j,k]);n=len(active)
       if len(X)==153:
          S1=[v for j0,v in enumerate(X)if j0 in active];fixed=[v for j0,v in enumerate(X)if j0 not in active];Y=shorten(S1);raw=len(fixed)+len(Y);X=fixed+Y
       else:raw=len(X)
       z=dict(i=i,j=j,h=h,moved=l,axis=g,target=k,t=t,lambda0=str(w),rank=raw);O.append(z)
       if raw<best:
           N=[row(v)for f in X for v in f];Y=[[N[3*j+h]for h in range(3)]for j in range(len(X))];assert replay(Y)==46656 and exact_tensor(Y)==T0
           best=raw;print('exact candidate',z,flush=True)
           Path(f'FMM-A2176-{Q0.tag}-6square-r{best}-candidate.json').write_text(json.dumps(dict(n=[6,6,6],m=best,**{k:[[str(x)for x in t[h]]for t in Y]for h,k in enumerate('uvw')}),separators=(',',':'))+'\n')
    if best<153:break
 print('tested exact second moves',len(O),'best',best,'counts',dict(stats),flush=True)
 Path(f'FMM-A2176-{Q0.tag}-curve-second-move-contact-result.json').write_text(json.dumps(dict(best=best,counts=stats,finite=C0,persistent=P0,moves=O),indent=2)+'\n')
if __name__=='__main__':main()

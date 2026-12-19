"""Placement front for 9→8 patterns on changing U,W, preserving the whole fixed-V nonlinear fiber."""
from pathlib import Path
from itertools import combinations,product
import json, argparse, collections, time
from fmm_a293_full_fixed_axis_binary_factor_fiber import bits,basis_int
from fmm_a288_independent_binary_pair_fiber_audit import inds

def rank1groups(D):
 return [(u,sum(1<<j for j in c)) for u,slots in D.items() if len(slots)>=5 for c in combinations(slots,5)]
def planegroups(D):
 for u,slots in D.items():
    if len(slots)<3:continue
    for v,l in D.items():
       if v<=v^u or v==u or (v^u) not in D:continue
       for S,i,j in product(combinations(slots,3),l,D[v^u]):
          C=set(S)|{i,j}
          if len(C)!=5:continue
          yield ({k:u for k in S}|{i:v,j:v^u},sum(1<<k for k in C))
def kernel(x,S):
 J={};D=[]
 for i in inds(S):
    a=x[i];m=1<<i
    while a:
       j=a.bit_length()-1
       if j not in J:J[j]=(a,m);break
       b,k=J[j];a^=b;m^=k
    else:D.append(m)
 return D

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);a=p.parse_args();Z=json.loads(a.source.read_bytes());T=json.loads(Path(Z['source']).read_bytes());R=T['m'];D={};H={};A0={};V=[bits(v) for v in T[Z['fixed_axis']]];start=time.monotonic()
 for ax in 'uvw':
    X=next((x for x in Z['factor_subspace_bounds'] if x['mode']==ax),None);B=collections.defaultdict(list);S=[]
    for i,w in enumerate(T[ax]):
       if i<275 or X is None:v=[bits(w)]
       else:
          v=[0]
          for u in basis_int(X['slots'][i-275]['basis']):
             z=bits(u);v.extend([s^z for s in v]);
          v=v[1:]
       for u in v:B[u].append(i)
       S.append(v)
    D[ax]=dict(B);H[ax]=S;A0[ax]=[bits(v) for v in T[ax]]
 keep=[];count=collections.Counter();
 for A in D:
    for B in D:
       if A==B or A==Z['fixed_axis']:continue
       E=next(x for x in D if x not in (A,B));
       # Fixed exception is checked completely from its actual kernel. If fixed plane instead, exception constraints remain to solve.
       L=rank1groups(D[A]);P=list(planegroups(D[B]));
       for u,J in L:
          for Q,I in P:
             if (J&I).bit_count()!=1:continue
             count[A+B+'-coarse']+=1
             P0=I|J
             if E==Z['fixed_axis']:
                x=kernel(V,P0)
                if len(x)!=2 or sorted(f.bit_count() for f in (x[0],x[1],x[0]^x[1]))!=[2,8,8]:continue
                qs=[hex(x[0]),hex(x[1])]
             else:
                # Any two equal factors in an exceptional pair must have a shared support allowed by confinement.
                qs=[];slots=list(inds(P0));eligible=[(i,j) for i,j in combinations(slots,2) if set(H[E][i])&set(H[E][j])]
                if not eligible:continue
             q=dict(roles=A+B+E,common5_slots=list(inds(J)),common5_value=hex(u),plane5={i:hex(v) for i,v in Q.items()},fixed_exception_kernel=qs,variable_exception_repeat_pairs=eligible if E!=Z['fixed_axis'] else None,packet=list(inds(P0)));keep.append(q);count[q['roles']]+=1
       print(dict(roles=A+B+E,common5=len(L),plane5=len(P),counts=count,elapsed=time.monotonic()-start),flush=True)
 with a.out.open('x') as q:json.dump(dict(source=Z['source'],tomography=str(a.source),fixed_axis=Z['fixed_axis'],counts=count,placements=keep,scope='Necessary finite support candidates for the five-common / five-plane / exceptional 2,8,8 binary pattern; every candidate uses exact saturation of Q-confined slot factor subspaces. No quadratic compatibility in the full fiber assumed yet.'),q,separators=(',',':'));q.write('\n')
if __name__=='__main__':main()

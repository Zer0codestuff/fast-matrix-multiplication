"""Projection-game reduction for the eight genuinely coupled four-helper packets."""
from pathlib import Path
from itertools import combinations
import argparse,json,collections
from fmm_a308_packet19_quotient_rankone_dictionary import basis,red
from fmm_a293_full_fixed_axis_binary_factor_fiber import bits

def ix(v):return [j for j in range(len(v)) if v[j]]
def reduce_coeff(B,x):
 J={}
 for i,v in enumerate(B):
    z=1<<i
    for k,(w,t) in J.items():
       if v>>k&1:v^=w;z^=t
    if not v:continue
    J[(v&-v).bit_length()-1]=v,z
 z=0
 for k,(w,t) in J.items():
    if x>>k&1:x^=w;z^=t
 assert x==0
 return z

def xor(xs):
 r=0
 for x in xs:r^=x
 return r

def kernel(B):
 return [m for m in range(1,1<<len(B)) if not xor(B[j]for j in range(len(B))if m>>j&1)]
def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('flags',type=Path);p.add_argument('out',type=Path);a=p.parse_args();Z=json.loads(a.source.read_bytes());T=json.loads(Path(Z['source']).read_bytes());R=T['m'];P=Z['packet'];Q=[basis([bits(T[k][i])for i in P])for k in 'uvw'];U=[]
 for l in a.flags.read_text().splitlines():
    if l.startswith('unresolved'):U.append([int(r)for r in l.split()[1:]])
 X=[]
 for J in U:
    raw=[[bits(T[k][j])for j in J]for k in 'uvw'];q=[[red(B,x)for x in z]for B,z in zip(Q,raw)];d=[len(basis(z))for z in q];
    C=[];E=[]
    for i in range(3):
       if d[i]<3:continue
       for j in range(3):
          if i==j or d[j]<3:continue
          k=3-i-j;Hi=kernel(q[i]);Hj=kernel(q[j]);
          oldi=[xor(raw[i][p]for p in range(4)if w>>p&1)for w in Hi];assert all(red(Q[i],w)==0 for w in oldi)
          div=[len(basis([raw[k][p]for p in range(4)if b>>p&1]))>=2 for b in Hj];
          nonzero_forced=len(Hj)==1 and bool(div[0]) and any(oldi);
          opt=[]
          for z in combinations(range(4),d[k]):
             A=[q[k][j0] for j0 in z];
             if len(basis(A))!=len(z):continue
             w=[q[k][p] for p in range(4)];v=[raw[k][p] for p in range(4)];g=[]
             for p,c in enumerate(w):
                y=reduce_coeff(A,c);w0=v[p]^xor(v[z[s]]for s in range(len(z))if y>>s&1);assert red(Q[k],w0)==0
                if w0:g.append([J[p],hex(w0)])
             opt.append(dict(killed=[J[p]for p in z],surviving_modified_helpers=g))
          opt.sort(key=lambda t:len(t['surviving_modified_helpers']));
          C.append(dict(first_projection='uvw'[i],first_removed=d[i],then_projection='uvw'[j],then_forced=bool(nonzero_forced),old_image_relations=list(map(hex,oldi)),j_outside_relation_masks=Hj,j_relation_other_factors_distinct=div,last_projection='uvw'[k],best=opt[0]))
    X.append(dict(helpers=J,new_quotient_dims=d,proof_options=C));print(J,d,C,flush=True)
 with a.out.open('x') as q:json.dump(dict(source=Z['source'],packet=P,selected_flags=str(a.flags),cases=X,scope='If first old-image relation is nonzero and the second quotient has unique relation with distinct last-mode factors, nonzero outside support survives the first projection and at least one further decomposition term can be eliminated in the second projection. No unconditional rank bound claimed for these eight.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()

"""Split the unique nonternary product into ternary factors with exact fresh contacts."""
from fmm_a226_global_bases_small_coeffs import *
from itertools import combinations

def main():
 p=__import__('argparse').ArgumentParser();p.add_argument('seed',type=Path);p.add_argument('out',type=Path);p.add_argument('--keep',type=int,default=24);a=p.parse_args();n,A=data0(a.seed);T=[w.reshape(313,-1).astype(np.int64) for w in A];b,H0=np.where(np.abs(T[1])>1);assert len(b)==4 and len(set(b))==1;o=int(b[0]);Q=T[1][o];heavy=list(map(int,H0));V=[]
 for i,v in enumerate(T[1]):
    if i==o:continue
    for s in (-1,1):V.append((i,s,s*v))
 C0=np.array([v for i,s,v in V]);F=[]
 for j,(i,s,v) in enumerate(V):
    b=Q-v
    if np.max(np.abs(b))<=1 and np.any(b):F.append((int(np.count_nonzero(v)+np.count_nonzero(b)),i,s,b))
 G=[]
 for j,(i,s,v) in enumerate(V):
    b0=Q-v
    for k in np.flatnonzero(np.max(np.abs(b0-C0[j+1:]),axis=1)<=1):
        l,t,w=V[j+1+k];b=b0-w
        if not np.any(b):continue
        G.append((int(np.count_nonzero(v)+np.count_nonzero(w)+np.count_nonzero(b)),i,s,l,t,b))
 # Check at least one of the new B lines in every seed is literally a pre-existing ternary factor.
 Y=ev(T);P=[]
 for item in sorted(F,key=lambda r:r[:-1])[:a.keep]+sorted(G,key=lambda r:r[:-1])[:a.keep]:
    if len(item)==4:
        _,i,s,b=item;V0=[(i,s)];pieces=[s*T[1][i],b]
    else:
        _,i,s,j,t,b=item;V0=[(i,s),(j,t)];pieces=[s*T[1][i],t*T[1][j],b]
    U=[np.concatenate((w[:o],w[o+1:],np.repeat(w[o:o+1],len(pieces),axis=0))) for w in T];U[1][-len(pieces):]=pieces
    assert max(np.max(np.abs(w)) for w in U)<=1 and np.array_equal(ev(U),Y);m=len(U[0]);f=a.out.with_name(a.out.stem+f'-rank{m}-seed{len(P):02d}.txt')
    with f.open('x') as q:
        q.write(' '.join(map(str,n+[m]))+'\n')
        for w in U:
            for b0 in w:q.write(' '.join(map(str,b0.tolist()))+'\n')
    P.append(dict(path=str(f),rank=m,existing_factor_contacts=V0,piece_nnz=[int(np.count_nonzero(w)) for w in pieces]))
 with a.out.open('x') as q:json.dump(dict(source=str(a.seed),outlier=o,even_B_positions=heavy,one_existing_contact_splits=len(F),two_existing_contacts_splits=len(G),
    seeds=P,scope='Every seed exactly ternary and represents the same full matrix multiplication tensor. Enumerates all splits into two/three nonzero factors with all but one B parts equal up to sign to existing B factors.'),q,indent=2);q.write('\n')
 print(dict(outlier=o,one=len(F),two=len(G),materialized=len(P)),flush=True)
if __name__=='__main__':main()

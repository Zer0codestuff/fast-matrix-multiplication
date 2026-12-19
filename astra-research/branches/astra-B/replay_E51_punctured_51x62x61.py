"""Hierarchical proof for full 51×62×61 after one C-perforated exact leaf."""
from pathlib import Path
from itertools import product, permutations
from collections import Counter
import gzip,json,hashlib,time
from random import Random
from install_E51_column_aggregate import load,read
from replay_E51_coupled_51x62x62 import RULES,P,z,mul,section,outer_certificate
from B_irregular_winograd_cost import cost
HERE=Path(__file__).resolve().parent
PART=((25,26),(31,31),(31,30))
H0='26x31x31_m12341_Q_B-E51-synthetic-C-ghost-3-bond-structured-C-hole-bond3-4'
H1='26x31x31_m12366_Q_B-E51-synthetic-C-ghost-3-final-structured'
H2='25x31x31_m11806_Q_E37_A_row_fill-uniform-piA-incoming'
H3='26x31x31_m11933_Q_E37_A_row_fill-uniform-piA-incoming'
H4='25x31x31_m12223_Q_B-E51-synthetic-C-ghost-3-final-structured'
# E43 A-only archives are in their physical order (a,30,31); the names
# below retain this order, and loading reindexes all sparse coefficients.
H2=H2.replace('25x31x31','25x30x31');H3=H3.replace('26x31x31','26x30x31')
NAMES=(H0,H1,H2,H1,H2,H3,H4)
EXPECT=[12341,12366,11806,12366,11806,11933,12223]

def archive(name,shape,rank,hole_row_swap=None):
    f0=HERE/(name+'.txt.gz');cert=json.loads((HERE/(name+'.verify.log')).read_text());h=hashlib.sha256()
    assert cert['rank']==rank and cert['violations']==0 and cert['block_trials']==3
    with gzip.open(f0,'rb')as f:
        hdr=f.readline();h.update(hdr);H=hdr.split();assert H[0]==b'FMMQ1';S=tuple(map(int,H[1:4]));assert int(H[4])==rank
        perm=next(p for p in permutations(range(3))if tuple(S[i]for i in p)==shape)
        phases=tuple(next(q for q in range(3)if {q,(q+1)%3}=={perm[i],perm[(i+1)%3]})for i in range(3));T=[]
        swaps=() if hole_row_swap is None else (hole_row_swap,) if isinstance(hole_row_swap[0],int) else tuple(hole_row_swap)
        row_table={x:y for Q0 in swaps for x,y in (Q0,Q0[::-1])}
        def rowmap(x):return row_table.get(x,x)
        for line in f:
            h.update(line);w,forms=read(line);v=w.numerator*pow(w.denominator,-1,P)%P;Z=[]
            for t,old in enumerate(phases):
                U=[];width=shape[(t+1)%3]
                for i,c in forms[old]:
                    a,b=divmod(i,S[(old+1)%3]);x,y=(a,b)if perm[t]==old else (b,a)
                    if t==0:x=rowmap(x)
                    if t==2:y=rowmap(y)
                    U.append((x*width+y,c))
                Z.append(U)
            T.append((v,Z))
    assert len(T)==rank
    if hole_row_swap is not None:
        d0=(S[2]-1)*S[0];assert cert['hole_coordinates']==[-1,-1,d0+swaps[0][0]]
        missing={(shape[2]-1)*shape[0]+y for x,y in swaps}
        assert all(not missing.intersection({i for i,c in F[2]})for w,F in T)
    else:missing=set()
    meta=dict(name=name,rank=rank,original_shape=list(S),leaf_shape=shape,perm_to_original=perm,sha=h.hexdigest(),exact_equations=cert['equations'],exact_block_trials=cert['block_trials'],output_holes=tuple((i%shape[0],i//shape[0])for i in sorted(missing)))
    bp=HERE/(name+'-certificate.json')
    if bp.exists():
        bread=json.loads(bp.read_text());assert bread['sha256_uncompressed']==h.hexdigest();meta['native_linear']=bread['linear']
    else:
        for bp in HERE.glob(f'E37-ODD-ROW-COMPLETION-n{max(shape)}-uniform-multi-*.json'):
            bread=json.loads(bp.read_text())
            if bread.get('archive')==name+'.txt.gz':
                assert bread['sha256_uncompressed']==h.hexdigest();meta['native_linear']=bread['linear'];break
    return T,meta

def leaf(shape,T,X,Y):
    a,b,c=shape;V=[[0,0,0,0]for _ in range(a*c)]
    def f(row,N):
        w=x=y=z=0
        for i,v in row:
            a,b,c,d=N[i];w+=v*a;x+=v*b;y+=v*c;z+=v*d
        return w%P,x%P,y%P,z%P
    for w,(A,B,C) in T:
        u,v,t,s=mul(f(A,X),f(B,Y));u=u*w%P;v=v*w%P;t=t*w%P;s=s*w%P
        for i,q in C:
            D=V[i];D[0]+=q*u;D[1]+=q*v;D[2]+=q*t;D[3]+=q*s
    return tuple(tuple(i%P for i in q)for q in V)

def main():
    start=time.monotonic();outer_certificate();geom=cost(PART,'strassen');shapes=geom['local_leaves'];C=[];L=[];cache={}
    for i,(name,S,r)in enumerate(zip(NAMES,shapes,EXPECT,strict=True)):
        if name not in cache:cache[name]=archive(name,S,r,(3,25)if i==0 else None)
        T,c=cache[name];C.append(T);L.append(c)
    assert sum(EXPECT)==84841
    # The sole missing output row=25,col=30 is not asked for in P1's
    # C11 (only 25 rows) or C22 (only 30 columns).
    assert RULES[0][2]==(1,0,0,1)
    assert all(25>=PART[0][i//2] or 30>=PART[2][i%2] for i,d in enumerate(RULES[0][2]) if d)
    old=next(h for h in json.loads((HERE/'B-E51-COUPLED-AXCH-CLOSURE-cap64-wide-final.json').read_text())['results']if h[1]==[51,61,62])
    assert old[3]==84850
    R=Random(519700+514);A=[[tuple(R.randrange(P)for _ in range(4))for _ in range(62)]for _ in range(51)];B=[[tuple(R.randrange(P)for _ in range(4))for _ in range(61)]for _ in range(62)]
    A[0][0]=(0,1,0,0);B[0][0]=(0,0,1,0);assert mul(A[0][0],B[0][0])!=mul(B[0][0],A[0][0])
    Z=[[[0,0,0,0]for _ in range(61)]for _ in range(51)]
    for q,((ar,br,cr),S0,T) in enumerate(zip(RULES,shapes,C,strict=True)):
        m,n,p=S0;V=leaf(S0,T,section(A,PART[0],PART[1],ar,m,n),section(B,PART[1],PART[2],br,n,p))
        for b,w in enumerate(cr):
            if not w:continue
            u,v=divmod(b,2);r=PART[0][u];c=PART[2][v];hi=PART[0][0]*u;hj=PART[2][0]*v
            for i,j in product(range(min(m,r)),range(min(p,c))):
                assert q or (i,j)!=(25,30)
                D=Z[hi+i][hj+j];F=V[j*m+i]
                for k in range(4):D[k]+=w*F[k]
        print('exact-local punctured hierarchy products',q+1,flush=True)
    for i,j in product(range(51),range(61)):
        V=[0,0,0,0]
        for k in range(62):
            X=mul(A[i][k],B[k][j])
            for t,u in enumerate(X):V[t]+=u
        assert tuple(u%P for u in V)==tuple(u%P for u in Z[i][j]),(i,j)
    rec=dict(sorted_shape=[51,61,62],evaluated_shape=[51,62,61],products=84841,matched_prior=old[3],additional_gain=old[3]-84841,
        outer_coefficients_checked=64,partitions=PART,outer_masked_replay_atoms=geom['formal_masked_replay_atoms'],outer_linear=geom['outer_linear'],linear_count=geom['outer_linear']+sum(x['native_linear']+x['original_shape'][0]*x['original_shape'][2]-x['leaf_shape'][0]*x['leaf_shape'][2]for x in L),
        leaf_certificates=L,dense_noncommuting_outputs=51*61,dense_prime=P,elapsed=time.monotonic()-start)
    (HERE/'B-E51-PUNCTURED-COMPOSITE-51x61x62-m84841.json').write_text(json.dumps(rec,indent=2)+'\n');print(rec,flush=True)
if __name__=='__main__':main()

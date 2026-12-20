"""Bounded-memory noncommuting replay of exact archived leaves and the proved outer stencil."""
from pathlib import Path
from itertools import product,permutations,accumulate
from fractions import Fraction as F
from collections import defaultdict
from array import array
import gzip,json,hashlib,sys,time
import numpy as np
from scipy.sparse import csr_matrix
from install_E51_column_aggregate import load,read
from replay_E51_coupled_51x62x62 import RULES,winograd_certificate
HERE=Path(__file__).resolve().parent
def run(D,inventory=None,suffix='C-lower'):
    tick=time.monotonic()
    if inventory is not None:I=json.loads(Path(inventory).read_text())
    else:
        I=json.loads((HERE/'B-E35-C-LOWER-EXACT-LEAF-INVENTORY.json').read_text())
        I.extend(json.loads((HERE/'B-E35-THREE-BAND-EXACT-LEAF-INVENTORY.json').read_text())if (HERE/'B-E35-THREE-BAND-EXACT-LEAF-INVENTORY.json').exists()else [])
    J=next(W for W in I if tuple(W['shape'])==D)
    if 'outer_coefficients' in J:
        Q=tuple(J['outer_axes']);T=tuple(tuple(tuple(F(v)for v in R)for R in W)for W in J['outer_coefficients'])
    else:
        Q=(2,2,2)
        if J['outer']=='Strassen':T=RULES
        else:assert J['outer']=='Winograd';T=winograd_certificate()['outer_signs']
        T=[(a,b,(c[0],c[2],c[1],c[3]))for a,b,c in T]
    Sz=[Q[i]*Q[(i+1)%3]for i in range(3)];B=defaultdict(F)
    for W in T:
        assert list(map(len,W))==Sz
        for i,j,k in product(*map(range,Sz)):B[i,j,k]+=W[0][i]*W[1][j]*W[2][k]
    target={(i*Q[1]+j,j*Q[2]+k,k*Q[0]+i):1 for i,j,k in product(*map(range,Q))}
    assert {q:z for q,z in B.items()if z}==target
    outer_equations=len(B);assert outer_equations==Sz[0]*Sz[1]*Sz[2]
    T=[tuple(tuple((i//Q[(j+1)%3],i%Q[(j+1)%3],v)for i,v in enumerate(R)if v)for j,R in enumerate(W))for W in T]
    widths=J['widths'];pref=[list(accumulate((0,*U)))for U in widths];assert tuple(map(sum,widths))==D
    ex=[tuple(min(max(widths[j][a]for a,b,v in O[j]),max(widths[j][b]for a,b,v in O[(j+2)%3]))for j in range(3))for O in T]
    omitted={W['j']:W for W in J['repairs']};normals=iter(J['other']);n=J['new'];sizes=[]
    R={
      ((28,42,44),25143):'28x42x44_m25143_Q_B-HK-E35-leaf.txt.gz',
      ((28,42,45),25635):'28x42x45_m25635_Q_B-HK-E35-leaf.txt.gz',
      ((28,45,45),27540):'28x45x45_m27540_Q_B-HK-E35-leaf.txt.gz',
      ((42,44,44),34103):'42x44x44_m34103_Q_B-primary-even-sparse.txt.gz',
      ((44,44,45),35509):'44x44x45_m35509_Q_odd_LITA_successive_defect_fill.txt.gz',
      ((44,45,45),36566):'44x45x45_m36566_Q_odd_LITA_successive_defect_fill.txt.gz',
      ((38,39,39),24436):'38x39x39_m24436_Q_odd_LITA_successive_defect_fill.txt.gz',
      ((33,39,39),23603):'33x39x39_m23603_Q_B-E51-synthetic-C-ghost-3-final-structured.txt.gz',
      ((31,33,33),15184):'31x33x33_m15184_Q_B-E51-synthetic-C-ghost-3-final-structured.txt.gz'}
    m,k,n0=D;P=65521;trials=3;rng=np.random.default_rng(535683+sum(D))
    U=[rng.integers(0,P,size=(m*k,4),dtype=np.int64)for i in range(trials)]
    V=[rng.integers(0,P,size=(k*n0,4),dtype=np.int64)for i in range(trials)]
    expected=[]
    for i in range(trials):
        U[i][0]=[0,1,0,0];V[i][0]=[0,0,1,0]
        A=U[i].reshape(m,k,2,2).transpose(0,2,1,3).reshape(m*2,k*2)
        B=V[i].reshape(k,n0,2,2).transpose(0,2,1,3).reshape(k*2,n0*2)
        expected.append(((A@B)%P).reshape(m,2,n0,2).transpose(2,0,1,3).reshape(m*n0,4))
    S=[np.zeros_like(X)for X in expected]
    def make(M,N):
        ids=array('i');vals=array('q');P0=array('i',[0])
        for W in M:
            for i,v in W:ids.append(i);vals.append((v.numerator*pow(v.denominator,-1,P))%P if isinstance(v,F) else v%P)
            P0.append(len(ids))
        return csr_matrix((np.frombuffer(vals,dtype=np.int64),np.frombuffer(ids,dtype=np.int32),np.frombuffer(P0,dtype=np.int32)),shape=(len(M),N))
    for j,(A,K)in enumerate(zip(T,ex,strict=True)):
        O=[]
        for leg in range(3):
            k1=(leg+1)%3
            O.append([tuple(((pref[leg][r]+x)*D[k1]+pref[k1][s]+y,z)for r,s,z in A[leg]if x<widths[leg][r]and y<widths[k1][s])for x,y in product(range(K[leg]),range(K[k1]))])
        if j in omitted:
            Z=omitted[j];assert tuple(Z['leaf'])==K;r=Z['rank']
            u=tuple(Z['axis_to_native']);ss=tuple(K[i]for i in u);perm=tuple(u.index(i)for i in range(3));
            stem=Z['stem']
            p=HERE/(stem+'.txt.gz');cert=json.loads((HERE/(stem+'-certificate.json')).read_text());chk=json.loads((HERE/(stem+'.verify.log')).read_text())
            assert chk['rank']==r and chk['violations']==0
        else:
            ss,r,paths=next(normals);assert tuple(ss)==K
            p=Path(paths[0])if paths else HERE/R[tuple(sorted(K)),r]
            chk=None;cert=None;perm=None
        h=hashlib.sha256();X=[];count=0;C0=[]
        O0=[make(M,D[k]*D[(k+1)%3])for k,M in enumerate(O)]
        A0=[(O0[0]@M)%P for M in U];B0=[(O0[1]@M)%P for M in V]
        with gzip.open(p,'rt')as f:
            s,m0=load(f);h.update((' '.join(map(str,('FMMQ1',*s,m0)))+'\n').encode());assert m0==r
            if perm is None:perm=next(t for t in permutations(range(3))if tuple(s[i]for i in t)==K)
            assert tuple(s[i]for i in perm)==K
            phase=[];indices=[]
            for l in range(3):
                x,y=perm[l],perm[(l+1)%3];trans=y!=(x+1)%3;a=y if trans else x;b=x if trans else y
                assert b==(a+1)%3
                phase.append(a);indices.append([(j*K[(l+1)%3]+i if trans else i*K[(l+1)%3]+j) for i,j in product(range(s[a]),range(s[b]))])
            hole={}
            if cert:
                for l,key in enumerate(('A_holes','B_holes','C_holes')):
                    if key not in cert:continue
                    a=phase.index(l);kk=tuple(indices[a][z]for z in cert[key])
                    assert all(not O[a][z]for z in kk);hole[a]=set(kk)
            def process(X):
                Z=[make([G[l]for w,G in X],K[l]*K[(l+1)%3])for l in range(3)]
                v=np.array([w for w,G in X],dtype=np.int64)
                for i in range(trials):
                    x=(Z[0]@A0[i])%P;y=(Z[1]@B0[i])%P
                    c=np.einsum('iab,ibc->iac',x.reshape(-1,2,2),y.reshape(-1,2,2),dtype=np.int64).reshape(-1,4)%P
                    c=c*v[:,None]%P
                    S[i]=(S[i]+O0[2].T@((Z[2].T@c)%P))%P
            for line in f:
                h.update(line.encode());w,G=read(line);w=w.numerator*pow(w.denominator,-1,P)%P
                H=[]
                for l in range(3):
                    a=phase[l];ii=indices[l]
                    H.append(tuple((ii[i],v)for i,v in G[a] if v%P))
                    if l in hole:assert all(i not in hole[l]for i,v in H[l])
                X.append((w,H));count+=1
                if len(X)==512:process(X);X=[]
            if X:process(X)
            assert count==r
        if cert:assert cert['sha256_uncompressed']==h.hexdigest()
        info=dict(id=j,local_shape=K,shape_in_archive=s,rank=r,source=str(p),source_hash=h.hexdigest(),permutation=perm,holes={k:sorted(v)for k,v in hole.items()},projection_exact_verify=chk)
        sizes.append(info);print('replayed',j+1,K,r,round(time.monotonic()-tick,2),flush=True)
    assert all(np.array_equal(Y,Z)for Y,Z in zip(expected,S,strict=True))
    assert sum(q['rank']for q in sizes)==n
    info=dict(shape=D,rank=n,prior=J['old'],saving=J['gain'],widths=widths,source=J['outer'],leaves=sizes,outer_exact_entries=outer_equations,noncommutative_prime=P,noncommutative_checks=trials,noncommutative_entries=m*n0*trials,seconds=time.monotonic()-tick)
    if inventory is not None:info.update(exact_inventory=Path(inventory).name,normal_exact_verification=J.get('normal_exact_verification',[]),old_portfolio=J.get('old_portfolio'))
    (HERE/('x'.join(map(str,D))+f'_m{n}_Q_B-E35-{suffix}-outer-hierarchy.json')).write_text(json.dumps(info,indent=2)+'\n')
    print({k:v for k,v in info.items()if k!='leaves'},flush=True)
if __name__=='__main__':run(tuple(map(int,sys.argv[1:4])),*sys.argv[4:])

"""Independent central gauge enumeration over every 7-column subset."""
from fmm_a231_rankone_factor_gauge_constraints import *
import subprocess

def main():
 p=__import__('argparse').ArgumentParser();p.add_argument('seed',type=Path);p.add_argument('envelopes',type=Path);p.add_argument('out',type=Path);a=p.parse_args();n,T=data0(a.seed);A=json.loads(a.envelopes.read_bytes())['results'];R=[np.array(x['R'],dtype=np.int64) for x in A];S=[np.array(x['S'],dtype=np.int64) for x in A];P=R[1]@S[1].T
 X=f'{P.shape[0]} {P.shape[1]} {n[1]}\n'+'\n'.join(' '.join(map(str,row)) for row in P)+'\n'
 Z=subprocess.run(['./tmp/a244_gauge_brute'],input=X,text=True,capture_output=True,check=True,timeout=10).stdout.splitlines();_,num,n0=Z[-1].split();num,n0=int(num),int(n0);assert num==math.comb(len(S[1]),n[1]) and n0==len(Z)-1
 F=[];hist=Counter();seen=set()
 for z in Z[:-1]:
    p0=list(map(int,z.split()));I=list(zip(p0[::3],p0[1::3],p0[2::3]));Q=np.array([R[1][r] for s,r,g in I]);S0=np.array([S[1][s]*g for s,r,g in I]).T;assert np.array_equal(Q@S0,np.eye(n[1],dtype=np.int64));
    assert tuple(p0[::3]) not in seen;seen.add(tuple(p0[::3]));
    U=np.einsum('rij,jk->rik',T[0],S0,dtype=np.int64);V=np.einsum('ij,rjk->rik',Q,T[1],dtype=np.int64)
    C=R[0][np.max(np.abs(R[0]@U.transpose(0,2,1).reshape(-1,n[0]).T),axis=1)<=1];D=S[2][np.max(np.abs(S[2]@V.reshape(-1,n[2]).T),axis=1)<=1]
    r0=fmpz_mat(C.tolist()).rank() if len(C) else 0;r1=fmpz_mat(D.tolist()).rank() if len(D) else 0;assert r0<n[0] or r1<n[2]
    F.append(dict(normalized_central_cols=p0[::3],first_rank=r0,third_rank=r1));hist[r0,r1]+=1
 with a.out.open('x') as q:json.dump(dict(source=str(a.seed),exhaustive_central_column_sets=num,unimodular_dual_pairs=n0,
    exact_lateral_rank_histogram=[(i,j,m) for (i,j),m in sorted(hist.items())],all_excluded=True,certificate_rows=F),q,indent=2);q.write('\n')
 print(dict(central_column_sets=num,central_bases=n0,rank_hist=hist),flush=True)
if __name__=='__main__':main()

"""Independent row-rank and BnB certification of all A175 parity packets."""
from fmm_a178_parity_bnb_audit import *

def rowrank(V):
    B={}
    for w in V:
        while w:
             k=w.bit_length()-1
             v=B.get(k)
             if v is None:B[k]=w;break
             w^=v
    return len(B)

def solve(R,x,I,sec):
    n=len(I);assert n<=256
    P=set(R.values());S=sorted(P,key=lambda z:(z.bit_count(),z));cap=x.bit_count()-1
    if cap<0:return 'UNSAT',0
    for i,u in enumerate(S):
         for v in S[:i]:
             z=u^v
             if z.bit_count()<=10:P.add(z)
    W=(1<<64)-1
    txt=f'{n} {len(P)} {cap} {sec}\n'+'\n'.join(' '.join(str((w>>(j*64))&W) for j in range(4))+' '+str((w&x).bit_count()%2) for w in sorted(P,key=lambda z:(z.bit_count(),z)))+'\n'
    A=subprocess.run(['./tmp/a178_parity_bnb'],input=txt,text=True,capture_output=True,check=True).stdout.splitlines()
    st,N,*rest=A[0].split()
    if st=='SAT':
        x0=sum(1<<int(s) for s in A[1].split());assert x0.bit_count()<x.bit_count() and all(((w&x).bit_count()^(w&x0).bit_count())%2==0 for w in R.values())
    return st,int(N)

def main():
    import argparse
    p=argparse.ArgumentParser();p.add_argument('matroid',type=Path);p.add_argument('native',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=10);a=p.parse_args();Z=json.loads(a.matroid.read_bytes());T=Z['column_directions'];S=[];C={}
    sh,U=srcdata(a.native);assert list(sh)==Z['format'];N=[primitive_triple(w)[0] for w in U];L=[bcol((w,1),sh) for w in N];U0=Counter(L);Anchor={z for z,n in U0.items() if n%2}
    B=[bcol((w,1),sh) for w in T];assert len(set(B))==len(B)
    for W in Z['binary_matroid_components']:
        T0=T[:W['binary_columns']];B0=B[:len(T0)];r,K=kernel(B0);R=cols(T0,sh)
        exact_global_rank=rowrank(R.values());assert exact_global_rank==r==W['rank']
        assert len(K)==W['num_components'] and sorted(j for I,G in K for j in I)==list(range(len(T0)))
        total=0;rows=[];q=0
        for I,G in K:
            nr=cols([T0[i] for i in I],sh);h=rowrank(nr.values());q+=h;assert h+len(G)==len(I)
            x=sum(1<<j for j,i in enumerate(I) if B0[i] in Anchor);n=x.bit_count()
            if not G or not n:st,N='UNSAT',0
            else:
                k=tuple(I),x
                if k not in C:C[k]=solve(nr,x,I,a.seconds)
                st,N=C[k]
            rows.append(dict(indices=I,rank=h,anchor=n,proof_status=st,branches=N));
            if st=='UNSAT':total+=n
        assert q==exact_global_rank # independent check of genuine direct-sum parity, not merely local solvers
        Q=dict(last_source=W['last_source'],binary_columns=len(T0),global_row_rank=r,sum_packet_row_ranks=q,
              all_anchor_ones=sum(row['anchor'] for row in rows),components=len(rows),unresolved=[u for u in rows if u['proof_status']!='UNSAT'],
              independent_parity_lower_bound=total,packet_certificates=rows)
        S.append(Q);print({k:v if not isinstance(v,list) else len(v) for k,v in Q.items()},flush=True)
    with a.out.open('x') as q:json.dump(dict(source=str(a.matroid),native=str(a.native),results=S),q,indent=2);q.write('\n')
if __name__=='__main__':main()

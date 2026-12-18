"""Map exact parity rows to native BnB and verify any solutions against raw support."""
from fmm_a177_active_parity_packing import *
import subprocess

def main():
    import argparse
    p=argparse.ArgumentParser();p.add_argument('matroid',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=30);p.add_argument('--max-enhanced-weight',type=int,default=10);a=p.parse_args();Z=json.loads(a.matroid.read_bytes());T=Z['column_directions'];S=[];C=set()
    for W in Z['binary_matroid_components']:
        H=[s for s in W['components'] if s['exact_minimum'] is None];assert len(H)==1
        K=H[0];I=K['directions'];x=sum(1<<j for j,i in enumerate(I) if i in K['anchor']);R=cols([T[i] for i in I],Z['format']);O=set(R.values());
        if tuple(I) in C:continue
        C.add(tuple(I));E=set(O);H0=sorted(O,key=lambda z:(z.bit_count(),z))
        for i,u in enumerate(H0):
             for v in H0[:i]:
                 w=u^v
                 if w.bit_count()<=a.max_enhanced_weight:E.add(w)
        X=f'{len(I)} {len(E)} {x.bit_count()-1} {a.seconds}\n';m=(1<<64)-1
        X+='\n'.join(' '.join(str((w>>(j*64))&m) for j in range(4))+' '+str((w&x).bit_count()%2) for w in sorted(E,key=lambda z:(z.bit_count(),z)))+'\n'
        Q=a.out.with_name(a.out.stem+'-packet-'+str(len(I))+'.txt')
        with Q.open('x') as q:q.write(X)
        A=subprocess.run(['./tmp/a178_parity_bnb'],input=X,text=True,capture_output=True,check=True).stdout.splitlines()
        st,*n=A[0].split();n=list(map(int,n));Z0=dict(last_source=W['last_source'],packet_cols=len(I),cap=x.bit_count()-1,raw_rows=len(O),augmented_rows=len(E),status=st,
           nodes=n[0],contradiction_leaves=n[1],packing_prune=n[2],solution_leaves=n[3],data=str(Q));
        if st=='SAT':
            v=sum(1<<j for j in map(int,A[1].split()));assert v.bit_count()<x.bit_count() and not any((w&v).bit_count()%2!=(w&x).bit_count()%2 for w in O)
            Z0.update(solution=[I[j] for j in indices(v)],weight=v.bit_count(),local_active_anchor=K['anchor'])
        if st=='UNSAT':Z0['global_parity_lower_bound']=W['parity_lower_bound']-K['raw_complement_lower_bound']+x.bit_count()
        S.append(Z0);print(Z0,flush=True)
    with a.out.open('x') as q:json.dump(dict(source=str(a.matroid),results=S),q,indent=2);q.write('\n')
if __name__=='__main__':main()

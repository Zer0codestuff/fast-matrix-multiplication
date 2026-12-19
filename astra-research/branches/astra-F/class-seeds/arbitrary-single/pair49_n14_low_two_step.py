#!/usr/bin/env python3
"""Certify a lower bound with a second substitution at exceptional factor lines."""
from local_koszul_bounds import *

def scan(T,R,m,lower):
    a,b=(m+1)%3,(m+2)%3
    inp=' '.join(map(str,[len(T)]+[row[k] for row in T for k in (m,a,b)]))+chr(10)
    Z=subprocess.run([str(H/'local_koszul_line_scan.run'),*map(str,(R[m],R[a],R[b],lower-1,2048))],
                     input=inp,encoding='utf-8',capture_output=True,check=True)
    L=Z.stdout.splitlines();word,D,cap,k=L[-1].split()
    assert word=='complete';D,cap=map(int,(D,cap));p=(R[m]-2)//2
    assert cap==(lower-1)*D
    Q={u:((h+D-1)//D,m,p,h,D) for u,h in (map(int,l.split()) for l in L[:-1])}
    assert len(Q)==(1<<R[m])-1
    return Q

def lower12(T,R,preferred,strong=False):
    for m in sorted(range(3),key=lambda j:(j!=preferred,R[j])):
        B=scan(T,R,m,11)
        bad=[u for u,b in B.items() if b[0]<11]
        if len(bad)>12 or (bad and not strong):continue
        for u in bad:
            U,P=projected(T,R,m,[u]);w=threshold_bound(U,P,11,m)
            if w[0]<11:break
            B[u]=w
        else:return (m,B)
    return None

if __name__=='__main__':
    import argparse
    a=argparse.ArgumentParser()
    a.add_argument('--bounds',default='pair49_n14_low_prepass_lowpilot.json');a.add_argument('--tag',default='_prefix')
    a.add_argument('--strong',action='store_true');a.add_argument('--only',nargs='*',type=int);a.add_argument('--all',action='store_true')
    args=a.parse_args();F=json.loads((H/args.bounds).read_text())['types']
    if args.only is not None:todo=set(args.only)
    elif args.all:todo={d['type'] for d in F if not d['proved_no_binary']}
    else:
        U=set(json.loads((H/'pair49_n14_checkpoint.json').read_text())['remaining_prefix_masks'])
        todo={d['type'] for d in F if set(d['masks'])&U}
    W=[];ct=Counter()
    for d in F:
        t=d['type']
        if t not in todo:continue
        B=d['certificate'];T=d['terms'];R=d['rank_type'];T0=time.monotonic();rec=[]
        if 'nested_substitution' not in B:B['nested_substitution']=[]
        for m,num,dist,X in B['substitution']:
            bad=sorted(int(u) for u,b in X.items() if b[0]<12)
            cnt=0
            for u in bad:
                U,Q=projected(T,R,m,[u]);w=lower12(U,Q,m,args.strong)
                if w is None:continue
                B['nested_substitution'].append((m,u,w))
                # Tagged separately from flattened Koszul certificates.
                X[str(u)]=(12,None,None,None,None)
                cnt+=1
            L=min(z[0] for z in X.values())+1
            B['lower']=max(B['lower'],L)
            rec.append((m,num,len(bad),cnt,L))
        B['substitution']=[(m,num,all(x[0]>=12 for x in X.values()),X) for m,num,dist,X in B['substitution']]
        # Along any active factor the quotient loses at least one product.
        # Check the directional span at both neighboring target lengths;
        # nonzero coeffs of a concise tensor must span its entire factor.
        for rr in (12,13):
            for m,num,dist,X in B['substitution']:
                if len(X)!=(1<<R[m])-1:continue
                V=[int(u) for u,q in X.items() if q[0]<rr]
                z=len(system_cols(V))
                if z<R[m]:
                    B.setdefault('threshold_direction_span',[]).append((rr,m,z,V))
                    B['lower']=max(B['lower'],rr+1)
                    if rr==13:d['proved_no_binary']=True
                    break
        print(t,R,len(d['masks']),B['lower'],rec,round(time.monotonic()-T0,3),flush=True)
        W.append(d)
        dst=H/f'pair49_n14_low_two_step{args.tag}.json';tmp=dst.with_suffix('.tmp')
        tmp.write_text(json.dumps({'types':W},separators=(',',':'))+chr(10));tmp.replace(dst)

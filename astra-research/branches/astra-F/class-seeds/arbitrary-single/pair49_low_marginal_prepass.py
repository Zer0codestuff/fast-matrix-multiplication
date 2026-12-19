#!/usr/bin/env python3
"""Fast central Koszul scans plus stronger bounds on the eligible subset."""
from local_koszul_bounds import *

def main(args):
    F=json.loads((H/f'pair49_deep_removals_classified_n{args.radius}{args.tag}.json').read_text())
    r=args.radius-1
    out=[]
    K=set()
    if args.reuse_checkpoint:
        K=set(json.loads((H/args.reuse_checkpoint).read_text())['proved_masks'])
    for i,d in enumerate(F):
        R=d['rank_type'];T=d['terms'];q0=r-3
        if max(R)>=q0:continue
        if K.intersection(d['masks']):
            u={**d,'type':i,'proved_no_binary':True,
               'certificate':{'lower':r+1,'transferred_same_relation_class':sorted(K.intersection(d['masks'])),
               'substitution':[],'distinct_cuts':[]}}
            out.append(u)
            dst=H/f'pair49_n{args.radius}_low_prepass{args.tag}.json';tmp=dst.with_suffix('.tmp')
            tmp.write_text(json.dumps({'types':out},separators=(',',':'))+chr(10));tmp.replace(dst)
            print(i,R,len(d['masks']),'TRANSFER',flush=True)
            continue
        timer=time.monotonic();B=threshold_bound(T,R,r+1)
        C={'lower':B[0],'best':[B],'substitution':[],'distinct_cuts':[]}
        done=B[0]>r
        for m in range(3) if not done else ():
            a,b=(m+1)%3,(m+2)%3
            inp0=' '.join(map(str,[len(T)]+[row[k] for row in T for k in (m,a,b)]))+chr(10)
            Z=subprocess.run([str(H/'local_koszul_line_scan.run'),*map(str,(R[m],R[a],R[b],r-1,2048))],input=inp0,encoding='utf-8',capture_output=True,check=True)
            L=Z.stdout.splitlines();word,D,cap,k=L[-1].split()
            assert word=='complete';D,cap=map(int,(D,cap))
            p=(R[m]-2)//2
            assert cap==(r-1)*D
            ranks={u:((h+D-1)//D,m,p,h,D) for u,h in (map(int,l.split()) for l in L[:-1])}
            assert len(ranks)==(1<<R[m])-1
            if args.strong:
              for u,z in ranks.items():
                if z[0]>=r:continue
                U,Q=projected(T,R,m,[u]);y=threshold_bound(U,Q,r,m)
                if y[0]>z[0]:ranks[u]=y
            P=[u for u,b in ranks.items() if b[0]<r]
            distinct=all(b[0]>=r-1 for b in ranks.values())
            span=len(system_cols(P))
            C['substitution'].append((m,len(P),distinct,ranks))
            if span<R[m] or (distinct and len(P)<r):done=True;break
        u={**d,'type':i,'proved_no_binary':done,'certificate':C}
        out.append(u)
        print(i,R,len(d['masks']),B,[(m,k,j) for m,k,j,A in C['substitution']],done,round(time.monotonic()-timer,3),flush=True)
        dst=H/f'pair49_n{args.radius}_low_prepass{args.tag}.json';tmp=dst.with_suffix('.tmp')
        tmp.write_text(json.dumps({'types':out},separators=(',',':'))+chr(10));tmp.replace(dst)
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--radius',type=int,default=14);a.add_argument('--tag',default='');a.add_argument('--strong',action='store_true');a.add_argument('--reuse-checkpoint');main(a.parse_args())

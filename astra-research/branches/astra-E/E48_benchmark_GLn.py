"""Controlled model comparisons: GL2 complete, higher axes coordinate or bounded."""
from pathlib import Path
from itertools import permutations,combinations
from time import perf_counter
import sys,json,subprocess
from E45_adaptive_outer_scan import p
from E48_outer_flag_gauges import read as outer_read
def read_mode(name,exact):
 if name.startswith('B'):
    F=json.load(open(p/f'E48-empirical-bounded-directions-{name}.json'))
    assert len(F)==len(exact)
    return F
 assert name=='GL2+coordinate'
 db=json.load(open(p.parents[2]/'.local/ref/renew/solven.json'))['schemes']
 db={q['file']:q for q in db if q.get('file')}
 F=[]
 for V in exact:
    R=V['source'];Q=R['shape'];T=outer_read(Q,db[R['file']]);U=[]
    for j,d in enumerate(Q):
        if d<=2:U.append(V['flags'][j]);continue
        L=[]
        for r in range(d):
            M=[]
            for H in combinations(range(d),r):
                value=sum(1<<t for t,P in enumerate(T)if not any(P[j][i,k]for i in H for k in range(P[j].cols))or not any(P[(j+2)%3][i,k]for k in H for i in range(P[(j+2)%3].rows)))
                if not any(value|g==g for g,_ in M):
                    M=[(g,h)for g,h in M if value|g!=value];M.append((value,H))
            L.append(M)
        U.append(L)
    F.append({**V,'flags':U})
 return F

def scan(name,F,N):
 M=[]
 for V in F:
    a=V['source'];Q=a['shape'];S=V['flags'];r=a['rank']
    for P in permutations(range(3)):M.append((V['source_id'],P,[Q[x]for x in P],S,r))
 footer=[]
 for k,(i,P,K,S,r) in enumerate(M):
    footer.append(' '.join(map(str,(*K,r,k))))
    for a in P:
      for V in S[a]:footer.append(str(len(V))+' '+' '.join(str(s)+' '+str(i) for i,(s,_) in enumerate(V)))
 footer='\n'.join(footer)+'\n'
 keys=[(a,b,c)for a in range(1,N+1)for b in range(a,N+1)for c in range(b,N+1)]
 for base in ('expanded_astra','prior_project_plus_full_odd'):
    table=(p/f'E48-rank-table-{base}-adaptive-cap{N}.txt')
    runs=table.read_text();txt=f'{N} {len(M)}\n'+runs+footer
    Z={k:int(r)for k,r in zip(keys,runs.split(),strict=True)}
    with open(p/f'E48-gauge-benchmark-{name}-{base}-cap{N}.log','w') as err:
        r=subprocess.run([str(p/'E48_gauged_outer.run')],input=txt,text=True,stdout=subprocess.PIPE,stderr=err,check=True)
    W={tuple(x[:3]):x[4]for x in json.loads(r.stdout)}
    exact={tuple(x['shape']):x['gauged']for x in json.load(open(p/f'E48-gauged-outer-{base}-cap{N}.json'))['winners']}
    C=Z|W;D=Z|exact;assert all(D[k]<=C[k]for k in Z)
    P0=sorted(([C[k]-D[k],k,C[k],D[k]]for k in Z if D[k]<C[k]),reverse=True)
    targets=[(8,9,36),(13,16,16),(25,91,95),(82,91,94),(65,65,65),(93,93,93)]
    out=dict(cap=N,matched_base=base,scout=name,scout_direct_better_than_E45=len(W),exact_further=len(P0),max=P0[:20],targets=[[h,Z[h],C[h],D[h]]for h in targets])
    (p/f'E48-gauge-benchmark-{name}-{base}-cap{N}.json').write_text(json.dumps(out,indent=2)+'\n');print(out,flush=True)

def run(N,name):
 exact=json.load(open(p/'E48-exact-outer-rational-gauge-masks.json'))
 F=read_mode(name,exact)
 num=lambda G:sum(len(L)for V in G for A in V['flags']for L in A)
 U=[]
 for E,V in zip(exact,F,strict=True):
    for j,(A,B)in enumerate(zip(E['flags'],V['flags'],strict=True)):
        for r,(a,b)in enumerate(zip(A,B,strict=True)):
            sa,sb=({t[0]for t in x}for x in (a,b));assert all(any(v|w==w for w in sa)for v in sb)
            if sa!=sb:U.append([E['source_id'],j,r,len(sa),len(sb),max(v.bit_count()for v in sa),max(v.bit_count()for v in sb)])
 rec=dict(mode=name,exact_flags=num(exact),scout_flags=num(F),different_axes_residue=len(U),misses=U)
 (p/f'E48-gauge-benchmark-{name}-flag-counts.json').write_text(json.dumps(rec,indent=2)+'\n');print({k:v if k!='misses'else v[:8]for k,v in rec.items()},flush=True)
 if U:scan(name,F,N)
if __name__=='__main__':run(int(sys.argv[1]),sys.argv[2])

"""Exact local rank coverage of leg pairs on the E43 palette, no global claim."""
from collections import defaultdict, Counter, deque
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from functools import cache
from math import gcd,lcm
import gzip,json,time,sys
HERE=Path(__file__).resolve().parent
E=HERE.parent/'astra-E';sys.path.insert(0,str(E))
from merge_weighted_pairs_exact import load,read

def eliminate(columns,prime=None):
    # Row with one surviving coefficient forces that column coefficient zero
    # in any kernel vector. Peeling it preserves the entire exact kernel.
    links=defaultdict(set)
    for c,W in columns.items():
        for u,w in W.items():
            if w and (prime is None or w%prime):links[u].add(c)
    active=set(columns);queue=deque(u for u,V in links.items() if len(V)==1)
    while queue:
        u=queue.popleft();V=links[u]
        if len(V)!=1:continue
        c=next(iter(V));assert c in active;active.remove(c)
        for j in columns[c]:
            if c in links[j]:
                links[j].remove(c)
                if len(links[j])==1:queue.append(j)
    peeled=len(columns)-len(active);columns={c:columns[c] for c in active}
    seen={};rel=[]
    for col in sorted(columns,key=lambda i:(len(columns[i]),i)):
        X={i:w%prime for i,w in columns[col].items() if w%prime} if prime else dict(columns[col]);Y={col:1 if prime else F(1)}
        def upd(A,B,q):
            for i,c in B.items():
                b=A.get(i,0)-q*c
                if prime:b%=prime
                if b:A[i]=b
                else:A.pop(i,None)
        while X:
            h=min(X);a=X[h];T=seen.get(h)
            if T is None:
                z=pow(a,-1,prime) if prime else F(1,a)
                seen[h]=({i:b*z%prime if prime else b*z for i,b in X.items()}, {i:b*z%prime if prime else b*z for i,b in Y.items()});break
            J,K=T;upd(X,J,a);upd(Y,K,a)
        else:rel.append((col,Y))
    return peeled+len(seen),rel

def run(path,K0,K1,wide):
    start=time.monotonic();with_tags=path.with_name(path.name.removesuffix('.txt.gz')+'-tags.json');tags=json.loads(with_tags.read_text())
    with gzip.open(path,'rt') as s:
        S,n=load(s);Q=tuple(read(l) for l in s)
    d=(max(S)-1)//2;D=d;L=d-1;assert len(Q)==len(tags)==n
    special=(0,1,2,L);role=lambda j:f'fix{j}' if j in special else 'both' if j in K1 else 'Aonly' if j in K0 else 'other'
    reps={}
    for N in ((3,4) if wide else (3,)):
        for J in combinations(range(d),N):
            mask=tuple(sorted(role(j) for j in J))
            reps.setdefault(mask,J)
    @cache
    def col(k,t):
        a=(k+1)%3;b=(k+2)%3;B=S[b]*S[(b+1)%3];U=Q[t][1]
        return {i*B+j:u*v for i,u in U[a] for j,v in U[b]}
    out=[];unique={};P=65521;metrics=Counter()
    for C,J in sorted(reps.items(),key=lambda z:(len(z[0]),z[0])):
        groups={"tri-edge":[],"synthetic":[],"local-all":[]};js=set(J)
        for i,(k,V,t) in enumerate(tags):
            W=set(V)
            if W<=js:
                if k in ('tri','cube','edge'):groups['tri-edge'].append(i)
                groups['synthetic'].append(i);groups['local-all'].append(i)
            elif W<=js|{D} and W&js:
                groups['local-all'].append(i)
                if k in ('tri','cube'):groups['synthetic'].append(i)
        if not wide:del groups['tri-edge']
        for scope,A in groups.items():
            for mode in range(3):
                columns={a:col(mode,a) for a in A};r,s=eliminate(columns,P);metrics['modular_checks']+=1
                row=dict(roles=C,vertices=J,mode=mode,scope=scope,terms=len(A),rank_modP=r,exact=[])
                if s:
                    r0,s0=eliminate(columns);assert r0>=r;row['rank_Q']=r0
                    for pivot,v in s0:
                        X=defaultdict(F)
                        for k,c0 in v.items():
                            for i,w in columns[k].items():X[i]+=c0*w
                        assert pivot in v and not any(X.values());hh=lcm(*(c.denominator for c in v.values()));g=gcd(*(int(c*hh) for c in v.values()));q=tuple(sorted((i,int(c*hh)//g) for i,c in v.items()));
                        if q[0][1]<0:q=tuple((i,-j) for i,j in q)
                        row['exact'].append(dict(pivot=pivot,terms=q,checked_coordinates=len(X)));unique[q]=(pivot,C,J,mode,scope);metrics['verified_relations']+=1
                out.append(row)
        if len(out)%45<=9:print('packets',len(out),'stats',dict(metrics),'time',time.monotonic()-start,flush=True)
    report=dict(source=path.name,shape=S,prime=P,cutsets=[sorted(K0),sorted(K1)],scope='representative role-labelled local packets on this fixed raw E43 lift; no global or gauge-optimality claim',counts=dict(metrics),unique_relations=[dict(terms=q,pivot=p,roles=C,vertices=J,mode=m,scope=s,tags=[tags[i] for i,_ in q]) for q,(p,C,J,m,s) in unique.items()],packets=out,seconds=time.monotonic()-start)
    dest=HERE/f'E43-LOCAL-PAIR-SCOUT-{path.name.removesuffix(".txt.gz")}{"-wide" if wide else ""}.json';dest.write_text(json.dumps(report,indent=2)+'\n');print({k:v for k,v in report.items()if k not in ('unique_relations','packets')},'distinct',len(unique),flush=True)
if __name__=='__main__':run(Path(sys.argv[1]),set(map(int,sys.argv[2].split(','))),set(map(int,sys.argv[3].split(','))) if sys.argv[3] else set(),'--wide' in sys.argv)

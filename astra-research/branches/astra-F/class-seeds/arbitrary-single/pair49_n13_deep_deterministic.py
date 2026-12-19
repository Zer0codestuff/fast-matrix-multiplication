#!/usr/bin/env python3
"""Replay the three-mode forced-edge obstruction by finite matching, no SAT."""
from pair49_shrink import *
from itertools import product,combinations

def main(args):
    F=json.loads((H/args.file).read_text());A=F['allowed'];r=12
    b=min(range(3),key=lambda j:len(A[j]));a,c=[j for j in range(3) if j!=b]
    edge=defaultdict(set);bad=defaultdict(set)
    for K,M in (('forced',edge),('forbidden',bad)):
      for i,j,u,v in F[K]:
        M[i,u,j].add(v);M[j,v,i].add(u)
    checks=0;C=Counter();out=[];pivot=[]
    def compatible(U):
        rows=[(m,u) for m,T in enumerate(U) for u in T]
        I={e:j for j,e in enumerate(rows)};par=list(range(len(rows)));mode=[1<<m for m,u in rows]
        def find(j):
            while j!=par[j]:j=par[j]
            return j
        for m,v in rows:
            for n in range(m+1,3):
                if bad[m,v,n]&U[n]:return False
                for u in edge[m,v,n]&U[n]:
                    i,j=find(I[m,v]),find(I[n,u])
                    if i==j:continue
                    if mode[i]&mode[j]:return False
                    par[j]=i;mode[i]|=mode[j]
        return True
    def groups(U,m):
        out=[]; G=defaultdict(list)
        for u in A[m]:
            if bad[m,u,b]&U:continue
            R=edge[m,u,b]&U
            if len(R)>1:continue
            if len(R)==1:G[next(iter(R))].append(u)
            else:out.append([u])
        return out+list(G.values())
    def selections(G):
        for L in combinations(G,r):
          for U in product(*L):yield set(U)
    for V in combinations(A[b],r):
        x=set(V);G=groups(x,a);H0=groups(x,c)
        C['pivot12_sets']+=1
        if min(len(G),len(H0))<r:continue
        C['two_pair_survivors']+=1
        pivot.append((V,sorted(map(len,G)),sorted(map(len,H0))))
        for y in selections(G):
          for z in selections(H0):
            checks+=1
            if checks>args.cap:
                print('UNKNOWN cap',checks,dict(C),flush=True);return
            U=[None]*3;U[b]=x;U[a]=y;U[c]=z
            if compatible(U):out.append([sorted(W) for W in U])
    print('mode',b,'counts',dict(C),'three_mode_choices',checks,'survivors',len(out),flush=True)
    name=H/(Path(args.file).stem+'_matching.json')
    name.write_text(json.dumps({'pivot_mode':b,'counts':C,'pivot_survivors':pivot,'tested_three_mode_choices':checks,'survivors':out},separators=(',',':'))+chr(10))

if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('file',default='pair49_n13_deep_atoms_pair_cuts_0.json',nargs='?')
    a.add_argument('--cap',type=int,default=3000000);main(a.parse_args())

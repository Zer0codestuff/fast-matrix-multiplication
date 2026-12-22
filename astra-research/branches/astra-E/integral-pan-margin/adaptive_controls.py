#!/usr/bin/env python3
"""Matched cap64 baseline: strict seeds and all balanced coordinate outer stencils
of rank<=64 and max dimension<=8 from the pinned primary ZT catalogue."""
from pathlib import Path
from itertools import permutations, product
from collections import Counter
import re,sys,json,subprocess
P=Path(__file__).resolve().parent
S=P.parent/'integral-pan-ragged'
M=P.parent/'integral336-ternary/public-perminov-latest.git'
PIN='8e63d7055ba069f383fd67d16b3e4ac46bfc4828'
def git(*x):
    return subprocess.check_output(['git',f'--git-dir={M}',*x])
def parse_l(s,letter,x,y,digits=False):
    s=re.sub(r'\s+','',s); z={};t=s if s[0]in'-+' else '+'+s
    pp=r'([+-])'+letter+(r'([0-9]+)'if digits else r'([1-9])([1-9])')
    U=list(re.finditer(pp,t))
    assert ''.join(m.group(0) for m in U)==t,(s,letter,x,y)
    for m in U:
        if digits:q=int(m[2])-1;assert q>=0
        else:
            i,j=int(m[2])-1,int(m[3])-1
            assert 0<=i<x and 0<=j<y,(s,x,y)
            q=i*y+j
        assert q not in z
        z[q]=(-1 if m[1]=='-'else 1)
    return z

def parse(J):
    n=tuple(J['n']);m=J['m'];L=[]
    for i,w in enumerate(J['multiplications']):
        t,F=w.split('=',1);assert t.strip()=='m'+str(i+1)
        A,B=re.fullmatch(r'\s*\(([^()]*)\)\s*\*\s*\(([^()]*)\)',F).groups()
        L.append([parse_l(A,'a',*n[:2]),parse_l(B,'b',*n[1:]),{}])
    for w in J['elements']:
        t,F=w.split('=',1)
        i,j=map(int,t.strip()[1:]);i-=1;j-=1
        assert 0<=i<n[0]and 0<=j<n[2]
        for k,v in parse_l(F,'m',0,0,True).items():
            u=j*n[0]+i
            assert u not in L[k][2];L[k][2][u]=v
    assert len(L)==m and all(all(T)for T in L)
    D=Counter()
    for A,B,C in L:
        for i,j,k in product(A,B,C):D[i,j,k]+=A[i]*B[j]*C[k]
    E={(i*n[1]+j,j*n[2]+k,k*n[0]+i):1 for i,j,k in product(*map(range,n))}
    assert {q:v for q,v in D.items()if v}==E
    return n,L
def orientations(n,T):
    def mask(s):return sum(1<<i for i in set(s))
    U=[[(mask(i//n[(a+1)%3]for i in X[a]),mask(i%n[a]for i in X[(a+2)%3]))
        for a in range(3)]for X in T]
    for p in permutations(range(3)):yield tuple(n[i]for i in p),tuple(sorted(tuple(x[i]for i in p)for x in U)),p
def main():
    N=int(sys.argv[1])if len(sys.argv)>1 else 64
    O={};pr=[];errors=[]
    for p in git('ls-tree','-r','--name-only',PIN,'schemes/results/ZT').decode().splitlines():
        m=re.fullmatch(r'.*/(\d+)x(\d+)x(\d+)_m(\d+)_ZT.json',p)
        if not m:continue
        n=tuple(map(int,m.groups()[:3]));r=int(m[4])
        if max(n)>8 or r>64 or min(n)<2:continue
        J=json.loads(git('show',f'{PIN}:{p}'))
        try:n,T=parse(J)
        except Exception as e:
            errors.append((p,repr(e)));continue
        assert tuple(sorted(n))==tuple(sorted(map(int,m.groups()[:3])))
        assert len(T)==r
        j=len(pr);pr.append([p,n,r])
        for s,L,p1 in orientations(n,T):O.setdefault((s,L),(j,p1))
    # Standard signed Strassen if missing from catalogue.
    if not any(n==(2,2,2) and r==7 for _,n,r in pr):
        sys.path.insert(0,str(P.parent/'integral-pan-ternary'))
        from ternary_pan import U,V,W,check_strassen
        check_strassen()
        T=[[{i:v for i,v in enumerate(f)if v}for f in H] for H in zip(U,V,W)]
        j=len(pr);pr.append(['standard signed Strassen', (2,2,2),7])
        for s,L,p in orientations((2,2,2),T):O.setdefault((s,L),(j,p))
    L0=list(O)
    codes=[' '.join(map(str,(*s,len(T),i)))+'\n'+'\n'.join(' '.join(str(v)for fg in F for v in fg)for F in T)for i,(s,T)in enumerate(L0)]
    orig=(S/'strict-seeds.in').read_text()
    prices={}
    def table(data):
        z=subprocess.run([str(S/'strict-closure.run'),str(N)],input=data,text=True,capture_output=True,check=True)
        return {tuple(u[:3]):u[3]for l in z.stdout.splitlines()if(u:=list(map(int,l.split())))}
    prices=table(orig);initial=prices.copy();rec=[]
    desc=[dict(source=pr[O[k][0]],perm=O[k][1],shape=k[0])for k in L0]
    for it in range(1,8):
        inp=f'{N} {len(L0)}\n'+' '.join(map(str,prices.values()))+'\n'+'\n'.join(codes)+'\n'
        r=subprocess.run([str(P.parent/'E45_adaptive_outer.run')],input=inp,text=True,capture_output=True,check=True)
        W=json.loads(r.stdout)
        print('pass',it,len(W),flush=True,file=sys.stderr)
        rec.append(W)
        if not W:break
        orig+=''.join(' '.join(map(str,row[:3]+[row[4]]))+'\n' for row in W)
        prices=table(orig)
    out=dict(cap=N,seed_commit=PIN,exact_outers=len(pr),patterns=len(L0),failed_parse=errors,
          sources=desc,iterations=[len(w)for w in rec],
          prior=[(*k,r,prices[k])for k,r in initial.items() if prices[k]<r], recipes=rec,
          focus=[[s,initial[s],prices[s]] for s in ((56,56,57),(56,56,58),(57,57,57),(58,58,58),(48,49,49),(49,49,49),(50,50,50))])
    print(json.dumps(out,separators=(',',':')))
if __name__=='__main__':main()

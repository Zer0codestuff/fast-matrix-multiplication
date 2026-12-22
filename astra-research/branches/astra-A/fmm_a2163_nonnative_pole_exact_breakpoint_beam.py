#!/usr/bin/env python3
'''Search only actual contact/rank breakpoints after the new regular pole landing.'''
from pathlib import Path
from itertools import product,permutations
from fractions import Fraction as Q
from collections import defaultdict,Counter
import argparse,json,random,time
import fmm_a1237_portal_native_shears as m
from fmm_a1371_realize_connected_contact_cascade import flip
from fmm_a1373_bridge_local_flip_beam import factor_key,contacts
from fmm_a1445_exact_finite_flip_breakpoints import paircols,find_parameters,contact_parameters
from fmm_a1245_portal_jet_rank_cleanup import shorten,tensor as expand,canon


def load(p):
 J=json.load(Path(p).open());return canon([[{j:Q(x)for j,x in enumerate(v)if Q(x)}for v in t]for t in zip(*(J[k]for k in 'uvw'))])

def plus(S,i,j,h,t):
 a=(h+1)%3;b=(h+2)%3;A=[f.copy()for f in S[i]];B=[f.copy()for f in S[j]];
 C=[f.copy()for f in A];C[h]={k:t*v for k,v in B[h].items()};m.add(A[h],C[h],-1)
 if not A[h]or m.ray(B[h])!=m.ray(C[h]):return None
 C,B=flip(C,B,h,Q(1));return [A if k==i else B if k==j else v for k,v in enumerate(S)]+[C]

def height(S):return max(max(abs(x.numerator),x.denominator)for f in S for v in f for x in v.values())

def main():
 p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--beam',type=int,default=35);p.add_argument('--tag',default='scan0');Q0=p.parse_args();u=time.monotonic();rng=random.Random(2163);D0=load('FMM-A2157-r17-alternate-chart-lift-result-TERNARY-EXACT-0.json');T=expand(D0);P=[]
 for name in ['FMM-A2162-core17-minusone-landing-EXACT.json','FMM-A2162-core17-infty-landing-EXACT.json','FMM-A2160-core17-param--2-1-exact.json']:
    S=load(name);assert expand(S)==T;P.append((S,[name]))
 O=[];seen=set();best=17;hit=None
 for level in range(7):
    if time.monotonic()-u>=Q0.seconds or not P:break
    R=[];stats=Counter()
    for S,path in P:
        C=defaultdict(list)
        for h in range(3):
            for i,t in enumerate(S):C[h,m.ray(t[h])].append(i)
        H=[(h,i,j)for (h,k),J in C.items()for i,j in permutations(J,2)]
        banks=[[paircols(t,h)for t in S]for h in range(3)]
        for h,i,j in H:
            if time.monotonic()-u>=Q0.seconds:break
            R0,K=find_parameters(S,h,i,j,banks);R1=contact_parameters(S,h,i,j);stats['pencils']+=3
            L=set(R0)|set(R1)
            if level<2:L|={Q(-2),Q(-1),Q(1),Q(2)}
            for s in L:
                if max(abs(s.numerator),s.denominator)>16:continue
                A,B=flip(S[i],S[j],h,s);U=[A if k==i else B if k==j else t for k,t in enumerate(S)];U=[t for t in U if all(t)]
                k=factor_key(U)
                if k in seen:continue
                seen.add(k);stats['visited']+=1
                if height(U)>64:continue
                if s in R0 or len(U)<len(S):U=shorten(U);stats['exact trims attempted']+=1
                if len(U)<len(S):stats['exact width lowerings']+=1
                if len(U)<best:
                    assert expand(U)==T
                    best=len(U);hit=[U,path+[(h,i,j,str(s),R0.get(s),list(R1.get(s,())))]];break
                a,b=contacts(U);R.append((len(U),-(len(R1.get(s,()))+int(s in R0)), -a,height(U),U,path+[(h,i,j,str(s))]))
            if hit:break
        if hit:break
        if level<=1 and len(S)<=18:
            # Genuine inter-pair preparations, then their exact contacts
            # are considered on the next beam. Width debt is bounded.
            for n in range(20):
                i,j=rng.sample(range(len(S)),2);h=rng.randrange(3)
                if m.ray(S[i][h])==m.ray(S[j][h]):continue
                U=plus(S,i,j,h,Q(rng.choice((-1,1))))
                if U is None or any(not all(t)for t in U)or factor_key(U)in seen:continue
                a,b=contacts(U);R.append((len(U),-1,-a,height(U),U,path+[('plus',h,i,j)]));stats['plus']+=1
    print('depth',level,'parents',len(P),'new',len(R),'stats',dict(stats),flush=True);O.append(dict(depth=level,parents=len(P),offered=len(R),stats=stats))
    if hit:break
    R.sort(key=lambda z:z[:4]);P=[(x[4],x[5])for x in R[:Q0.beam*3//4]];B=[x for x in R if x[0]>17]
    if B:P.extend((x[4],x[5])for x in B[:Q0.beam//4])
 if hit:
    T,path=hit;Path(f'FMM-A2163-{Q0.tag}-core17-reduced-r{best}-VERIFIED.json').write_text(json.dumps(dict(path=path,terms=[[[j,str(v)]for j,v in x.items()] for t in T for x in t]),separators=(',',':'))+'\n')
 print('verified best',best,'outcome','candidate'if hit else 'bounded unclosed',flush=True)
 Path(f'FMM-A2163-{Q0.tag}-nonnative17-pole-breakpoints-result.json').write_text(json.dumps(dict(best=best,found=bool(hit),levels=O),indent=2)+'\n')
if __name__=='__main__':main()

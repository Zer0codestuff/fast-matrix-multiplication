#!/usr/bin/env python3
"""Strengthen factor-line substitutions with exact [12,8] code-weight shadows."""
from local_koszul_bounds import *
from local_factor_code_weight_replay import spectra,ranks
from random import Random

def direct_slice(T,R,t,m,v):
    # Present the m-mode factor as the column space, i.e. columns
    # are explicit bitmasks in the soon-projected m-mode.
    other=3-t-m
    cols=[xor_words(x[m] for x in T if (x[other]>>j&1) and (x[t]&v).bit_count()%2) for j in range(R[other])]
    return list(system_cols(cols).values())

def quotient_profiles(T,R,m,t):
    D=R[m]
    # Functionals on quotient-by-u in mode m are exactly the
    # functionals on the original mode that annihilate u.
    if m==t:
        assert D==9
        z=ranks(T,R,m);out={}
        for u in range(1,1<<D):
            C=Counter(k for v,k in enumerate(z) if not (v&u).bit_count()%2)
            out[u]=tuple(C[i] for i in range(13))
        return out
    assert R[t]==8
    drops=[[0]*13 for _ in range(1<<D)]
    base=Counter()
    for v in range(1<<R[t]):
        U=direct_slice(T,R,t,m,v);j=len(U);base[j]+=1
        L=[0]
        for x in U:L.extend([x^y for y in L])
        for u in L[1:]:drops[u][j]+=1
    out={}
    for u in range(1,1<<D):
        A=tuple(base[j]+(drops[u][j+1] if j<12 else 0)-drops[u][j] for j in range(13))
        assert min(A)>=0 and sum(A)==256
        out[u]=A
    return out

@lru_cache(maxsize=1)
def catalogue():
    A=[]
    for du,V,_ in spectra(12):
        s=0;z=[]
        for w in V:s+=w;z.append(s)
        A.append(tuple(z))
    return A

@lru_cache(maxsize=65536)
def allowed(profile):
    if profile[0]!=1:return True # not necessarily concise in this eight-dimensional mode
    s=0;E=[]
    for x in profile:s+=x;E.append(s)
    assert E[-1]==256
    for A in catalogue():
        if all(x<=y for x,y in zip(A,E)):return True
    return False

def verify_sample(T,R,m,t,Q,seed):
    rr=Random(seed)
    for u in rr.sample(range(1,1<<R[m]),min(6,(1<<R[m])-1)):
        V,D=projected(T,R,m,[u]);z=Counter(ranks(V,D,t))
        assert tuple(z[i] for i in range(13))==Q[u],(m,t,u)

def main(args):
    F=json.loads((H/args.bounds).read_text())['types']
    Z=set(json.loads((H/'pair49_n14_checkpoint.json').read_text())['proved_masks'])
    ct=Counter();out=[]
    for i,d in sorted(((d['type'],d) for d in F if not d['proved_no_binary']),key=lambda z:(-len(z[1]['masks']),z[0])):
        if set(d['masks'])<=Z or (args.ids and i not in args.ids):continue
        timer=time.monotonic();R=d['rank_type'];T=d['terms'];B=d['certificate']
        y={'type':i,'masks':d['masks'],'closed':False,'modes':[]}
        for m,num,distinct,W in B['substitution']:
            ts=[t for t in range(3) if (t==m and R[m]==9) or (t!=m and R[t]==8)]
            if not ts:continue
            C={int(u):q for u,q in W.items()};A={u for u,b in C.items() if b[0]<13};covered={}
            for t in ts:
                Q=quotient_profiles(T,R,m,t)
                if i%7==0:verify_sample(T,R,m,t,Q,i+m+t)
                for u in list(A):
                    if allowed(Q[u]):continue
                    covered[u]=(t,Q[u]);A.remove(u)
            y['modes'].append({'mode':m,'rank_type':R,'distinct':distinct,'before':num,'after':sorted(A),'projected_exclusions':covered})
            ct['directions_excluded']+=len(covered)
            if len(system_cols(A))<R[m] or (distinct and len(A)<13):
                ct['masks_excluded']+=len(d['masks']);ct['types_excluded']+=1;y['closed']=True;break
        out.append(y)
        print(i,R,len(d['masks']),[(u['mode'],u['before'],len(u['after'])) for u in y['modes']],y['closed'],
              dict(ct),round(time.monotonic()-timer,3),flush=True)
        dst=H/'pair49_dps_n14_projected_weight_code.json';tmp=dst.with_suffix('.tmp')
        tmp.write_text(json.dumps({'counts':ct,'types':out},separators=(',',':'))+chr(10));tmp.replace(dst)
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--bounds',default='pair49_n14_low_two_step_wholelow.json');a.add_argument('--ids',type=int,nargs='*')
    main(a.parse_args())

"""Simultaneous disjoint physical flips via a compressed exact rank-one-update criterion."""
from pathlib import Path
import itertools as it,json,collections as co,time,math,random
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1371_realize_connected_contact_cascade import flip
from fmm_a1373_bridge_local_flip_beam import factor_key
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import outer
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1245_portal_jet_rank_cleanup import shorten,tensor as expand

def read(p):
    H=json.loads(Path(p).read_text());S=[[{i:Q(v)for i,v in W}for W in U]for U in H['formula']]
    return H,S
def diff(V,U):
    W=V.copy();m.add(W,U,-1);return W
def pair(F,h):return outer(F[(h+1)%3],F[(h+2)%3])
def groups(S):
    cases=[]
    for g in range(3):
        Q0=co.defaultdict(list)
        for i,F in enumerate(S):Q0[m.ray(F[g])].append(i)
        cases.extend((g,i,j)for L in Q0.values()for i,j in it.permutations(L,2))
    return cases
def data(S,h,cases):
    P={}
    def red(W):
        R={};V=W.copy()
        for k,(A,H)in P.items():
            if (v:=V.get(k,0)):m.add(V,A,-v);m.add(R,H,v)
        return V,R
    for i,F in enumerate(S):
        V,W=red(pair(F,h))
        assert V,('noninjective base dictionary',h,i)
        p=min(V);k=V[p];H={i:Q(1)};m.add(H,W,-1)
        P[p]=({t:c/k for t,c in V.items()},{j:c/k for j,c in H.items()})
    out=[]
    for g,i,j in cases:
        o,p=flip(S[i],S[j],g,Q(0));u,v=flip(S[i],S[j],g,Q(1))
        A=diff(pair(u,h),pair(o,h));B=diff(pair(v,h),pair(p,h))
        assert all(m.ray(F)==m.ray(G)for U,V in ((o,S[i]),(p,S[j]))for F,G in zip(U,V))
        # At zero the two dyads can be rescaled, depending on which factor was held out.
        # Undo these changes of gauge so the simultaneous pencils share the base dictionary.
        def base_scale(F,G):
            x,y=pair(F,h),pair(G,h);k=min(x)
            assert m.ray(x)==m.ray(y)
            return y[k]/x[k]
        ai=base_scale(o,S[i]);aj=base_scale(p,S[j]);w=A or B
        if not w:continue
        k=min(w)
        d={t:z for t,z in ((i,ai*A.get(k,0)/w[k]),(j,aj*B.get(k,0)/w[k]))if z}
        for Z,scale in [(A,d.get(i,0)/ai),(B,d.get(j,0)/aj)]:
            W=Z.copy();m.add(W,w,-scale);assert not W, (g,h,i,j)
        e,c=red(w)
        out.append(dict(g=g,i=i,j=j,w=w,e=e,c=c,d=d))
    return out
def primod(W,p):
    a=math.lcm(*(Q(v).denominator for v in W.values()));G={i:int(v*a)for i,v in W.items()};b=math.gcd(*G.values())
    if not b:return {}
    return {i:z for i,v in G.items()if (z:=((v//b)%p))}
def rayp(W,p):
    if not W:return ()
    v=pow(W[min(W)],-1,p)
    return tuple(sorted((i,x*v%p)for i,x in W.items()))
def support_candidates(D):
    N=len(D);err=3
    Z=[primod(A['e'],err)for A in D];K=co.defaultdict(list)
    for i,W in enumerate(Z):K[rayp(W,err)].append(i)
    possible=set()
    for I in it.combinations(range(N),2):
        i,j=I;u,v=Z[i],Z[j]
        if not u or not v or rayp(u,err)==rayp(v,err):
            possible.add(I)
            possible.update(tuple(sorted((*I,k))) for k in range(N)if k not in I)
        else:
            for a in range(1,err):
                s={k:x for k in u.keys()|v.keys()if (x:=(u.get(k,0)+a*v.get(k,0))%err)}
                possible.update(tuple(sorted((*I,k)))for k in K[rayp(s,err)]if k not in I)
    return sorted(possible,key=lambda I:(len(I),I))
def dot(A,B):return sum(c*B.get(i,0)for i,c in A.items())
def try_support(A):
    _,ker=dependencies([D['e']for D in A])
    if not ker:return None
    # A finite union of proper linear hyperplanes cannot cover a Q-vector space.
    # Enforce full support and nonzero (VC)y for every chosen flip simultaneously.
    n=len(A);V=[[dot(P['d'],Q0['c'])for Q0 in A]for P in A]
    for i in range(n):
        if not any(k.get(i)for k in ker):return (None,'not full support')
        if not any(dot({j:v for j,v in enumerate(V[i])},k)for k in ker):return (None,'zero transfer')
    for s in range(2*n*(len(ker)-1)+1):
        y=[sum(pow(s,j)*k.get(i,0)for j,k in enumerate(ker))for i in range(n)]
        z=[sum(u*v for u,v in zip(row,y))for row in V]
        if all(y)and all(z):
            C={}
            for u,a in zip(y,A):m.add(C,a['c'],-u)
            T=[-u/v for u,v in zip(y,z)]
            assert all(T)
            return (T,'exact',C,V)
    raise AssertionError('moment curve guaranteed to avoid union of hyperplanes')

def run(S,path,lbl,t0,seen):
    D0=groups(S);ret=[];cnt=co.Counter()
    for h in range(3):
      D=data(S,h,D0)
      A=support_candidates(D)
      cnt['possible_mod3_'+str(h)]=len(A)
      for I in A:
        if time.monotonic()-t0>110:break
        p=[D[i]for i in I];sites={a[k]for a in p for k in ('i','j')}
        if len(sites)!=2*len(p):continue
        cnt['disjoint_'+str(len(I))]+=1
        T=try_support(p)
        if T is None:continue
        cnt['exact_relation_'+str(len(I))]+=1
        if T[0] is None:cnt[T[1]]+=1;continue
        u,_,c,V=T
        R=S.copy()
        for a,t in zip(p,u):R[a['i']],R[a['j']]=flip(S[a['i']],S[a['j']],a['g'],t)
        if not all(all(z for z in G)for G in R):
            # Zero atom is itself a valid shortening; independently remove only exact zeros.
            R=[F for F in R if all(F)]
        else:
            P,K=dependencies([pair(F,h)for F in R]);assert len(P)<len(S),(h,I,u)
        k=factor_key(R)
        if k in seen:continue
        seen.add(k);cnt['exact_endpoint_'+str(len(I))]+=1
        F=shorten(R);assert len(F)<len(S)
        assert m.brent(F)==36**3
        meta=dict(seed=path,orientation=h,width=len(p),terms=[[a['g'],a['i'],a['j'],str(t)]for a,t in zip(p,u)],
                  r=len(F),stock=len(S),transfer=[[str(x)for x in r]for r in V])
        print('exact',meta,flush=True)
        ret.append(meta);m.dump_tape(f'FMM-A1446-{lbl}-r{len(F)}-endpoint-{len(seen)}.json',F,meta)
        if len(F)<153:return ret,cnt
      if time.monotonic()-t0>110:break
    return ret,cnt
def main():
 t0=time.monotonic();rec=[];seen=set()
 for n in (25,24,23,17,16,13):
    p=f'FMM-A1440-external-operand-coverage-{n}.json' if n>=23 else f'FMM-A1436-targeted-third-plus-coverage-{n}.json' if n>=16 else f'FMM-A1422-exact-physical-coverage-{n}.json'
    if not Path(p).exists():continue
    H,S=read(p)
    Z,C=run(S,p,n,t0,seen)
    print(n,dict(C),flush=True);rec.append(dict(seed=n,stats=C,witnesses=Z))
    if time.monotonic()-t0>110 or any(z['r']<153 for z in Z):break
 with Path('FMM-A1446-disjoint-flip-rankone-updates-result.json').open('x')as file:json.dump(rec,file,indent=2)
if __name__=='__main__':main()

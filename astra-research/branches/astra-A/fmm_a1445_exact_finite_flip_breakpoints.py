"""Find all rational pair-dictionary rank-drop parameters of a single shared-line flip."""
from pathlib import Path
import itertools as it,json,collections as co,gzip,time,math,random
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1371_realize_connected_contact_cascade import flip
from fmm_a1373_bridge_local_flip_beam import factor_key
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue,outer
from fmm_a1245_portal_jet_rank_cleanup import shorten,tensor as expand

def read(p):
    H=json.loads(Path(p).read_text());S=[[{i:Q(v)for i,v in W}for W in U]for U in H['formula']]
    return H,S
def diff(V,U):
    W=V.copy();m.add(W,U,-1);return W
def wedge(A,B):
    W={}
    for i,a in A.items():
        for j,b in B.items():
            if i!=j:m.add(W,{(min(i,j),max(i,j)):a*b},1 if i<j else -1)
    return W
def mul(A,t):return{k:a*t for k,a in A.items()if a*t}
def roots(P):
    S=[p for p in P if any(p)]
    if not S:return None
    a,b,c=min(S,key=lambda p:(-max(i for i,v in enumerate(p)if v),sum(v!=0 for v in p)))
    if not c:
        if not b:return []
        G=[-a/b]
    else:
        d=Q(b*b-4*a*c)
        if d<0:return []
        x,y=math.isqrt(d.numerator),math.isqrt(d.denominator)
        if x*x!=d.numerator or y*y!=d.denominator:return []
        z=Q(x,y);G={(-b-z)/(2*c),(-b+z)/(2*c)}
    return sorted(t for t in G if all(A+B*t+C*t*t==0 for A,B,C in S))

def paircols(F,h):
    return outer(F[(h+1)%3],F[(h+2)%3])
def find_parameters(S,g,i,j,banks):
    A,B=S[i],S[j]
    A0,B0=flip(A,B,g,Q(0));A1,B1=flip(A,B,g,Q(1))
    R=co.defaultdict(list);generic_def=[]
    for h in range(3):
        P=pivots(V for k,V in enumerate(banks[h])if k not in (i,j))
        A0h=residue(paircols(A0,h),P);B0h=residue(paircols(B0,h),P)
        A1h=diff(residue(paircols(A1,h),P),A0h);B1h=diff(residue(paircols(B1,h),P),B0h)
        C0=wedge(A0h,B0h);C1=wedge(A1h,B0h);m.add(C1,wedge(A0h,B1h),1);C2=wedge(A1h,B1h)
        K=C0.keys()|C1.keys()|C2.keys()
        T=roots([(C0.get(k,0),C1.get(k,0),C2.get(k,0))for k in K])
        if T is None:
            generic_def.append(h)
            T=roots([(A0h.get(k,0),A1h.get(k,0),0)for k in A0h.keys()|A1h.keys()]+[(B0h.get(k,0),B1h.get(k,0),0)for k in B0h.keys()|B1h.keys()])
        if T is not None:
            for t in T:
                if t:R[t].append(h)
    return R,generic_def

def contact_parameters(S,g,i,j):
    A0,B0=flip(S[i],S[j],g,Q(0));A1,B1=flip(S[i],S[j],g,Q(1));D=co.defaultdict(set)
    for h in range(3):
        for k,U,V in [(i,A0[h],diff(A1[h],A0[h])),(j,B0[h],diff(B1[h],B0[h]))]:
            if not V:continue
            for l,F in enumerate(S):
                if l in (i,j):continue
                q=F[h];p=min(q)
                A=U.copy();m.add(A,q,-U.get(p,0)/q[p])
                B=V.copy();m.add(B,q,-V.get(p,0)/q[p])
                T=roots([(A.get(c,0),B.get(c,0),0)for c in A.keys()|B.keys()])
                if T:
                    for t in T:
                        if t and abs(t.numerator)<=32 and t.denominator<=32:D[t].add((h,k,l))
    return D

def main():
 t0=time.monotonic();rr=random.Random(1445);seeds=[]
 for n in (25,24,23):
    path=f'FMM-A1440-external-operand-coverage-{n}.json'
    if Path(path).exists():H,S=read(path);seeds.append((S,[n],set(H['packets'])))
 for n in (17,16):
    H,S=read(f'FMM-A1436-targeted-third-plus-coverage-{n}.json')
    seeds.append((S,[n],set(H['packets'])))
 best=153;best_off=155;out=[];sample={};seen=set()
 P=json.load(gzip.open('FMM-A1315-integral-portal-global-flip-isolation-result.json.gz','rt'))['packet_basis']
 Imax=0
 for depth in range(3):
    Beam=[]
    for S,path,I in seeds:
      st=co.Counter();cand=[]
      if time.monotonic()-t0>125:break
      for g in range(3):
        groups=co.defaultdict(list)
        for i,F in enumerate(S):groups[m.ray(F[g])].append(i)
        cand.extend((g,i,j)for L in groups.values()for i,j in it.permutations(L,2))
      rr.shuffle(cand);banks=[[paircols(F,h)for F in S]for h in range(3)]
      # First pass screens all exact pencils at orientation-agnostic shared-line pairs.
      for g,i,j in cand:
        if time.monotonic()-t0>125:break
        R,df=find_parameters(S,g,i,j,banks)
        st['pencils']+=3
        st['generically_deficient']+=len(df)
        C=contact_parameters(S,g,i,j)
        for t in set(R)|set(C):
            if time.monotonic()-t0>125:break
            X,Y=flip(S[i],S[j],g,t)
            if not all(X)or not all(Y):continue
            T=[X if k==i else Y if k==j else W for k,W in enumerate(S)]
            r=factor_key(T)
            if r in seen:continue
            seen.add(r)
            new=path+[dict(shared=g,pair=[i,j],t=str(t),rank_drop=R.get(t,[]),contacts=sorted(C.get(t,[])))]
            if t in R:
                st['rational_finite_rankdrop']+=1
                Z=shorten(T)
                if len(Z)<len(T):
                    st['exact_trim']+=1
                    assert m.brent(Z)==36**3
                    if len(Z)<=best_off:
                        T=Z;best_off=len(T)
                        print('exact trim',len(S),'to',len(T),'path',new,flush=True)
                        m.dump_tape(f'FMM-A1445-exact-breakpoint-witness-{st["exact_trim"]}-{len(T)}-{len(seen)}.json',T,dict(path=new,packets=sorted(I)))
                if len(T)<best:
                    best=len(T);print('new exact 6x6 rank',best,flush=True);return
            # Repeated new contacts are preferred, but include cases without immediate drop.
            if t in C:st['new_contact']+=1
            if t in R or len(C.get(t,()))>=2:
                Beam.append((len(T),-len(C.get(t,())),abs(t.numerator)+t.denominator,T,new,I))
            elif rr.random()<0.025:
                Beam.append((len(T),-1,abs(t.numerator)+t.denominator,T,new,I))
      print('depth',depth,'seed',path[0],'counts',dict(st),flush=True)
      out.append(dict(depth=depth,seed=path[0],stats=st))
    Beam.sort(key=lambda t:t[:3])
    seeds=[x[3:]for x in Beam[:6]]
    if not seeds or time.monotonic()-t0>125:break
 with Path('FMM-A1445-exact-finite-flip-breakpoints-result.json').open('x')as file:json.dump(dict(tests=out,best=best,best_old_reduced=best_off),file,indent=2)
if __name__=='__main__':main()

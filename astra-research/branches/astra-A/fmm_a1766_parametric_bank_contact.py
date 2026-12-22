"""Finite exact bank contact roots of one flip. Width-preserving, rational."""
from pathlib import Path
import collections as co,itertools as it,random,time,json
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1731_reciprocal_seed_two_plus_physical_realization import records
from fmm_a1765_paired_interface_exposure_oracle import inter
from fmm_a1445_exact_finite_flip_breakpoints import read,contact_parameters
from fmm_a1371_realize_connected_contact_cascade import plus,flip,attach_group
from fmm_a1373_bridge_local_flip_beam import factor_key
from fmm_a1245_portal_jet_rank_cleanup import tensor,shorten,canon
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1238_portal_parallel_exact_rebase import dependencies
def sk(F):
 return tuple(m.ray(U) for U in F)
def keys(F):
 return [(h,m.ray(U))for h,U in enumerate(F)]
def addv(F,G,z):
 T=F.copy();m.add(T,G,z);return T
def supportdict(S,ids):
 D=co.defaultdict(list)
 for i in ids:
    for key in keys(S[i]):D[key].append(i)
 return D
def root(U,V,B):
 # Cases of an existing generic intersection need no finite root.
 O=pivots(B);u=residue(U,O);v=residue(V,O)
 if not v:return None
 j=min(v);t=-u.get(j,0)/v[j]
 if t and not addv(u,v,t):return t
def all_roots(S,h,i,j,L,A,rankcheck=False):
 """Distinct spans from outsider-only groups; new literal/group pole rays
      are included independently as contact roots."""
 X0,Y0=flip(S[i],S[j],h,Q(0));X1,Y1=flip(S[i],S[j],h,Q(1))
 D=supportdict(S,[k for k in range(len(S))if k not in (i,j)])
 out=co.defaultdict(set)
 # All projective equality roots including when changing a single factor causes a grouped bank.
 for a,f,l in ((i,X0,X1),(j,Y0,Y1)):
    for b in range(3):
       p=f[b];q=addv(l[b],p,-1)
       if not q:continue
       for (g,W),J in D.items():
          if g!=b:continue
          t=root(p,q,[dict(W)])
          if t and addv(p,q,t):out[t].add(('literal',b,tuple(J)))
       for g in range(3):
          # g may coincide with the fixed axis of the flip; the other
          # member of the flip has constant b-factor and remains in this bank.
          if g==b or f[g]!=l[g]:continue
          fixed=D.get((g,m.ray(f[g])),())
          other=Y0 if a==i else X0
          if g==h: own=[other[b],*(S[k][b]for k in fixed)]
          else: own=[S[k][b]for k in fixed]
          if not own:continue
          for (k,W),J in D.items():
             if k==b or not set(J).isdisjoint(fixed):continue
             # We aim to touch a genuinely outside packet.
             if not any(not L[ii]&A for ii in J): continue
             z=[S[ii][b]for ii in J]
             if len(dependencies([*own,*z,p,q],m.P)[0])==len(own)+len(z)+2:continue
             t=root(p,q,[*own,*z])
             if not t:continue
             v=addv(p,q,t)
             if not v or residue(v,pivots(own))=={}:continue
             if not inter(list(pivots([v,*own]).values()),list(pivots(z).values())):continue
             out[t].add(('bank',b,tuple(J)))
 return out
def attach_options(S,L,A,limit):
 T=supportdict(S,range(len(S)))
 K=supportdict(S,[i for i in range(len(S))if not L[i]&A]);G=[]
 ar=[(g,tuple(I))for (g,q),I in T.items()if any(L[i]&A for i in I)]
 br=[(g,tuple(I))for (g,q),I in K.items()]
 for h in range(3):
    for g,I in ar:
       if g==h:continue
       u=list(pivots(S[i][h]for i in I).values())
       for k,J in br:
          if time.monotonic()>limit:return G
          if k==h or not set(I).isdisjoint(J):continue
          v=list(pivots(S[j][h]for j in J).values())
          w=inter(u,v)
          if w:G.append((h,g,k,I,J,w[0]))
 return G
def attached(S,L,A,z,limit):
 h,g,k,I,J,W=z
 try:
    U=attach_group(S,I,g,h,W);V=attach_group(S,J,k,h,W)
 except AssertionError:return
 removed=set((*I,*J)); NN=[j for j in range(len(S))if j not in removed]
 u=frozenset().union(*(L[i]for i in removed));K=A|u
 T=[*(S[j]for j in NN),*U,*V];M=[*(L[j]for j in NN),*([u]*(len(U)+len(V)))]
 i=len(NN);j=i+len(U)
 roots=all_roots(T,h,i,j,M,K) if time.monotonic()<limit else {}
 zz=(set(roots)|{Q(-1),Q(1)})
 for a in sorted(zz,key=lambda a:(-len(roots.get(a,())),max(abs(a.numerator),a.denominator)))[:3]:
    X,Y=flip(T[i],T[j],h,a)
    N=[X if k==i else Y if k==j else Z for k,Z in enumerate(T)]
    alive=[s for s,Z in enumerate(N)if all(Z)]
    yield [N[s]for s in alive],[M[s]for s in alive],K,dict(axis=h,t=str(a),root_contacts=len(roots.get(a,())),absorbed=sorted(u))
def main():
 t0=time.monotonic();limit=t0+93;R=random.Random(1766)
 _,S=read('FMM-A1725-six-reciprocal-contacts-t1-r153.json')
 P=json.loads(Path('FMM-A1725-reciprocal-transfer-actual-contact-packets-result.json').read_text())[0]['packet']
 raw=json.loads(Path('FMM-A1759-sharp-rational-two-plus-frontier-result.json').read_text())['full']
 raw=[(J,L)for J,L in raw if 'minimal4' in L]
 O={i:j for j,I in enumerate(P)for i in I}
 M=list(records(S,P,raw));R.shuffle(M)
 seen=set();counts=co.Counter();best=153;bestn=0;best_dump=0;base=tensor(S);A0=[]
 def evaluate(T,L,A,path):
    nonlocal best,bestn,best_dump
    code=factor_key(T)
    if code in seen:return
    seen.add(code);counts['distinct']+=1
    # Active expression evaluated separately; it is the only mutable part.
    inside=[F for F,a in zip(T,L)if A&a]
    O0=[F for F,a in zip(T,L)if not A&a]
    V=shorten(inside);n=len(V)+len(O0)
    if len(A)>bestn or n<best:
       bestn=max(bestn,len(A));best=min(best,n)
       if n<=153 or len(A)>=12:
          assert tensor(O0+V)==base and m.brent(O0+V)==36**3
          best_dump+=1
          m.dump_tape(f'FMM-A1766-full-root-exact-witness{best_dump}-cov{len(A)}-r{n}.json',O0+V,dict(path=path,coverage=sorted(A)))
       print('frontier',len(A),n,dict(counts),flush=True)
    return (n,-len(A),T,L,A,path)
 # Keep two or three seeds per exact static-full root; strong novelty is global coverage.
 for k0,(J,h,W,F,U)in enumerate(M):
    if time.monotonic()>limit-50:break
    I=set(it.chain.from_iterable(P[j]for j in J))
    outside=[i for i in range(153)if i not in I];A=frozenset(J);Y0=tensor([S[i]for i in I])
    for b in (1,2,3):
       j,k=[i for i in (1,2,3)if i!=b]
       try:L=plus(W[0],W[b],h,F[0],-F[b]);V=plus(W[j],W[k],h,-F[j],F[k])
       except AssertionError:continue
       T=[*(S[i]for i in outside),*L,*V,*U]
       ids=[len(outside),len(outside)+len(L)]
       H=[*(frozenset([O[i]])for i in outside),*([A]*(len(L)+len(V)+len(U)))]
       roots=all_roots(T,h,*ids,H,A);counts['starts']+=1;counts['finite_roots']+=len(roots)
       for z in sorted(set(roots)|{Q(1),Q(-1)},key=lambda q:(-len(roots.get(q,())),max(abs(q.numerator),q.denominator)))[:4]:
          X,Y=flip(T[ids[0]],T[ids[1]],h,z)
          B=[X if s==ids[0]else Y if s==ids[1]else Z for s,Z in enumerate(T)]
          alive=[s for s,Z in enumerate(B)if all(Z)]
          assert tensor([B[s]for s in alive if H[s]&A])==Y0
          entry=evaluate([B[s]for s in alive],[H[s]for s in alive],A,[dict(J=J,h=h,split=b,t=str(z),contacts=len(roots.get(z,())))])
          if entry:A0.append((entry[:2]+(-len(roots.get(z,())),),entry[2:]))
    if best<153:break
 A0.sort(key=lambda t:t[0]);beam=[];per=co.Counter()
 for _,e in A0:
    if per[e[-1][0]['J']]>=2:continue
    per[e[-1][0]['J']]+=1;beam.append(e)
    if len(beam)>=16:break
 print('roots',len(M),'sampled states',len(A0),'beam',len(beam),dict(counts),flush=True)
 for d in range(9):
    Next=[]
    for T,L,A,path in beam:
       if time.monotonic()>limit or best<153:break
       xx=attach_options(T,L,A,limit);R.shuffle(xx)
       xx.sort(key=lambda x:(-len(x[3])-len(x[4]),len(x[5])))
       counts['attachment_options']+=len(xx)
       for z in xx[:5]:
          if time.monotonic()>limit:break
          q=attached(T,L,A,z,limit)
          if q is None:continue
          for V,M,K,H in q:
             Q0=evaluate(V,M,K,path+[H])
             if Q0:Next.append((Q0[:2]+(-H['root_contacts'],),Q0[2:]))
    Next.sort(key=lambda t:t[0]);beam=[];per=co.Counter()
    for _,e in Next:
       if per[e[-1][0]['J']]>=3:continue
       per[e[-1][0]['J']]+=1;beam.append(e)
       if len(beam)>=12:break
    print('depth',d,'frontier',len(Next),'beam',len(beam),'best',best,'coverage',bestn,dict(counts),flush=True)
    if not beam or time.monotonic()>limit or best<153:break
 with Path('FMM-A1766-parametric-bank-contact-result.json').open('x')as file:json.dump(dict(full_minimal_four=len(raw),realizable_root_records=len(M),best=best,coverage=bestn,tally=counts),file,indent=2)
if __name__=='__main__':main()

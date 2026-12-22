"""Finite two-plus static interaction starts for the reciprocal 153 seed.
Uses projective F3 and rational confirmation; exact closures via bit rank prefilter.
"""
from pathlib import Path
import collections as co,itertools as it,json,time
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots
from fmm_a1316_one_plus_marginal_closure_census import extend
from fmm_a1440_external_operand_targeted_multibridges import bit
from fmm_a1319_one_plus_closure_rank_peeling import close
def mod3(W):return tuple((W.get(j,0).numerator*pow(W.get(j,0).denominator,-1,3))%3 for j in range(36))
def norm(x):
 a=next((v for v in x if v),0)
 return tuple(a*v%3 for v in x)if a else ()
def m3add(a,b,s):return tuple((x+s*y)%3 for x,y in zip(a,b))
def row_reduce(a,B):
 for k,b in sorted(B.items()): 
    if a[k]:a=m3add(a,b,-a[k])
 return a
def m3span(A):
 B={}
 for a in A:
    a=norm(row_reduce(a,B))
    if a:B[next(k for k,t in enumerate(a)if t)]=a
 return B
def plines(A):
 r=[]
 for i in range(len(A)):
    for z in it.product(range(3),repeat=len(A)-i-1):
       Y=A[i]
       for a,s in zip(A[i+1:],z):
          if s:Y=m3add(Y,a,s)
       r.append(norm(Y))
 assert len(r)==len(set(r)) and all(r)
 return r
def main():
 t0=time.monotonic()
 _,S=read('FMM-A1725-six-reciprocal-contacts-t1-r153.json')
 H=json.loads(Path('FMM-A1726-reciprocal-seed-one-plus-frontier-result.json').read_text())
 P=json.loads(Path('FMM-A1725-reciprocal-transfer-actual-contact-packets-result.json').read_text())[0]['packet']
 N=len(P)
 Q=[[list(pivots(S[i][h]for i in I).values())for h in range(3)]for I in P]
 B=[[[bit(z)for z in U]for U in W]for W in Q]
 F=[[[mod3(z)for z in U]for U in W]for W in Q]
 Lines=[[plines(W[h])for W in F]for h in range(3)]
 R={}
 def er(I,h):
    J=tuple(sorted(I));K=(J,h)
    if K not in R:R[K]=len(pivots(x for i in J for x in Q[i][h]))
    return R[K]
 fd=[[len(Q[i][h])for h in range(3)]for i in range(N)]
 for p in (Lines,):
    for L0 in p:
       A=[w for G in L0 for w in G];assert len(A)==len(set(A))
 front=co.defaultdict(set)
 for h,L0 in enumerate(Lines):
    G={w:i for i,L in enumerate(L0)for w in L};M=co.defaultdict(set);T=set();Z=set()
    for (a,i),(b,j)in it.combinations(G.items(),2):
       if i==j:continue
       I=tuple(sorted((i,j)))
       for s in (1,2):
          c=norm(m3add(a,b,s));assert c
          if c in G:
             k=G[c];assert k not in I
             T.add(tuple(sorted((*I,k))))
          for K in M[c]:
             if len(set(I+K))==4:Z.add(tuple(sorted(I+K)))
          M[c].add(I)
    T0={I for I in T if er(I,h)<sum(fd[i][h]for i in I)}
    Z.update(tuple(sorted((*I,j)))for I in T for j in range(N)if j not in I)
    z=0
    for I in Z:
       if any(T3 in T0 for T3 in it.combinations(I,3)):continue
       if er(I,h)<sum(fd[i][h]for i in I):
          front[I].add('minimal4');z+=1
    print('mode',h,'raw',len(T),len(Z),'exact',len(T0),z,'seconds',round(time.monotonic()-t0,1),flush=True)
 O=[frozenset(I)for I,t in H['closures']]
 for I in O:
    K=[j for j in range(N)if j not in I]
    for j in K:front[tuple(sorted((*I,j)))].add('attached')
    for h in range(3):
       c=m3span([v for i in I for v in F[i][h]]);want=er(I,h)
       if len(c)!=want:
          L=it.combinations(K,2)
       else:
          W=set();M0=co.defaultdict(set)
          for j in K:
             for v in Lines[h][j]:
                x=norm(row_reduce(v,c))
                if not x:
                   W.update(tuple(sorted((j,k)))for k in K if j!=k)
                else:
                   W.update(tuple(sorted((j,k)))for k in M0[x]if j!=k);M0[x].add(j)
          L=W
       for j,k in L:
          U=tuple(sorted((*I,j,k)))
          if er(U,h)<want+fd[j][h]+fd[k][h]:front[U].add('pair-to-closed')
 for I,J in it.combinations(O,2):
    K=tuple(sorted(I|J))
    if I&J:front[K].add('closed-overlap')
    elif any(er(K,h)<er(I,h)+er(J,h)for h in range(3)):front[K].add('closed-contact')
 print('raw exact candidates',len(front),'seconds',round(time.monotonic()-t0,1),flush=True)
 with Path('FMM-A1730-reciprocal-seed-two-plus-starts-result.json').open('x')as file:json.dump(dict(raw=[[I,sorted(V)]for I,V in front.items()]),file)
 Done={};M=co.defaultdict(list);counts=co.Counter()
 rb=[[len(extend({},W))for W in V]for V in B]
 for I in sorted(front,key=lambda i:(-len(i),i)):
    K=set(I);U=tuple(I);W=[]
    while U not in Done:
       W.append(U)
       r0=[er(U,h)for h in range(3)]
       C=[extend({},[x for j in U for x in B[j][h]])for h in range(3)]
       for j in range(N):
          if j in K:continue
          for h in range(3):
             if r0[h]==len(C[h]) and rb[j][h]==fd[j][h] and len(extend(C[h],B[j][h]))==r0[h]+rb[j][h]:continue
             if er((*U,j),h)<r0[h]+fd[j][h]:K.add(j);break
       U0=tuple(sorted(K))
       if U0==U:
          Done[U]=U;break
       U=U0
    V=Done[U]
    for K0 in W:Done[K0]=V
    M[V].append(I);counts[len(V),sum(len(P[i])for i in V)]+=1
 print('distinct genuine closures',len(M),'sizes',dict(counts),'seconds',round(time.monotonic()-t0,1),flush=True)
 R0=co.defaultdict(list);Z=co.Counter()
 for I in M:
    k=sum(len(P[i])for i in I)
    if k>40:Z[k]+=1;continue
    V,W=close(S,[P[j]for j in I]);J=tuple(sorted(it.chain.from_iterable(W)))
    R0[J].append(dict(I=I,steps=V,n=k,starts=len(M[I])))
 print('new core hist',dict(co.Counter(map(len,R0))),'untested larger closures',dict(Z),flush=True)
 with Path('FMM-A1730-reciprocal-seed-two-plus-exact-frontier-result.json').open('x')as file:
    json.dump(dict(packet=P,closures=[[I,len(L),L[0]]for I,L in M.items()],counts=[[k,v]for k,v in counts.items()],peels=[[J,V[0],len(V)]for J,V in R0.items()],large=Z),file,indent=2)
if __name__=='__main__':main()

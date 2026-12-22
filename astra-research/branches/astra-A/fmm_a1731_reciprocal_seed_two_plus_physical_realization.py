"""Bounded physical rank-155/cascade pilot from exact new reciprocal starts."""
from pathlib import Path
import itertools as it,json,collections as co,random,time
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1371_realize_connected_contact_cascade import plus,flip,attach_group,action
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1245_portal_jet_rank_cleanup import tensor,pairtrim,shorten,canon
from fmm_a1373_bridge_local_flip_beam import factor_key
def expose(S,I,h,W):
 for i in I:
    if m.ray(W)==m.ray(S[i][h]):return [S[j]for j in I],I.index(i)
 for g in range(3):
    if g==h:continue
    D=co.defaultdict(list)
    for i in I:D[m.ray(S[i][g])].append(i)
    for J in D.values():
       if len(J)<2 or residue(W,pivots(S[i][h]for i in J)):continue
       try:X=attach_group(S,J,g,h,W)
       except AssertionError:continue
       return [*X,*(S[i]for i in I if i not in J)],0
def records(S,P,raw):
 for J,V in raw:
    if 'minimal4'not in V:continue
    for h in range(3):
      B=[list(pivots(S[i][h]for i in P[j]).values())for j in J]
      F=[(j,v)for j,U in enumerate(B)for v in U]
      _,ker=dependencies([v for j,v in F])
      for e in ker:
        W=[{}for _ in range(4)]
        for i,z in e.items():
           j,v=F[i];m.add(W[j],v,z)
        if not all(W):continue
        X=[expose(S,tuple(P[j]),h,w)for j,w in zip(J,W)]
        if any(t is None for t in X):continue
        V0=[];rest=[];factor=[]
        for (T,k),w in zip(X,W):
           F0=T[k];rest.extend(Y for i,Y in enumerate(T)if i!=k)
           r=min(w);factor.append(w[r]/F0[h][r]);V0.append(F0)
        yield tuple(J),h,V0,factor,rest
def main():
 _,S=read('FMM-A1725-six-reciprocal-contacts-t1-r153.json')
 P=json.loads(Path('FMM-A1725-reciprocal-transfer-actual-contact-packets-result.json').read_text())[0]['packet']
 raw=json.loads(Path('FMM-A1730-reciprocal-seed-two-plus-starts-result.json').read_text())['raw']
 M=list(records(S,P,raw));print('rationally realized starts',len(M),flush=True)
 O={i:j for j,I in enumerate(P)for i in I};rr=random.Random(1731);rr.shuffle(M)
 M.sort(key=lambda t:-(len(t[-1]) + sum(1 for j in t[0]for i in P[j] if i in (0,1,2,3,4,5,90,91,92,93,94,95,132,133,134,146,147,152))))
 seen=set();t0=time.monotonic();R=[];hit=max([4]+[int(p.stem.split('coverage')[1].split('-')[0])for p in Path('.').glob('FMM-A1731-reciprocal-two-plus-coverage*-r*.json')]);best=153;C=co.Counter()
 baseline=tensor(S)
 for q,(J,h,W,F,U)in enumerate(M):
     if time.monotonic()-t0>72 or best<153:break
     I=set(it.chain.from_iterable(P[j]for j in J));O0=[i for i in range(153)if i not in I]
     A=frozenset(J);Y0=tensor([S[i]for i in I])
     for b in (1,2,3):
       p0,q0=[0,b],[i for i in (1,2,3)if i!=b]
       for scale in (Q(1),Q(-1)):
          try:
             L=plus(W[p0[0]],W[p0[1]],h,F[p0[0]],-F[p0[1]],scale,1)
          except AssertionError:continue
          try:R0=plus(W[q0[0]],W[q0[1]],h,-F[q0[0]],F[q0[1]],1,scale)
          except AssertionError:continue
          F0,F1=flip(L[0],R0[0],h,scale)
          V=[F0,F1,*L[1:],*R0[1:],*U]
          V=[X for X in V if all(X)]
          assert tensor(V)==Y0
          id0=factor_key(V)
          if id0 in seen:continue
          seen.add(id0);C['physical_starts']+=1
          X=[*(S[i]for i in O0),*V];Y=[*(frozenset([O[i]])for i in O0),*([A]*len(V))]
          K=A;path=[]
          for _ in range(8):
             G=action(X,Y,K,rr)
             if G is None:break
             X,Y,K,z=G;path.append(z)
             alive=[i for i,T in enumerate(X)if all(T)]
             if len(alive)!=len(X):
                C['zero_atoms_after_action']+=len(X)-len(alive)
                X=[X[i]for i in alive];Y=[Y[i]for i in alive]
          Ca=[F for F,z in zip(X,Y)if z&K]
          C['steps']+=len(path)
          if not all(all(x for x in A)for A in Ca):continue
          Ua=shorten(Ca)
          Fm=[F for F,z in zip(X,Y)if not z&K]+Ua
          summary=dict(J=list(J),h=h,split=b,scale=str(scale),terms=len(Fm),start=len(V),active=sorted(K),path=path)
          if len(K)>hit:
             hit=len(K);assert tensor(Fm)==baseline and m.brent(Fm)==36**3
             m.dump_tape(f'FMM-A1731-reciprocal-two-plus-coverage{hit}-r{len(Fm)}.json',Fm,summary.copy())
             print('physical coverage',hit,'width',len(Fm),'start',J,'h',h,flush=True)
          if len(Fm)<best:
             best=len(Fm);assert tensor(Fm)==baseline and m.brent(Fm)==36**3
             m.dump_tape(f'FMM-A1731-reciprocal-two-plus-improved-r{best}.json',Fm,summary.copy())
             print('new exact width',best,flush=True)
          R.append(summary)
          if best<153 or time.monotonic()-t0>72:break
       if best<153 or time.monotonic()-t0>72:break
 print('done',dict(C),'best',best,'coverage',hit,flush=True)
 with Path('FMM-A1731-reciprocal-seed-two-plus-physical-realization-result.json').open('x')as file:json.dump(dict(tally=C,starts=len(M),best=best,coverage=hit,hist=R),file,indent=2)
if __name__=='__main__':main()

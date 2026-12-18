"""Screen one interleaving between arbitrary original-mode rebasing stages."""
from fmm_a66_interleaved_envelopes import *
from fmm_a32_force_rank2_contact import full_candidates
from fmm_a34_force_smith_contact import force_general
from fmm_a31_contact_census import block,coord
from itertools import product
from fmm_a69_exact_span_reconstruction import choose

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('cuts',type=Path);p.add_argument('out',type=Path)
  p.add_argument('--seconds',type=int,default=80);p.add_argument('--exact-dependent',action='store_true');a=p.parse_args()
  start=time.monotonic();sh,T=data(a.input);D=[list(map(primitive,t)) for t in T]
  V=[[x[k][0] for x in D] for k in range(3)]
  J=json.loads(a.cuts.read_bytes());k=J['mode'];i,j=(k+1)%3,(k+2)%3
  X,Y=V[i],V[j];m,n=len(X[0]),len(Y[0])
  P0=[tensor(x,y) for x,y in zip(X,Y)]
  E0=targets(T)
  Kpairs=[(r,r) for r in range(len(T))]+[(v,u) for u,v in oris(E0,k)]
  G=[tensor(X[u],Y[v]) for u,v in Kpairs]
  basic={(X[u],Y[v]) for u,v in Kpairs}
  large=Elim([moddict(x) for x in G],P);assert len(large.hist)==len(G)
  if a.exact_dependent:
     prime_bases=tuple(Elim([{i:int(z)%p for i,z in t.items() if int(z)%p} for t in G],p) for p in (65521,65537))
  S,E,_old,_=saturation(G,m*n)
  O=BitBasis(m*n)
  for z in P0:O.insert(packd(z))
  O0=BitBasis(m*n)
  for z in P0:O0.insert(packd(z))
  W=[z for z in S if O.insert(packd(z))[0]]; q=len(W)
  B=BitBasis(m*n)
  for h,z in enumerate(W):assert B.insert(O0.reduce(packd(z))[0],{h:1})[0]
  aa,bb,cc=sh[k:]+sh[:k];Ct=[]
  for u in range(aa):
     for v in range(bb):
        z=packd({(v*cc+t)*(cc*aa)+t*aa+u:1 for t in range(cc)})
        Ct.append(pack(coeffs(B,O0.reduce(z)[0],q)))
  Q=[(quotient_witness(W,X,Y,k,i,j,m,n,a0['cut']),a0['cut']) for a0 in J['iterations']]
  D1=[]
  for a0,am,ids,_ in E0[k]:
     U=[primitive(r)[0] for r in (a0,)][0]
     D1.append(dict(a=U,am=list(map(calc_mod,U)),ids=ids,mask=sm(U),
                    B=[X[z] for z in ids],C=[Y[z] for z in ids],
                    Bm=[tuple(map(calc_mod,X[z])) for z in ids],
                    Cm=[tuple(map(calc_mod,Y[z])) for z in ids],
                    Bs=gm(X[z] for z in ids),Cs=gm(Y[z] for z in ids)))
  records=[];stats=Counter();complete=True
  for x,y in combinations(range(len(D1)),2):
    if time.monotonic()-start>a.seconds:complete=False;break
    gx,gy=D1[x],D1[y]
    for h in (i,j):
      sd='B' if h==i else 'C'
      A,C=gx[sd],gy[sd];Am,Cm=gx[sd+'m'],gy[sd+'m']
      lb,lc=len(A),len(C)
      if not gx[sd+'s']&gy[sd+'s']:continue
      if lb==lc==1:
         if A[0]!=C[0]:continue
         L=[A[0]]
      else:
         # Full independence of the original same-mode envelope implies
         # individual bases independent mod P on each side.
         if not model(Am+[tuple((-z)%P for z in c) for c in Cm],True,False):continue
         P0=model([tuple(map(F,a)) for a in A]+[tuple(-F(z) for z in c) for c in C])
         if not P0:continue
         L=[primitive(mix([tuple(map(F,a)) for a in A],c[:lb]))[0] for c in P0]
      stats['exact_shared_factor_subspaces']+=1
      # In an interleaved flip the exceptional new omitted factor is a
      # direction on the same projective line in both orientations.
      other=[]
      aa,bb=gx['a'],gy['a'];u=gx['mask']|gy['mask']
      for z,gz in enumerate(D1):
         if z in (x,y) or gz['mask']&u!=gz['mask']:continue
         if not model([gx['am'],gy['am'],[(-v)%P for v in gz['am']]],True,False):continue
         X0=model([tuple(map(F,aa)),tuple(map(F,bb)),tuple(-F(v) for v in gz['a'])])
         if X0:other.append(z)
      for u,v,G0,G1 in [(x,y,gx,gy),(y,x,gy,gx)]:
        Eplus=set(product(G0['B'],G1['C']))
        for z in other:
          G2=D1[z]
          if h==i:
            Eplus.update(product(G2['B'],G1['C']))
            Eplus.update(product(L,G2['C']))
          else:
            Eplus.update(product(G0['B'],G2['C']))
            Eplus.update(product(G2['B'],L))
        Eplus-=basic
        extra=[tensor(b,c) for b,c in sorted(Eplus)]
        stats['orientation_envelopes']+=1
        entry=dict(fixed_interleaving_mode=h,group0=G0['ids'],group1=G1['ids'],contact_space_dim=len(L),
                   exceptional_groups=[D1[z]['ids'] for z in other],cross_count=len(extra))
        if not gram(large,extra):
           if a.exact_dependent:
              extra,info=choose(G,extra,prime_bases);entry.update(info)
              if extra is not None:stats['resolved_exact_rational_dependencies']+=1
           else:extra=None
           if extra is None:
              stats['unresolved_modular_span_dependence']+=1;entry['excluded']=None;records.append(entry);continue
        E1=BitBasis(m*n);E1.B=list(E.B);S1=list(S); Z=[]
        for z in extra:
           y,d=adjoin(z,S1,E1)
           assert E1.insert(packd(y),{len(S1):1})[0]
           S1.append(y);Z.append(y)
        q1=q+len(Z);cou=[];M=(1<<q1)-1
        for (Fp,f),tag in Q:
           R0,R1=[],[];R=Fp+[f(z) for z in Z]
           for r in zip(*R):
              R0.append(pack([x for x,y in r]));R1.append(pack([y for x,y in r]))
           a0=[linrows(R0,q1),linrows(R1,q1),
               linrows([tradd(x,neg(y),M) for x,y in zip(R0,R1)],q1),linrows([tradd(x,y,M) for x,y in zip(R0,R1)],q1)]
           A0=tuple(sorted(set(a0)))
           if () not in A0:cou.append((A0,tag))
        H,iterate=eliminate(cou,q1,4096); span=[]
        for h0 in H:
           U=cokernel([vector(x,q1) for x in h0],q1)
           span.extend(pack([w.get(z,0) for z in range(q1)]) for w in U)
        r=len(linrows(span,q1));t=len(linrows(span+Ct,q1))
        entry.update(excluded=t>r,survivor_span=r,span_plus_contraction=t)
        stats['whole_rebased_envelope_excluded' if t>r else 'possible_rebased_escape']+=1
        records.append(entry)
    assert time.monotonic()-start<a.seconds
  out=dict(format=sh,mode=k,rank_source=len(T),complete=complete,stats=stats,cases=records,
       scope='Arbitrary block changes/flip chains in the omitted mode, then one interleaving flip, then arbitrary further flip chains in the omitted mode. Generic and all exceptional third-group contacts included.')
  with a.out.open('x') as q0:json.dump(out,q0,indent=2);q0.write('\n')
  print(stats,complete,flush=True)
if __name__=='__main__':main()

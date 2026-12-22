"""One plus can install a ray into a third packet while joining an outside operand.
Run a bounded rational beam, with F2 only a residue prefilter, and replay every saved formula.
"""
from pathlib import Path
import itertools as it,json,collections as co,gzip,time,random,math
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1371_realize_connected_contact_cascade import plus,flip,action
from fmm_a1373_bridge_local_flip_beam import factor_key
from fmm_a1410_targeted_two_step_contact_exposure import expose,contacts
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1245_portal_jet_rank_cleanup import shorten,tensor as expand

def materialize(H,S,P):
    I=set(H['packets']);J={i for j in I for i in P[j]['I']}
    G=[[{i:Q(v)for i,v in W}for W in U]for U in H['formula']]
    D=co.Counter(factor_key([S[i]for i in range(len(S))if i not in J]));U=[]
    for A in G:
        K=factor_key([A])[0]
        if D[K]>0:D[K]-=1
        else:U.append(A)
    assert not any(D.values()),D
    T={i:[S[k]for k in G0['I']]for i,G0 in enumerate(P)if i not in I}
    assert expand(U)==expand([S[i]for i in J])
    return U,T

def bit(W):
    a=math.lcm(*(Q(v).denominator for v in W.values()));G={i:int(v*a)for i,v in W.items()};b=math.gcd(*G.values())
    return sum(1<<i for i,v in G.items()if (v//b)&1)
def bres(v,P):
    for i,w in sorted(P.items(),reverse=True):
        if (v>>i)&1:v^=w
    return v
def bpiv(L):
    P={}
    for v in L:
        w=bres(v,P)
        if w:P[w.bit_length()-1]=w
    return P
def candidates(U,T):
    for h in range(3):
        data=[(j,k,Y,bit(Y[h]))for j,A in T.items()for k,Y in enumerate(A)]
        C=[bit(Y[h])for Y in U]
        for j,L in T.items():
            basis=pivots(V[h]for V in L)
            P=bpiv(bit(Y[h])for Y in L);left=[bres(z,P)for z in C]
            if len(P)!=len(basis):continue
            occupied={};allI=[]
            for j0,k,Y,w in data:
                if j0==j:continue
                q=bres(w,P)
                occupied.setdefault(q,[]).append((j0,k,Y));allI.append((j0,k,Y))
            for i,A in enumerate(U):
                u=residue(A[h],basis)
                if not u:continue
                pool=(occupied.get(left[i],[]) + occupied.get(0,[]))if left[i] else allI
                for j0,k,B in pool:
                    v=residue(B[h],basis)
                    if not v:continue
                    p=coordinate_target([u],v)
                    if not p or not p.get(0):continue
                    # A*p0 - B belongs to the target marginal space.
                    W={};m.add(W,A[h],p[0]);m.add(W,B[h],-1)
                    if W:yield h,i,j0,k,j,p[0],W

def main():
 P=json.load(gzip.open('FMM-A1315-integral-portal-global-flip-isolation-result.json.gz','rt'))['packet_basis']
 S=m.evaluation(m.A['base']);r=random.Random(1440);t0=time.monotonic();rec=[];beam=[]
 for n in (17,16):
    H=json.loads(Path(f'FMM-A1436-targeted-third-plus-coverage-{n}.json').read_text())
    I=set(H['packets']);U,T=materialize(H,S,P);beam.append((I,U,T,[]))
 hi=17;best=153;seen=set()
 for dep in range(4):
    pool=[];st=co.Counter()
    for I,U,T,trace in beam:
      if time.monotonic()-t0>125:break
      L=list(candidates(U,T));r.shuffle(L)
      L.sort(key=lambda t:(len(t[-1]),-len(T[t[2]])-len(T[t[4]])))
      st['ray_triples']+=len(L)
      for h,i,j0,k,j,p,W in L[:90]:
        if time.monotonic()-t0>125:break
        O=expose(T[j],h,W)
        if O is None:continue
        st['exact_exposures']+=1
        X,l,v=O;new=frozenset(I|{j,j0});A,B=U[i],T[j0][k];old=expand(U+T[j0]+T[j])
        for scale in [Q(1),Q(-1)]:
            try:V=plus(A,B,h,p,Q(1),scale,1)
            except AssertionError:continue
            if m.ray(V[0][h])!=m.ray(X[l][h]):continue
            A0,X0=flip(V[0],X[l],h,scale)
            Y=[*(Y for n,Y in enumerate(U)if n!=i),A0,*V[1:],*(Y for n,Y in enumerate(T[j0])if n!=k),*(X0 if n==l else Y for n,Y in enumerate(X))]
            if not all(all(z for z in G)for G in Y):continue
            assert expand(Y)==old
            other={a:b for a,b in T.items()if a not in (j,j0)};rest=[(a,b)for a,B0 in other.items()for b in B0]
            ls=[*([new]*len(Y)),*(frozenset([a])for a,b in rest)];sc=[*Y,*(b for a,b in rest)]
            ac=set(new);steps=[]
            for l0 in range(18):
                G=action(sc,ls,ac,r)
                if G is None:break
                sc,ls,ac,a=G;steps.append(a)
            if not all(all(z for z in G)for G in sc):continue
            H=[G for G,l2 in zip(sc,ls)if l2&ac];R={a:B0 for a,B0 in other.items()if a not in ac}
            key=factor_key(H)
            if key in seen:continue
            seen.add(key);st['physical_excess']+=1
            H0=shorten(H)
            baseline=sum(len(P[a]['I'])for a in ac)
            phase=trace+[dict(start=sorted(I),hit=[j0,j],mode=h,i=i,other_slot=k,coef=str(p),scale=str(scale),steps=steps,active=sorted(ac),local_size=[len(H),len(H0)],local_stock=baseline)]
            if len(ac)>hi or len(H0)<baseline:
                F=[*H0,*(G for B0 in R.values()for G in B0)] if len(H0)<baseline else sc
                assert m.brent(F)==36**3
                if len(ac)>hi:
                    hi=len(ac);print('new coverage',hi,'rank',len(F),'stock difference',len(H0)-baseline,flush=True)
                    m.dump_tape(f'FMM-A1440-external-operand-coverage-{hi}.json',F,dict(packets=sorted(ac),history=phase))
                if len(F)<best:
                    best=len(F);m.dump_tape(f'FMM-A1440-external-operand-rank-{best}.json',F,dict(packets=sorted(ac),history=phase))
                    print('new exact rank',best,flush=True)
                    if best<153:return
            pool.append((len(H0)-baseline,-len(ac),len(H),ac,H,R,phase))
    print('depth',dep,'tallies',dict(st),'retained pool',len(pool),'hi',hi,flush=True)
    rec.append(dict(depth=dep,tallies=st,hi=hi))
    pool.sort(key=lambda L:L[:3]);beam=[];sets=co.Counter()
    for _,_,_,I,U,T,trace in pool:
        K=frozenset(I)
        if sets[K]>=2:continue
        sets[K]+=1
        beam.append((I,U,T,trace))
        if len(beam)>=8:break
    if not beam or time.monotonic()-t0>125:break
 with Path('FMM-A1440-external-operand-targeted-multibridges-result.json').open('x')as file:json.dump(dict(depths=rec,best=best,coverage=hi),file,indent=2)
if __name__=='__main__':main()

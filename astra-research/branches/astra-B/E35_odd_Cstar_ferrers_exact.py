"""Odd E35 one-defect C-only Ferrers chart with independent native line flags."""
from pathlib import Path
from itertools import product,combinations
from collections import defaultdict,Counter
from fractions import Fraction as F
from math import comb
import sys,json,time
from sympy import Matrix
from E35_even_gauge_control_materialize import basis
from E35_three_defect_triple_star_masks import archival
from E35_logical_potential_exact import directions
from compile_E35_odd_steiner import build_map,rebase,explicit_completion,raw_module,trace,drops
from compile_E35_punctured_band_cost import substitute
from complete_fmm_crop import rows
from install_E51_column_aggregate import normalize
from E35_masked_pair_gram_probe import apply
from scout_projected_noncommon_pair_kernels import pair


def verify(S,T,stem,masks):
 import gzip,hashlib,subprocess
 from install_E51_column_aggregate import write
 r=len(T);name=stem+'.txt.gz';h=hashlib.sha256()
 with gzip.GzipFile(filename=name,mode='wb',mtime=0,compresslevel=3)as z:
    class Sink:
        def write(self,q):h.update(q);z.write(q)
    W=Sink();W.write((' '.join(map(str,('FMMQ1',*S,r)))+'\n').encode());
    for w,V in T:write(W,w,V)
 U=subprocess.check_output(['./verify_full_or_staircase_FMMQ.run',name,*[f'{k}:{i}'for k,M in enumerate(masks)for i in sorted(M)]],text=True);J=json.loads(U);assert J['rank']==r and not J['violations'];Path(stem+'.verify.log').write_text(U)
 return dict(archive=name,verification=J,sha256_uncompressed=h.hexdigest())

def run(d,s,cutset=None,anchors=None,zero_gamma=(), cube_pivot=False, scan_only=False, residual_gauge=False, analytic_pairs=False,c_only=False,cohort=False,cohort_width=0,b_band=0,return_tapes=False,one_defect=False,b_rows=0,all_gamma=False,gamma_override=None,stair=None,stair_limit=None,stair_paired_first=None,return_metadata=False,joint_A=False):
 t0=time.monotonic();n=2*d+1;S=(2*d,n if one_defect else 2*d,n);assert (not one_defect or c_only) and (not b_rows or (one_defect and b_band and b_rows<=d));P,Q=rebase(n);t=d-2;X=tuple(cutset if cutset is not None else range(1,s+1));a0=next(iter(X));assert 3<=s<=d and len(X)==len(set(X))==s and max(X)<d and min(X)>=0; anchors=anchors or ((2,3),)*3
 assert not joint_A or (stair and stair_paired_first in (s,None) and not b_band)
 assert not stair or (one_defect and c_only and cohort and not residual_gauge and not analytic_pairs and not all_gamma and len(stair)==s+1 and max(stair)<=2*d and min(stair)>=0)
 def full(W,k,x):return Matrix([[dict(W[x]).get(i,0)for i in range(S[k])]])
 def R(k):return Matrix.vstack(*[full(P,k,x)+full(P,k,d+1+x)for x in X])
 def thin(k):return Matrix.vstack(*[full(Q,k,x)-full(Q,k,a0)for x in X if x!=a0])
 def wide(k):return Matrix.vstack(thin(k),*[full(Q,k,x)-full(Q,k,d+1+x)for x in X])
 from sympy import eye
 assert (not cohort or (c_only and 0 not in X and d-1 not in X)) and (not b_band or c_only)
 width=max(stair) if stair else ((cohort_width or 2*s) if cohort else 2*s-1)
 assert (not cohort or stair or 2*s<=width<=2*d) and 0<=b_band<=(2*d+int(one_defect))
 rowslot=[set(range(s)) if not c_only else set(),(set(range(1+b_rows)) if b_band else set()) if one_defect else set(range(b_band)),set(range(s+int(cohort)))];columnslot=[(set(range(s-1))|set(range(s,2*s))) if not cohort else set(range(width)),set(range(s-1)) if not c_only else set(),set(range(b_band)) if one_defect else ({0} if b_band else set())]
 A0=R(0) if not c_only else Matrix.zeros(0,S[0]);A1=thin(1) if not c_only else Matrix.zeros(0,S[1]);CW=wide(0);RR=R(2)
 if cohort:
    CW=Matrix.vstack(CW,full(Q,0,a0));RR=Matrix.vstack(RR,eye(S[2])[-1,:])
    I=eye(S[0]);L=d-1;alpha=[I[j,:]+I[L,:] if j<L else I[L,:]for j in range(d)];beta=[alpha[j]-I[d+j,:]for j in range(1,L)]+[I[L,:]+sum((I[d+j,:]for j in range(L)),Matrix.zeros(1,2*d))-I[2*d-1,:],I[2*d-1,:]]
 if cohort and not stair:
    for W in (*alpha,*beta):
        if CW.rows==width:break
        V=Matrix.vstack(CW,W)
        if V.rank()>CW.rows:CW=V
    assert CW.rows==width
 if stair:
    # Each complete (alpha_j,beta_j) pair is assigned two literal
    # coordinates in the common prefix flag. Additional pure alpha
    # directions and then independent residual columns finish it.
    h0=s if stair_paired_first is None else stair_paired_first
    assert 0<=h0<=s
    order=[(j,c)for j in X[:h0] for c in (0,1)]
    order.extend((j,0)for j in (*X[h0:],0,*(j for j in range(1,d)if j not in X)))
    order.extend((j,1)for j in (*X[h0:],*(j for j in range(1,d)if j not in X),d))
    candidates=[(full(Q,0,(d+1)*c+j)if j!=d else beta[-1])for j,c in order]
    CW=Matrix.vstack(*candidates)
    assert CW.rows==S[0] and CW.det()!=0,(order,CW.shape)
    if joint_A:
        L0=R(0);C0=list(CW.T.columnspace());J0=Matrix.hstack(*C0[::2][:s])
        A0=L0*J0;assert A0.det()!=0 and not any(A0[i,j]for i in range(s)for j in range(s)if i!=j)
        for j in range(CW.rows):
            if j<2*s and j%2==0:continue
            u=CW[j,:].T
            v=J0*A0.inv()*L0*u
            if j<2*s:assert all(c==0 for h,c in enumerate(A0.inv()*L0*u)if h!=j//2)
            CW[j,:]=(u-v).T
        assert CW.det()!=0
        columnslot[1]=set(range(2*s));rowslot[0]=set(range(0,2*s,2))
        A1=Matrix.vstack(*[full(Q,1,(d+1)*c+j)for j in X for c in (0,1)])
        Y0=A1.T;G1=basis(Matrix.zeros(0,S[1]),A1,set(),columnslot[1]);assert G1.det()!=0
    assert RR.rows==s+1 and RR.rank()==s+1
    rorder=[RR[-1,:],*[RR[i,:]for i in range(s)]]
    for j in range(S[2]):
        V=Matrix.vstack(*rorder,eye(S[2])[j,:])
        if V.rank()>len(rorder):rorder.append(V[-1,:])
        if len(rorder)==S[2]:break
    fullR=Matrix.vstack(*rorder);assert fullR.det()!=0
    S1=stair_limit if stair_limit is not None else s
    cstair={h:stair[i+1]for i,h in enumerate(X)}
    P0={h:set(j for j,c in order[:cstair[h]] if c==0)for h in X[:S1]}
    Q0={h:set(j for j,c in order[:cstair[h]] if c==1 and j!=d)for h in X[:S1]}
    targets={i:sorted(V-{i}) for i,V in P0.items()if V-{i}}
    arcs={(i,j)for i,V in targets.items()for j in V if j in X[:S1]and j in Q0[i]}
    allowed_offdiagonal=arcs
 I=eye(S[2]);BC=I[0,:]+I[d-1,:]+I[-1,:] if b_band else Matrix.zeros(0,S[2]);BR=eye(S[1])[:b_band,:]
 Bmark=();Bleft=()
 if one_defect and b_band:
    BR=I[-1,:];B2=[full(Q,2,j)for j in range(d+1)];B2.extend(full(Q,2,d+1+j)for j in range(1,d))
    B2.append(sum((full(Q,2,j)for j in range(d+1)),Matrix.zeros(1,n))-sum((full(Q,2,d+1+j)for j in range(d)),Matrix.zeros(1,n)))
    assert len(B2)==n and Matrix.vstack(*B2).rank()==n
    w0=min(b_band,RR.rows);chosen=[];projs=[]
    ordB=tuple(dict.fromkeys([0,*[j for j in X if j!=3],*[j for j in X if j==3],*range(d),*range(len(B2))]))
    for a in ordB:
        v=B2[a];X0=RR*v.T
        if Matrix.hstack(*projs,X0).rank()>len(projs):
            chosen.append(a);projs.append(X0)
            if len(projs)==w0:break
    assert len(projs)==w0
    chosen+= [j for j in ordB if j not in chosen][:b_band-len(chosen)]
    if stair:
        R0=fullR[:s+1,:];v=min(b_band,s+1);Q0=R0[:v,:]
        allowed=[j for j in ordB if not any((R0[v:,:]*B2[j].T))]
        chosen=[];projs=[]
        for j in allowed:
            z=Q0*B2[j].T
            if Matrix.hstack(*projs,z).rank()>len(projs):
                chosen.append(j);projs.append(z)
                if len(chosen)==v:break
        assert len(chosen)==v,(stair,b_band,allowed,Q0.tolist())
        if b_band>v:chosen.extend(j for j in ordB if j not in chosen);chosen=chosen[:b_band]
    Bmark=tuple(j for j in chosen if j<d and j!=3)
    Bleft=tuple((list(Bmark)+[i for i in range(d)if i not in Bmark])[:b_rows])
    if Bleft:BR=Matrix.vstack(BR,*[full(P,1,h)+full(P,1,d+1+h)for h in Bleft])
    BC=Matrix.vstack(*(B2[j]for j in chosen))
 if stair and b_band:
    R0=fullR[:s+1,:];V=BC.T;D0=R0*V;v=min(b_band,s+1);Q0=fullR.inv();Z=[None]*n
    for j in range(v):
        u,z=D0.gauss_jordan_solve(eye(s+1)[:,j]);Z[j]=V*u.subs(dict.fromkeys(z,0))
    for j,u in enumerate(D0.nullspace(),s+1):Z[j]=V*u
    for j in range(v,s+1):Z[j]=Q0[:,j]
    H0=[u for u in Z if u is not None];free=[j for j,u in enumerate(Z)if u is None]
    for u in R0.nullspace():
        if not free:break
        if Matrix.hstack(*H0,u).rank()>len(H0):Z[free.pop(0)]=u;H0.append(u)
    T0=Matrix.hstack(*Z);assert R0*T0==eye(s+1).row_join(Matrix.zeros(s+1,n-s-1))
    C0=T0.inv()*BC.T;assert not any(C0[i,j]for i in range(n)if i not in (set(range(v))|set(range(s+1,s+1+b_band-v)))for j in range(b_band))
    columnslot[2]=set(range(v))|set(range(s+1,s+1+b_band-v))
    G=[CW.T,basis(BR,Matrix.zeros(0,n),rowslot[1],set()),T0]
 else:
    G=[CW.T,G1 if joint_A else eye(S[1]),fullR.inv()] if stair else [basis(A0,CW,rowslot[0],columnslot[0]),basis(BR,A1,rowslot[1],columnslot[1]),basis(RR,BC,rowslot[2],columnslot[2])]
 H=[T.inv().T for T in G];
 def sp(W):return [tuple((i,F(t))for i,t in enumerate(V)if t)for V in W.tolist()]
 G,H=[list(map(sp,W))for W in (G,H)];M=[{i*S[(k+1)%3]+j for i,j in product(rowslot[k],columnslot[(k+1)%3])}for k in range(3)]
 if stair:M=[M[0] if joint_A else set(),M[1],{i*S[0]+j for i,w in enumerate(stair) for j in range(w)}]
 Fill,Z=explicit_completion(n,(0,) if one_defect else (0,1));assert tuple(Z)==S
 K=raw_module(n,False);tags=tuple(t for _,A in trace(K,d)for t in A);index={g:i for i,g in enumerate(tags)};a0s={k:{}for k in (0,2)};D=[[],[]];FW=[];FW0=[];DS=[];gamma=[];Bghost=None;Hgamma={};Ggamma={};gamma_override=gamma_override or {};free={};deltas={};chosen={};meta_map=[];n0=[S[k]*S[(k+1)%3]for k in range(3)]
 for k in range(3):
    j=(k+1)%3;maps=[tuple((a*S[j]+b,x*y)for a,x in G[k][i]for b,y in H[j][r]if a*S[j]+b not in M[k])for i,r in product(range(S[k]),range(S[j]))];
    B,Y,*MT=build_map(n,k,S,Fill,P,Q,True,True,set(),tuned=True,fused=False,gamma_anchor=anchors[k],gamma_zero=k in zero_gamma,free_gamma=(analytic_pairs and k==1) or (all_gamma and k in (0,1)),metadata_K=X if return_metadata else None)
    if MT:
        Kmeta=tuple(MT[0]);y0=len(Y);Y=[*Y,*MT[0].values()]
    if '--diagnose-stock' in sys.argv:
        R=rows(B); Z=[tags[i] for i,u in enumerate(Y)if not R(u)]
        DS.append(set(Z))
    if (analytic_pairs and k==1) or (all_gamma and k in (0,1)):
        rGamma=rows(B); bGamma=[rGamma(u).get(n0[k],F(0)) for u in Y]
        Hgamma[k]=(B,Y,n0[k],maps);Ggamma[k]=bGamma
        if k==1:gamma=bGamma;Bghost=Hgamma[k]
        V,O=substitute(B,Y,n0[k],[*maps,gamma_override.get(k,())])
    else: V,O=substitute(B,Y,n0[k],maps)
    R0=rows(V)
    if MT:
        meta0={g:R0(O[y0+i])for i,g in enumerate(Kmeta)};O=O[:y0]
    raw=[R0(u)for u in O];D[0].append(raw);FW0.append((V,O))
    if k==1 or (k==0 and c_only):
        D[1].append(raw);FW.append((V,O))
        if return_metadata:meta_map.append(meta0)
        continue
    for h in X:
        if stair:
            V=[j for j in targets.get(h,()) if j!=h]
            if not V:continue
            r=V[0]
        else:r=a0 if h!=a0 else X[1]
        i=index['edge',(h,r),6+(-k)%3];a0s[k][h]=tuple(sorted(raw[i].items()));
    gs=[()for _ in range(d)]+[a0s[k].get(i,())for i in range(d)];assert len(gs)==2*d
    free[k]=tuple(h for h in range(d) if residual_gauge and h not in X)
    for i,h in enumerate(free[k]):gs[d+h]=((n0[k]+i,F(1)),)
    B,Y,*MT=build_map(n,k,S,Fill,P,Q,True,True,set(),tuned=True,fused=False,ghost=(2*d,directions(d),'coherent'),gamma_anchor=anchors[k],gamma_zero=k in zero_gamma,free_gamma=all_gamma,metadata_K=X if return_metadata else None);mp=[*maps,*gs]
    if MT:
        Kmeta=tuple(MT[0]);y0=len(Y);Y=[*Y,*MT[0].values()]
    if all_gamma:
        rGamma=rows(B); Ggamma[k]=[rGamma(u).get(B.n-1,F(0)) for u in Y];Hgamma[k]=(B,Y,n0[k]+len(free[k]),mp);mp=[*mp,gamma_override.get(k,())]
    V,O=substitute(B,Y,n0[k]+len(free[k]),mp);R0=rows(V)
    if MT:
        meta_map.append({g:R0(O[y0+i])for i,g in enumerate(Kmeta)});O=O[:y0]
    QQ=[R0(u)for u in O]
    Q0=[{i:v for i,v in W.items() if i<n0[k]}for W in QQ]
    D[1].append(Q0);FW.append((V,O))
    deltas[k]=[{j:W[n0[k]+i]for j,W in enumerate(QQ)if n0[k]+i in W}for i in range(len(free[k]))]
    for i,j in (sorted(arcs) if stair else product(X,repeat=2)):
        if i==j:continue
        assert not Q0[index['edge',(i,j),6+(-k)%3]],('P',k,i,j)
        if k==2:assert not Q0[index['edge',(i,j),(1-k)%3]],('Q',k,i,j)
 if residual_gauge:
    # Sequential exact best responses; the scalar equation for each affected
    # row uniquely fixes a sparse affine polynomial, not just its support.
    for sweep in range(4):
        total=0
        for k in ((2,) if c_only else (0,2)):
            A=D[1][k];B,C=(D[1][j] for j in range(3) if j!=k)
            for h,dv in zip(free[k],deltas[k],strict=True):
                counts=Counter()
                for j,v in dv.items():
                    if B[j] and C[j]:
                        U=tuple(sorted((i,-w/v)for i,w in A[j].items()));counts[U]+=1
                P0=max(counts,key=lambda U:(counts[U],not U,-len(U),tuple(U))) if counts else ()
                savings=counts[P0]-counts[()]
                if savings<=0:continue
                total+=savings
                old=defaultdict(F,chosen.get((k,h),()))
                for i,v in P0:old[i]+=v
                chosen[k,h]=tuple(sorted((i,v)for i,v in old.items()if v))
                for j,v in dv.items():
                    W=A[j].copy()
                    for i,w in P0:
                        t=W.get(i,F(0))+w*v
                        if t:W[i]=t
                        elif i in W:del W[i]
                    A[j]=W
        print('exact residual gauge sweep',sweep,total,list(chosen),flush=True)
        if not total:break
 def build(FF):
    T=[];I={}
    for i,W in enumerate(zip(*FF,strict=True)):
        if not all(W):continue
        A=[normalize(H)for H in W];w=A[0][0]*A[1][0]*A[2][0];assert w;I[tags[i]]=(len(T),A[0][0]*A[2][0]);T.append((w,tuple(tuple(B)for _,B in A)))
    return T,I
 T0,I0=build(D[0]);T,I=build(D[1]);print('chart compared',len(T0),len(T),'degrees used',[sum(bool(v)for v in a0s[k].values())for k in (0,2)],time.monotonic()-t0,flush=True)
 if DS:
    Z=set.union(*DS);expected=drops(d,(0,1),True)
    P0=set(tags)-set(I0)-Z
    print('stock rank',len(tags)-len(Z),'missed',expected-Z,'extra',Z-expected,'mask extra',len(P0),Counter((k,b)for k,_,b in P0),flush=True)
    data={h:[(p,a,b)for p,a,b in sorted(V)]for h,V in [('actual_raw_zero',Z),('expected_raw_zero',expected),('raw_mask_extra',P0)]}
    Path(f'B-E35-ODD-POTENTIAL-TRIANGLE-STAR-STOCK-d{d}-s{s}.json').write_text(json.dumps(data,indent=2)+'\n')
 removed=sorted(set(I0)-set(I));revived=sorted(set(I)-set(I0));print('zero delta',len(removed),len(revived),dict(Counter(k for k,_,_ in removed)),dict(Counter(k for k,_,_ in revived)),flush=True)
 rel=[];W={};check=0;absent=0;prepaid=0
 for X0 in combinations(X,3):
    for C0 in (X0,X0[::-1]):
        if stair and any((i,j) not in arcs for i,j in zip(C0,C0[1:]+C0[:1])):continue
        Q0=[]
        for i in range(3):
            c=C0[i:]+C0[:i];Q0.extend((('tri',c,b),1)for b in (0,1));
            if not i:Q0.extend((('cube',c,b),-1)for b in (0,1))
        if cube_pivot:
            z=next(i for i,(V,_) in enumerate(Q0) if V[0]=='cube')
            Q0.insert(0,Q0.pop(z))
        if stair and any(g not in I for g,_ in Q0):
            prepaid+=1;continue
        E=[];memo={}
        E0=[*Q0, *((('edge',(C0[i],C0[(i+1)%3]),j),1)for i in range(3) for j in ((1,6) if c_only else (1,)))]
        for g,q in E0:
            if g not in I:
                # A/C factors or free B factor may already have vanished.
                h=index[g];W0=D[1][0][h];W1=D[1][2][h];assert not W0 or not W1,(g,'only free factor zero');absent+=1;continue
            j,c=I[g];E.append((j,c*q));
            if j not in W:W[j]=pair(T[j][1],1)
        S0=defaultdict(F)
        for j,c in E:
            for i,v in W[j].items():S0[i]+=c*v
        assert not any(S0.values()),(C0,[(q,v)for q,v in S0.items()if v][:3]);assert E and E[0][0] in {I[g][0]for g,_ in Q0 if g in I};check+=len(S0);i,c=E[0];rel.append((i,tuple((j,-v/c)for j,v in E[1:])))
 ax=[];from math import lcm
 if analytic_pairs:
    from E35_masked_pair_dense_lift import verify_pair
    # Treat a separate gamma derivative as a formal rational vector of
    # fixed-leg relations, and row lattices as physical weighted sums.
    direct=[]
    G0={};M0={}
    for i,c in enumerate(gamma):
        if not c:continue
        g=tags[i];a,b=D[1][0][i],D[1][2][i]
        if a and b:
            if g in I:
                j,u=I[g];G0[j]=c*u
            else:M0[g]=str(c)
    if not M0: direct.append(('gamma',G0))
    else: print('gamma unavailable via inactive nonzero pair',M0,flush=True)
    for h in (() if c_only else X):
        Q={};ok=True
        for j in range(d+1):
            if j==h:continue
            g=('column',(h,j),4);i=index[g]
            if D[1][0][i] and D[1][2][i]:
                if g not in I:ok=False;break
                k,u=I[g];Q[k]=(2-d if j==d else 1)*u
        if ok and Q:direct.append((f'row-{h}',Q))
    for label,Q in direct:
        for i,E in rel:
            c=Q.pop(i,0)
            if c:
                for j,u in E:
                    v=Q.get(j,F(0))+c*u
                    if v:Q[j]=v
                    elif j in Q:del Q[j]
        if not Q:continue
        yes,a,b=verify_pair(T,1,Q);assert yes,(label,a,b)
        avail=list(Q)
        g_of={j:g for g,(j,_)in I.items()}
        pivot=min(avail,key=lambda j:(g_of[j][0]!='boundary' if label=='gamma' else g_of[j][1][-1]==d,j))
        c=Q[pivot];rr=tuple((j,-u/c)for j,u in Q.items()if j!=pivot);rel.append((pivot,rr));ax.append(dict(label=label,pivot=g_of[pivot],support=len(Q),checked_coefficient_pairs=a,summands=b))
    assert not {i for i,V in rel}&{j for i,V in rel for j,_ in V},'dependent pivots'
    print('analytic extra relations',ax,flush=True)
 W=apply(T,1,rel);rank=len(W);assert rank<=len(T)-(len(rel) if stair else 2*comb(s,3));piv={j for j,_ in rel};aux=sorted((j,g,str(c))for g,(j,c)in I.items()if j not in piv); assert len(aux)==rank or rank<len(T)-len(rel);print('exact pair installed',rank,'before',len(T),'prior',len(T0),'checks',check,'dead pair factors',absent,flush=True)
 if scan_only: return dict(rank=rank,prior=len(T0),before_pair=len(T),removed=len(removed),revived=len(revived),cutset=X,anchors=anchors,zero_gamma=zero_gamma,cube_pivot=cube_pivot,residual_gauge=residual_gauge,analytic_extra=ax,c_only=c_only,cohort=cohort,cohort_width=width,b_band=b_band,one_defect=one_defect,b_rows=b_rows,Bmark=Bmark,Bleft=Bleft,gamma_override=bool(gamma_override),stair=stair,stair_limit=stair_limit,stair_paired_first=stair_paired_first,joint_A=joint_A,arcs=sorted(arcs) if stair else None,face_pivots=len(rel))
 tail=('-cut'+'-'.join(map(str,X)) if cutset is not None else '')+('-anchors'+'-'.join(''.join(map(str,V)) for V in anchors) if anchors!=((2,3),)*3 else '')+('-zero'+''.join(map(str,zero_gamma)) if zero_gamma else '')+('-cube-pivot' if cube_pivot else '')+('-residual-gauge' if residual_gauge else '')+('-analytic-pairs' if analytic_pairs else '')+('-C-only' if c_only else '')+('-cohort' if cohort else '')+(f'-w{cohort_width}' if cohort_width else '')+(f'-Bband{b_band}' if b_band else '')+(f'-Brows{b_rows}' if b_rows else '')+( '-multi-gamma' if gamma_override else '')+('-one-defect' if one_defect else '')
 name=f'{S[0]}x{S[1]}x{S[2]}_m{rank}_Q_B-E35-ODD-CSTAR-FERRERS-s{s}'+tail+(('-profile'+'-'.join(map(str,stair)))if stair else '')+ (f'-lim{stair_limit}' if stair_limit is not None else '')+(f'-paired{stair_paired_first}'if stair_paired_first is not None else '')+('-jointA'if joint_A else '');R=verify(S,W,name,M);R0=verify(S,T0,name+'-same-masks-no-potential',M)
 J=dict(shape=S,rank=rank,before_potential_and_pair=len(T0),before_pair=len(T),after_pair=rank,prior=R0,physical=R,source='E35 raw pinned odd coefficient chart with two explicit defect fills, Gamma fixed',auxiliary_potentials={k:{i:[(j,str(w))for j,w in V]for i,V in A.items()}for k,A in a0s.items()},source_removed=removed,source_revived=revived,source_tags_and_A_C_scales=aux if len(aux)==rank else None,cutset=list(X),anchors=anchors,zero_gamma=zero_gamma,cube_pivot=cube_pivot,residual_choices={f'{k}:{h}':[(j,str(w))for j,w in V]for (k,h),V in chosen.items()},pair_coefficients_checked=check,relations=len(rel),analytic_extra=ax,c_only=c_only,cohort=cohort,cohort_width=width,b_band=b_band,one_defect=one_defect,b_rows=b_rows,Bmark=Bmark,Bleft=Bleft,gamma_override={k:[(i,str(v))for i,v in W]for k,W in gamma_override.items()},stair=stair,stair_limit=stair_limit,stair_paired_first=stair_paired_first,joint_A=joint_A,arcs=sorted(arcs) if stair else None,initially_absent_pair_terms=absent,A_holes=sorted(M[0]),B_holes=sorted(M[1]),C_holes=sorted(M[2]),seconds=time.monotonic()-t0);Path(name+'-certificate.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v for k,v in J.items()if k not in ('A_holes','B_holes','C_holes','auxiliary_potentials','source_removed','source_revived','source_tags_and_A_C_scales')},flush=True)
 if return_tapes:
    assert not residual_gauge
    return dict(shape=S,tapes=FW,archive=R['archive'],source=J,potential_maps=D[1],raw_terms=T,raw_index=index,raw_lineages=I,relations=rel,normalized_final=W,gamma_sys=Bghost,gamma_coefficients=gamma,physical_masks=M,before_tapes=FW0,before_lineages=I0,before_archive=R0,before_final=T0,all_gamma=Ggamma,all_gamma_systems=Hgamma,arc_metadata=meta_map)
if __name__=='__main__':
 import argparse
 q=argparse.ArgumentParser();q.add_argument('d',type=int);q.add_argument('profile');q.add_argument('--limit',type=int);q.add_argument('--paired-first',type=int);q.add_argument('--joint-A',action='store_true');q.add_argument('--gamma-swap',action='store_true');q.add_argument('--b-band',type=int,default=0);q.add_argument('--b-rows',type=int,default=0);q.add_argument('--scan-only',action='store_true');q=q.parse_args()
 W=tuple(map(int,q.profile.split(',')));assert len(W)>=4
 A=((2,3),(q.d-1,3),(2,3)) if q.gamma_swap else None
 print(run(q.d,len(W)-1,anchors=A,b_band=q.b_band,b_rows=q.b_rows,one_defect=True,c_only=True,cohort=True,stair=W,stair_limit=q.limit,stair_paired_first=q.paired_first,joint_A=q.joint_A,scan_only=q.scan_only),flush=True)

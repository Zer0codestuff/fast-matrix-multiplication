"""Remove one product for each exact E51 common-B selected column-row aggregate."""
from pathlib import Path
from fractions import Fraction as F
import sys,json,time,gzip,hashlib
from scout_E43_local_multicolor_pair import eliminate
HERE=Path(__file__).resolve().parent
E=HERE.parent/'astra-E';sys.path.insert(0,str(E))
from merge_weighted_pairs_exact import load,read,norm,normalize,write

def run(path,K):
    start=time.monotonic();with_tags=path.with_name(path.name.removesuffix('.txt.gz')+'-tags.json');tags=json.loads(with_tags.read_text())
    with gzip.open(path,'rt')as f:S,n=load(f);T=tuple(read(l)for l in f)
    d=(max(S)-1)//2;Q=list(T);keep=[True]*n;records=[]
    for h in K:
        I=[i for i,(k,V,z)in enumerate(tags) if k=='column' and z==5 and V[0]==h and V[1]not in K]
        assert len(I)==d-len(K)+1,(h,len(I),d,K)
        V={i:dict(T[i][1][2])for i in I};r,J=eliminate(V);assert r==len(I)-1 and len(J)==1
        i0,q=J[0];U=norm(T[i0][1][1])[0];W={i:T[i][0]*norm(T[i][1][1])[1]for i in I}
        assert all(norm(T[i][1][1])[0]==U for i in I)
        proof={}
        for i,v in q.items():
            for k,x in V[i].items():proof[k]=proof.get(k,F(0))+v*x
        assert not any(proof.values());keep[i0]=False
        for i in I:
            if i==i0:continue
            A={k:W[i]*v for k,v in T[i][1][0]};a=W[i0]*q.get(i,0)/q[i0]
            for k,v in T[i0][1][0]:A[k]=A.get(k,F(0))-a*v
            z,A0=normalize(A);assert z
            Q[i]=(z,(A0,U,T[i][1][2]))
        records.append(dict(h=h,pivot=i0,pivot_tag=tags[i0],support=[[i,tags[i],str(v)]for i,v in sorted(q.items())],C_exact_pair_coefficient_checks=len(proof),rank_before=len(I),rank_after=r))
    r=sum(keep);assert r==n-len(K);new='x'.join(map(str,S))+f'_m{r}_Q_B-E51-pi-Gamma-column-aggregate.txt.gz';h=hashlib.sha256()
    with gzip.GzipFile(filename=str(HERE/new),mode='wb',mtime=0,compresslevel=5)as s:
        class Sink:
            def write(self,v):h.update(v);s.write(v)
        W0=Sink();W0.write(f'FMMQ1 {" ".join(map(str,S))} {r}\n'.encode())
        for (w,F0),k in zip(Q,keep,strict=True):
            if k:write(W0,w,F0)
    (HERE/(new.removesuffix('.txt.gz')+'-tags.json')).write_text(json.dumps([t for t,k in zip(tags,keep,strict=True) if k])+'\n')
    report=dict(shape=S,original=path.name,new=new,source_rank=n,rank=r,sha256_uncompressed=h.hexdigest(),groups=records,elapsed=time.monotonic()-start)
    (HERE/(new.removesuffix('.txt.gz')+'-certificate.json')).write_text(json.dumps(report,indent=2)+'\n');print({k:v for k,v in report.items()if k!='groups'},flush=True)
if __name__=='__main__':run(Path(sys.argv[1]),tuple(map(int,sys.argv[2].split(','))))

def aggregate_tape(T,O,W,tags,K,d,PA=None,opt=False):
    """Install the uniform raw-weighted identity before any incidental pruning."""
    from complete_fmm_crop import rows
    from e12_circuit import N
    from E37_odd_deleted_row_fill import tkey
    from collections import defaultdict
    from evaluate_mod_fmm import live
    A,B,C=T;RA,RB,RC=map(rows,T);I={tkey(t):i for i,t in enumerate(tags)};drop=set();AA=list(O[0]);checks=0;compiled=[];t=d-2
    for h in K:
        group=[I['column',(h,j),5]for j in range(d+1) if j not in K];p=I['column',(h,d),5];drop.add(p)
        X=defaultdict(F);B0=RB(O[1][group[0]]);road={}
        for i in group:
            j=tags[i][1][1];v=-t if j==d else 1
            assert W[i]==1 and RB(O[1][i])=={u:v*w for u,w in B0.items()}
            for k,w in RC(O[2][i]).items():X[k]+=v*w
            if i==p:continue
            L=N(A,O[0][i])-N(A,O[0][p]);V=L if PA is None else PA[1,h,j]-PA[1,h,d]
            assert RA(L.x)==RA(V.x);checks+=1;AA[i]=L.x;road[i]=V.x
        assert not any(X.values()),('selected C weighted paired-row sum',h)
        checks+=len(X);compiled.append(road)
    price=lambda W:sum(live(A,tuple(w for i,w in enumerate(W)if i not in drop))[1].values())
    p0=price(AA);best=p0;raw_groups=0
    for G in compiled:
        Z=AA[:]
        for i,v in G.items():Z[i]=v
        q=price(Z)
        if q<best:AA=Z;best=q;raw_groups+=1
    anchors={h:d for h in K};ported=[]
    if opt:
        from optimize_E35_odd_adjoint import gauge
        from e20_lane_adjoint import synth
        def exact_primary(cand,omit):
            U=tuple(tuple(w for i,w in enumerate(V)if i not in omit)for V in (cand,*O[1:]))
            H,S=zip(*(gauge(T0,U0,on)for T0,U0,on in zip(T,U,(True,True,False),strict=True)))
            W0=[v for i,v in enumerate(W)if i not in omit];V=[u*v*y*z for u,v,y,z in zip(W0,*S,strict=True)]
            Y,L=synth(C,H[2],V,'target')
            return sum(sum(live(T0,U0)[1].values())for T0,U0 in ((A,H[0]),(B,H[1]),(Y,L)))
        cur=exact_primary(AA,drop)
        for h in K:
            group={I['column',(h,j),5]:j for j in range(d+1) if j not in K};before=I['column',(h,anchors[h]),5]
            Aroots=[w for i,w in enumerate(AA)if i not in group and i not in drop]
            Croots=[w for i,w in enumerate(O[2])if i not in group and i not in drop]
            Akeep,Ckeep=live(A,Aroots)[0],live(C,Croots)[0]
            options=[]
            for p,k in group.items():
                omit=(drop-{before})|{p}
                Ccnt=sum(q not in Ckeep and q>C.n for q in live(C,[O[2][j]for j in group if j!=p])[0])
                for pq in (False,True):
                    if pq and PA is None:continue
                    Z=list(AA);local=[]
                    for i,j in group.items():
                        if i==p:continue
                        L=N(A,O[0][i])-N(A,O[0][p]);V0=L if not pq else PA[1,h,j]-PA[1,h,k]
                        assert RA(L.x)==RA(V0.x);checks+=1;Z[i]=V0.x;local.append(V0.x)
                    Acnt=sum(q not in Akeep and q>A.n for q in live(A,local)[0])
                    options.append((Acnt+Ccnt,k,int(pq),Z,omit))
            best_=(cur,anchors[h],AA,drop)
            for ac,k,pq,Z,omit in sorted(options,key=lambda e:e[:3])[:4]:
                score=exact_primary(Z,omit)
                if score<best_[0]:best_=(score,k,Z,omit)
            oldcur=cur;cur,new,AA,drop=best_;anchors[h]=new;ported.append(dict(selected=h,old_primary=oldcur,new_primary=cur,pivot=new))
        best=price(AA)
    Q=tuple(tuple(w for i,w in enumerate(U)if i not in drop)for U in (AA,*O[1:]));V=[w for i,w in enumerate(W)if i not in drop];Z=tuple(t for i,t in enumerate(tags)if i not in drop)
    return Q,V,Z,dict(deleted=len(drop),exact_B_C_rows_and_A_factor_checks=checks,literal_input_gates=p0,chosen_input_gates=best,raw_palette_groups=raw_groups,pivot_labels=anchors,arithmetic_anchor_search=ported)

"""CEGIS for choosing a small dyad set that spans the prescribed target slices."""
from binary312_all_pair_segre_mixed_replay import *
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
from time import monotonic
from itertools import combinations

def cegis(C,R,B,rep,secs):
    n=len(C);d=len(Linear(C).p);Z=list(Linear(R).p.values())
    assert len(Linear(C).p)==d
    G=[sum(1<<j for j,c in enumerate(C)if c>>i&1)for i in range(d)]
    Y=[sum(1<<j for j,z in enumerate(Z)if z>>i&1)for i in range(d)]
    def linear(K,u):
        w=0
        for j in bits(u):w^=K[j]
        return w
    E=CardEnc.atmost(lits=list(range(1,n+1)),bound=B,top_id=n,encoding=EncType.seqcounter)
    u=E.nv;cut=set();detail={};rankcuts=[];counts=Counter()
    b0=time_limit=monotonic()+secs
    s=Solver(name='cadical195',bootstrap_with=E.clauses)
    s.set_phases([j+1 if j in rep else -j-1 for j in range(n)])
    def _emit(w,i):
        if not w or w in cut:return False
        cut.add(w);s.add_clause([j+1 for j in bits(w)]);detail[w]=i
        return True
    def add_rank(u0):
        nonlocal u
        R={};v=0;selected=[]
        for i in u0:
            z=linear(Y,i)
            while z:
                m=z.bit_length()-1
                if m not in R:
                    R[m]=z;v|=linear(G,i);selected.append(i);break
                z^=R[m]
        r=len(R)
        if r<=1 or not v:return
        lits=[j+1 for j in bits(v)]
        F=CardEnc.atleast(lits=lits,bound=r,top_id=u,encoding=EncType.seqcounter)
        u=F.nv
        for row in F.clauses:s.add_clause(row)
        rankcuts.append((selected,v,r))
    W={}
    for m in (1,2,3):
        for I in combinations(range(d),m):
            u0=sum(1<<i for i in I);yy=linear(Y,u0)
            if not yy:continue
            w=linear(G,u0);q=w.bit_count()
            if q<=17:W[w]=u0
    M=[]
    for w in sorted(W,key=int.bit_count):
        if any((w&v)==v for v in M):continue
        M.append(w);_emit(w,W[w])
    for j in range(0,d,3):add_rank([1<<i for i in range(j,min(j+3,d))])
    print('start',n,d,len(Z),'initial clauses',len(cut),'plus rank cuts',len(rankcuts),flush=True)
    found=None;S=None
    for iteration in range(1,1_000_000):
        if monotonic()>time_limit:break
        s.conf_budget(3000 if iteration<1000 else 7000)
        q=s.solve_limited(expect_interrupt=True)
        if q is False:found=False;break
        if q is None:
            counts['budget_hit']+=1
            if counts['budget_hit']%20==0:print('interim',iteration,len(cut),len(rankcuts),counts,flush=True)
            continue
        O=[j-1 for j in s.get_model()if 0<j<=n]
        assert len(O)<=B
        K=Linear(C[j]for j in O);S=list(K.null(d))
        X=[(linear(Y,w),linear(G,w),w) for w in S]
        X=[(y,g,w)for y,g,w in X if y]
        if not X:
            assert span_has(K.p,R);found=True;S=O;break
        prev=len(cut)
        A=[(q.bit_count(),p,q,w)for p,q,w in X]
        for (f1,p1,q1,w1),(f2,p2,q2,w2)in combinations(A[:],2):
            if p1^p2 and (q1^q2).bit_count()<=max(f1,f2)-1:
                A.append(((q1^q2).bit_count(),p1^p2,q1^q2,w1^w2))
        A.sort()
        for k,(_,y,q,w)in enumerate(A[:15]):_emit(q,w)
        if iteration%6==0:
            for j in range(0,min(len(A),21),7):add_rank([t[3]for t in A[j:j+7]])
        assert len(cut)>prev
        counts['candidates_cut']+=1
        if iteration%100==0:print('interim',iteration,len(cut),len(rankcuts),counts,flush=True)
    return found,(S if found else None),detail,rankcuts,dict(counts),iteration

if __name__=='__main__':
    P=argparse.ArgumentParser()
    P.add_argument('output',type=Path);P.add_argument('--mode',default='seven')
    P.add_argument('--axis',type=int,required=True);P.add_argument('--limit',type=int,default=80);P.add_argument('--dim',type=int,default=0);opt=P.parse_args()
    A=load_all()[0];h=opt.axis
    Q=[tuple(map(int,l.split()))for l in Path(f'binary312_all_pair_segre_{opt.mode}_{h}.in').read_text().splitlines()[1:]]
    assert Q[:313]==A
    more={}
    for l in Path(f'binary312_all_pair_segre_{opt.mode}_{h}.txt').read_text().splitlines():
        p,q,*L=map(int,l.split());z=sum(c<<(64*j)for j,c in enumerate(L));more[z]=p,q
    J=sorted(comp_of(more,len(Q)),key=len,reverse=True)
    records=[]
    for I in J:
        if len(I)<15 or(opt.dim and len(I)!=opt.dim):continue
        L={i:j for j,i in enumerate(I)}
        def tr(c):return sum(1<<L[j]for j in bits(c))
        C=[c for c in more if c.bit_length()-1 in L];V=[tr(c)for c in C]
        T=[A[i][h]if i<313 else 0 for i in I];R=[sum((v>>j&1)<<i for i,v in enumerate(T))for j in range(D[h])]
        k=sum(j<313 for j in I);target_rank=len(Linear(R).p)
        if k<=target_rank:continue
        args=dict(axis=h,dim=len(I),dyads=len(C),target_rank=target_rank,baseline=k)
        print('before',args,flush=True)
        s,sel,cut,rc,counts,iterations=cegis(V,R,k-1,[i for i,c in enumerate(C)if c.bit_count()==1 and c.bit_length()<=313],opt.limit)
        args.update(status=s,necessary_clause_cuts=[[hex(v),hex(w)]for v,w in cut.items()],necessary_rank_cuts=[[[hex(v)for v in X],hex(y),r]for X,y,r in rc],counts=counts,iterations=iterations)
        print('after',{k:v for k,v in args.items()if k not in ('necessary_clause_cuts','necessary_rank_cuts')},flush=True)
        if s:
            E=Linear();W=[]
            for j in sel:
                if E.push(V[j]):W.append(C[j])
            B=build(W,list(range(D[h])),h,T,L)
            insert=[]
            for z,c in zip(B,W):
                if not z:continue
                q=[0,0,0];q[h]=z;q[(h+1)%3],q[(h+2)%3]=more[c];insert.append(tuple(q))
            F=reduce([A[i]for i in range(313)if i not in L]+insert)
            assert len(F)<313 and exact(F)==target
            args.update(new_rank=len(F),witness=sorted(F),modified=[i for i in I if i<313],replacement=insert)
            print('FOUND',len(F),flush=True)
        records.append(args)
        opt.output.write_text(json.dumps(records,indent=2)+'\n')
        if s:break

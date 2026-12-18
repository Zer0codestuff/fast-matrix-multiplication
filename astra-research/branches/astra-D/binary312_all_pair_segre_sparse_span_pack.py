"""Rigorous fractional packing lower bounds on constrained support."""
from binary312_all_pair_segre_mixed_replay import *
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from fractions import Fraction
def pack(C,R,weight=4):
    n=len(C);d=len(Linear(C).p);Z=list(Linear(R).p.values())
    A=[sum(1<<j for j,c in enumerate(C)if c>>i&1)for i in range(d)]
    B=[sum(1<<j for j,c in enumerate(Z)if c>>i&1)for i in range(d)]
    def linear(K,u):
        w=0
        for j in bits(u):w^=K[j]
        return w
    W={}
    for m in range(1,weight+1):
        for I in combinations(range(d),m):
            u=sum(1<<i for i in I);image=linear(B,u)
            if not image:continue
            w=linear(A,u)
            if m<=2 or w.bit_count()<=24:
                if w not in W:W[w]=((u,),1,image)
    S=[]
    for w in sorted(W,key=int.bit_count):
        if any((w&v)==v for v in S):continue
        S.append(w)
    Q={w:W[w][:2]for w in S}
    stub=S[:min(2500,len(S))]
    for k,u in enumerate(stub):
        U,_,b0=W[u]
        for v in stub[:k]:
            b1=W[v][2]
            if b0==b1:continue
            w=u|v
            if (u&v).bit_count()<3 or w.bit_count()>22:continue
            if w not in Q or Q[w][1]<2:Q[w]=(U+W[v][0],2)
    F=sorted(Q.items(),key=lambda z:z[0].bit_count()/z[1][1])[:65000]
    print('pack constraints',len(S),len(F),flush=True)
    M=lil_matrix((n,len(F)),dtype=float)
    for i,(w,(a,q))in enumerate(F):
        for j in bits(w):M[j,i]=1.
    res=linprog([-q for _,(a,q) in F],A_ub=M.tocsr(),b_ub=[1.]*n,bounds=(0,None),method='highs')
    assert res.success
    qden=10000
    raw=[(max(0,int(x*qden)),i)for i,x in enumerate(res.x) if x>0]
    score=sum(w*F[i][1][1] for w,i in raw)
    mx=max(sum(w for w,i in raw if F[i][0]>>j&1)for j in range(n))
    k=Fraction(score,max(qden,mx))
    print('score',float(k),k,'supports',len(raw),flush=True)
    return dict(bound=str(k),objective_float=-res.fun,exact_weights_den=max(qden,mx),exact_terms=[dict(weight_numerator=x,dyad_mask=hex(F[i][0]),functionals=[hex(w)for w in F[i][1][0]],target_rank=F[i][1][1])for x,i in raw])

if __name__=='__main__':
    P=argparse.ArgumentParser()
    P.add_argument('output',type=Path);P.add_argument('--mode',default='seven')
    P.add_argument('--axis',type=int,required=True);P.add_argument('--weight',type=int,default=3);P.add_argument('--dim',type=int,default=0);opt=P.parse_args()
    A=load_all()[0];h=opt.axis
    Q=[tuple(map(int,l.split()))for l in Path(f'binary312_all_pair_segre_{opt.mode}_{h}.in').read_text().splitlines()[1:]]
    assert Q[:313]==A
    more={}
    for l in Path(f'binary312_all_pair_segre_{opt.mode}_{h}.txt').read_text().splitlines():
        p,q,*L=map(int,l.split());z=sum(c<<(64*j)for j,c in enumerate(L));more[z]=p,q
    J=sorted(comp_of(more,len(Q)),key=len,reverse=True)
    out=[]
    for I in J:
        if len(I)<15 or(opt.dim and len(I)!=opt.dim):continue
        L={i:j for j,i in enumerate(I)}
        def tr(c):return sum(1<<L[j]for j in bits(c))
        C=[c for c in more if c.bit_length()-1 in L];V=[tr(c)for c in C]
        T=[A[i][h]if i<313 else 0 for i in I];R=[sum((v>>j&1)<<i for i,v in enumerate(T))for j in range(D[h])]
        k=sum(j<313 for j in I);target_rank=len(Linear(R).p)
        if k<=target_rank:continue
        print('before',len(I),len(V),k,target_rank,flush=True)
        s=pack(V,R,opt.weight)
        s.update(k=k,target_rank=target_rank,dim=len(I),dyads=len(V),axis=h)
        out.append(s)
        opt.output.write_text(json.dumps(out,indent=2)+'\n')

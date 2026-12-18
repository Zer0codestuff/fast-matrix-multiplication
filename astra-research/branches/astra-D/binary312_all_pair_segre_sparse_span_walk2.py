from binary312_all_pair_segre_sparse_span_walk import *
import subprocess
def walk2(V,R,N,w,maxw,root):
    N=list(N)
    base=Dep.Quotient([V[j]for j in N]);Z=[base.reduce(r)[1]for r in R]
    T=[sum((v>>j&1)<<i for i,v in enumerate(Z))for j in range(len(N))]
    F=sorted(laws(T,w))
    par=' '.join(map(str,[len(Linear(V).p),len(V),len(N),len(R),len(F),maxw]))+'\n'
    for k in (V,R,N,F):par+=' '.join(map(str,k))+'\n'
    root.with_suffix('.in').write_text(par)
    with root.with_suffix('.out').open('w') as f,root.with_suffix('.log').open('w') as g:
        q=subprocess.run(['./binary312_all_pair_segre_sparse_span_walk2.run','250'],input=par,text=True,stdout=f,stderr=g,check=True)
    reached=[];win=[]
    for r in root.with_suffix('.out').read_text().splitlines():
        p,i,a,b,z,w,k,*slots=r.split();assert p=='res';S=list(map(int,slots))
        assert len(S)==int(k) and len(Linear(V[j]for j in S).p)==len(S) and span_has(Linear(V[j]for j in S).p,R)
        if int(i):win.append(S)
        else:reached.append(S)
    print(root.name,len(F),'moves',len(reached),'wins',len(win),flush=True)
    return reached,win
if __name__=='__main__':
    P=argparse.ArgumentParser()
    P.add_argument('output',type=Path);P.add_argument('--mode',default='seven')
    P.add_argument('--axis',type=int,required=True);P.add_argument('--dim',type=int,required=True)
    P.add_argument('--weight',type=int,default=5);P.add_argument('--maxw',type=int,default=8);opt=P.parse_args()
    A=load_all()[0];h=opt.axis
    Q=[tuple(map(int,l.split()))for l in Path(f'binary312_all_pair_segre_{opt.mode}_{h}.in').read_text().splitlines()[1:]]
    more={}
    for l in Path(f'binary312_all_pair_segre_{opt.mode}_{h}.txt').read_text().splitlines():
        p,q,*L=map(int,l.split());z=sum(c<<(64*j)for j,c in enumerate(L));more[z]=p,q
    J=sorted(comp_of(more,len(Q)),key=len,reverse=True)
    out=[]
    for I in J:
        if len(I)!=opt.dim:continue
        L={i:j for j,i in enumerate(I)}
        def tr(c):return sum(1<<L[j]for j in bits(c))
        C=[c for c in more if c.bit_length()-1 in L];V=[tr(c)for c in C]
        T=[A[i][h]if i<313 else 0 for i in I];R=[sum((v>>j&1)<<i for i,v in enumerate(T))for j in range(D[h])]
        K=[j for j,c in enumerate(C)if c.bit_count()==1 and c.bit_length()<=313]
        q,win=walk2(V,R,K,opt.weight,opt.maxw,opt.output.with_name(opt.output.stem+'-run'))
        rec=dict(h=h,dim=len(I),dyads=len(C),target_rank=len(Linear(R).p),baseline=len(K),moves=q,candidates=[])
        for S in win:
            W=[C[j]for j in S];B=build(W,list(range(D[h])),h,T,L)
            insert=[]
            for z,c in zip(B,W):
                if not z:continue
                q=[0,0,0];q[h]=z;q[(h+1)%3],q[(h+2)%3]=more[c];insert.append(tuple(q))
            F=reduce([A[i]for i in range(313)if i not in L]+insert)
            assert len(F)<313 and exact(F)==target
            rec['candidates'].append(dict(new_rank=len(F),witness=sorted(F),replacement=insert))
        out.append(rec)
        opt.output.write_text(json.dumps(out,indent=2)+'\n')

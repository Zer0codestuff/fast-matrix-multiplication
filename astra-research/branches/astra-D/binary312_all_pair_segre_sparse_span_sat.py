"""Simultaneous linear representation (known dyad dictionary) with one shared support budget."""
from binary312_all_pair_segre_mixed_replay import *
from pysat.card import CardEnc,EncType
import subprocess

def solve(C,R,budget,stem,timeout):
    n=len(C);d=len(Linear(C).p);I=list(Linear(R).p.values())
    inv=[[]for _ in range(d)]
    for j,c in enumerate(C):
        for h in bits(c):inv[h].append(j)
    m=len(I)
    base=n+m*n
    def ix(r,j):return n+1+r*n+j
    F0=CardEnc.atmost(lits=list(range(1,n+1)),bound=budget,top_id=base,encoding=EncType.seqcounter).clauses
    with open(stem+'.xcnf','w') as f:
        print('p cnf',max(base,max((abs(i)for row in F0 for i in row),default=0)),len(F0)+m*(n+d),file=f)
        for row in F0:print(*row,0,file=f)
        for k,r in enumerate(I):
            for j in range(n):print(-ix(k,j),j+1,0,file=f)
            for h,Q in enumerate(inv):
                if not Q:raise ValueError(('empty coordinate',h))
                z=[ix(k,j) for j in Q];z[0]*=1 if r>>h&1 else -1
                print('x'+str(z[0]),*z[1:],0,file=f)
    cms='../astra-F/sat-local/cms/build/cryptominisat5'
    with open(stem+'.log','w') as f:
        try:
            q=subprocess.run([cms,'--maxtime',str(timeout),'--verb','0',stem+'.xcnf'],text=True,stdout=f,stderr=f,timeout=timeout+8)
        except subprocess.TimeoutExpired:return None,None
    if q.returncode==20:return False,None
    if q.returncode!=10:return None,None
    V={int(j) for row in Path(stem+'.log').read_text().splitlines() if row.startswith('v ') for j in row.split()[1:] if int(j)>0}
    S=[j for j in range(n)if j+1 in V]
    assert len(S)<=budget and span_has(Linear(C[j]for j in S).p,R)
    return True,S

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
        s,sel=solve(V,R,k-1,opt.output.stem+f'_{len(I)}_{len(C)}',opt.limit)
        args.update(status=s)
        print('after',args,flush=True)
        if s:
            # Convert to an independent subset then extract the actual tensor decomposition.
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

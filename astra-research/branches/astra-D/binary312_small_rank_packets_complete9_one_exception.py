from binary312_small_rank_packets_complete6_replay import *
def local(T,h):
    C=set(circuits(T,h,True));D=[z for z in C if z.bit_count()==2];E=[z for z in C if z.bit_count()==3]
    for x,y in combinations(D,2):
        if not x&y:C.add(x|y)
    for x,y in product(D,E):
        if not x&y:C.add(x|y)
    K=set()
    for x,y in combinations(C,2):
        if x.bit_count()+y.bit_count()<4:continue
        z=x|y;t=z.bit_count()
        if 4<=t<=5:K.add(z)
    return sorted(K)
def run(T):
    A=[local(T,h)for h in range(3)]
    O=set(); W=Counter()
    for h in range(3):
        a,b=(h+1)%3,(h+2)%3
        print('scan',h,len(A[a]),len(A[b]),flush=True)
        duplicates=defaultdict(list)
        for i,j in combinations(range(len(T)),2):
            if T[i][h]==T[j][h]:duplicates[T[i][h]].append((1<<i)|(1<<j))
        for x,y in product(A[a],A[b]):
            z=x|y
            if z.bit_count()!=9 or z in O:continue
            v=0
            for j in bits(z):v^=T[j][h]
            if not any((g&z)==g for g in duplicates.get(v,())):continue
            R=[T[j]for j in bits(z)]
            W['union9-exception-compatible']+=1
            q,d,D=peel(R)
            if d or max(D)>7:continue
            O.add(z)
    print('survived',len(O),W,flush=True)
    for z in sorted(O):print(*bits(z),file=f)
if __name__=='__main__':
    with open('binary312_small_rank_packets_complete9_one_exception.out','w') as f:run(load_all()[0])

"""Inject real product faults against the adaptive three-fault reference."""
import itertools,random,subprocess,tempfile,json
from pathlib import Path
from verify import D, U, V, W,states,sign_normal
P=(1<<61)-1
prefix=json.loads((D/'triple_budget_probe.json').read_text())['checks']
alpha=json.loads((D/'triple_budget_probe.json').read_text())['hash_weights']
n=len(states);by={w:[] for w in states}
for j,w in enumerate(W):by[sign_normal(w)].append(j)
group=[by[w] for w in states]
CE=[tuple(sum(a[z%7]*b[z//7]*w for z,w in enumerate(v))%P for a,b in prefix) for v in states]+[tuple(int(i==j) for j in range(3)) for i in range(3)]
def dt(a,b,c):
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))%P
def solve(i,j,k,s):
    a,b,c=CE[i],CE[j],CE[k];u=pow(dt(a,b,c),-1,P)
    return [dt(s,b,c)*u%P,dt(a,s,c)*u%P,dt(a,b,s)*u%P]
def raw(indices,values):
    return [sum(states[j][k]*w for j,w in zip(indices,values) if j<n)%P for k in range(63)]
def aterm(i,e,k=0):
    idx=group[i][k];return idx,(e*next(x for x in W[idx] if x))%P
def build_input(path):
    with open(path,'w') as f:
        print(n+3,file=f)
        for w,g in zip(states,group):
            c=[sum(a[z%7]*b[z//7]*v for z,v in enumerate(w)) for a,b in prefix]
            print(*c,sum(x*y for x,y in zip(w,alpha))%P,len(g),*w,0,0,0,file=f)
        for i in range(3):
            e=[int(i==j) for j in range(3)]
            print(*e,0,0,*([0]*63),*e,file=f)
def exercise(exe,fixture):
    rng=random.Random(606231);A=[rng.randrange(23) for _ in range(49)];B=[rng.randrange(23) for _ in range(63)]
    truth=[sum(A[7*i+j]*B[9*j+k] for j in range(7))%P for i in range(7) for k in range(9)]
    def lin(cs,vs):return sum(c*v for c,v in zip(cs,vs))%P
    def run(fault,spoof=None):
        count=0
        def mul(x,y):
            nonlocal count
            loc=count;count+=1
            return (x*y+fault.get(loc,0))%P
        def orig(i):return mul(lin(U[i],A),lin(V[i],B))
        main=[orig(i) for i in range(313)]
        C=[lin([w[k] for w in W],main) for k in range(63)]
        def probe(h):
            a,b=h
            p=sum(mul(lin(a,A[j::7]),lin(b,B[9*j:9*j+9])) for j in range(7))
            return (lin([x*y for y in b for x in a],C)-p)%P
        syn=tuple(probe(h) for h in prefix);fix=[0]*63;budget=0;actual=0;ambiguity=0;unique_pool=0
        if any(syn):
            child=subprocess.Popen([str(exe),str(fixture)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
            print(*syn,file=child.stdin,flush=True)
            lam,unique_pool,_=map(int,child.stdout.readline().split())
            m=[pow(lam,i,P) for i in range(63)]
            h=(m[:7],m[::7])
            if spoof is not None:
                rows,indices=spoof
                target=lin(m,rows)
                current=lin(m,[(C[z]-truth[(z%7)*9+z//7])%P for z in range(63)])
                for pos in indices:fault[pos]=(current-target)%P
                assert all(fault[pos] for pos in indices)
            obs=[probe(h),probe(h)]
            print(*obs,file=child.stdin,flush=True);child.stdin.close()
            ambiguity,budget,k=map(int,child.stdout.readline().split())
            fs=[list(map(int,child.stdout.readline().split())) for _ in range(ambiguity)]
            if ambiguity==2:
                rerun=list(map(int,child.stdout.readline().split()));before=count
                matched=any(orig(j)!=main[j] for i in rerun for j in group[i]);actual=count-before
                assert actual<=budget<=4
                fix=fs[k if matched else 1-k]
            else:fix=fs[0]
            assert child.wait()==0
        got=[(C[k*7+i]-fix[k*7+i])%P for i in range(7) for k in range(9)]
        assert got==truth and count<=352
        return dict(product_count=count,adaptive_candidates_scanned=unique_pool,final_corrections=ambiguity,recheck_budget=budget,physical_rechecks=actual)
    # A true pair and a different two-direction correction with the same prefix.
    for q in itertools.combinations(range(12),4):
        ds=[dt(*(CE[q[j]] for j in range(4) if j!=i))*(-1 if i%2 else 1)%P for i in range(4)]
        if all(ds):break
    else:raise AssertionError
    f2=dict(aterm(i,c) for i,c in zip(q[:2],ds[:2]));f2sp=raw(q[2:],[-d%P for d in ds[2:]])
    q3=(15,70,71);d3=solve(*q3,(1,0,0)); f3sp=raw(q3,d3)
    plan=[({},None),({0:7,9:3,36:11},None),({313:P-1,320:43,327:12},None),(f2,(f2sp,[334])),({313:P-1},(f3sp,[334,341]))]
    out=[run(f,g) for f,g in plan]
    assert out[0]['product_count']==334 and out[-1]['product_count']==352 and out[-1]['recheck_budget']==4
    return out
if __name__=='__main__':
    with tempfile.TemporaryDirectory() as td:
        tmp=Path(td);fixture=tmp/'in.txt';exe=tmp/'adaptive3'
        build_input(fixture)
        subprocess.run(['c++','-O3','-std=c++17',str(D/'adaptive_three_cli.cpp'),'-o',str(exe)],check=True)
        print(json.dumps(dict(noncommuting_claim_not_simulated=True,field=P,tests=exercise(exe,fixture)),indent=2))

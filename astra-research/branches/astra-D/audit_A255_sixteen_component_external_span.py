"""Cross-component tests with full marginal spans for the large orbit chart."""
from binary312_A255_exact_flip_component_orbits import *
from binary312_all_pair_segre import Linear
from binary312_pair_dep import pair
def contain(R,x):
    while x:
        k=x.bit_length()-1;q=R.get(k)
        if q is None:return False
        x^=q
    return True
def lift(b,x):
    r=0
    for j in bits(x):r^=b[j]
    return r
def work():
    Z=json.loads(Path('binary312_A255_exact_flip_factorized_orbit_result_all_states.json').read_bytes())
    L=json.loads(Path('binary312_A255_sixteen_component_orbit_coordinates.json').read_bytes());K=L['basis'];I=L['slots']
    D0=[Linear(v).p for v in K];E=[x for x in Z if x['part']!=I]
    M=defaultdict(set);N=[set()for _ in range(3)]
    for l in Path('binary312_A255_sixteen_component_orbit_menu.txt').read_text().splitlines():
        p,i,x=l.split();h,z=int(i),int(x)
        if p=='pair':
            q=(h+1)%3;r=(h+2)%3;d=len(K[r])
            a,b=lift(K[q],z>>d),lift(K[r],z&((1<<d)-1));T=[0]*3
            T[q],T[r]=a,b;N[h].add(pair(T,h))
        else:
            M[p,h].add(lift(K[h],z))
    print('actual menu',[(k,len(v))for k,v in sorted(M.items())],flush=True)
    contacts=[];upper=[];F=[set()for _ in range(3)]
    for q in E:
        a=q['part'];s=set()
        for X in q['states']:
            for (p,h,v),j in fields(X):
                if contain(D0[h],v):s.add((p,h,v))
            for h in range(3):F[h].update(pair(t,h)for t in X)
        for p,h,v in sorted(s):
            upper.append([a,p,h,v])
            if (p=='closed' and (v in M['closed',h]or v in M['open2',h]))or (p=='open' and v in M['closed',h]):
                contacts.append([a,p,h,v])
    J=[]
    for h in range(3):
        q=(h+1)%3;r=(h+2)%3
        W=[]
        for a,b in product(K[q],K[r]):
            t=[0]*3;t[q],t[r]=a,b
            W.append(pair(t,h))
        G=Linear(F[h]);a=len(G.p);b=len(Linear(N[h]).p)
        c=len(Linear(N[h],n=G).p);d=len(Linear(W,n=G).p)
        J.append(dict(axis=h,other_spaces_rank=a,reachable_large_space_rank=b,reachable_joint_rank=c,full_large_envelope_rank=len(W),full_joint_rank=d))
    print('upper_contacts',len(upper),'reachable_contacts700k',len(contacts),'paired',J,flush=True)
    Path('audit_A255_sixteen_component_external_span_result.json').write_text(json.dumps(dict(ambient_factors=I,upper_contacts=upper,reachable_contacts=contacts,pair_spaces=J),indent=2))
if __name__=='__main__':work()

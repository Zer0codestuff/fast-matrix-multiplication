"""Cross-check the arithmetic obstruction on actual finite integer transfer matrices.
The quotient by simultaneous cyclic translation turns a 3,969-state second moment
into a 63-state exact integer matrix. Direct enumeration checks two word lengths.
"""
from envelope import *
def calc(f):
    z=json.loads(f.read_text());T=loadcert(P/z['base']);E,L=data(T,T);hs=z['shifts'];G=[[0]*63 for _ in range(63)]
    for s in range(63):
        for r,v in enumerate(L):G[s][plus[s][hs[r]]]+=v[s]
    reachable={0}
    while True:
        more=reachable|{plus[s][h] for s in reachable for h in hs}
        if more==reachable:break
        reachable=more
    assert len(reachable)==63
    # r0[t] and r1[u] are the two synchronized rows of M_d. Output difference u-t.
    B=[[0]*63 for _ in range(63)]
    rows=[[(t,x) for t,x in enumerate(v) if x] for v in G]
    for k in range(63):
        for d in range(63):
            for t,x in rows[d]:
                for u,y in rows[plus[k][d]]:B[k][minus[u][t]]+=x*y
    def times(v):return [sum(a*b for a,b in zip(row,v)) for row in B]
    hp=times([1]*63);hp2=times(hp)
    assert hp[0]==sum(e*e for e in E)
    brute=sum(sum(v[s]*E[plus[y][minus[s][x]]] for s in range(63))**2 for x,v in enumerate(G) for y in range(63))
    assert hp2[0]==brute # never uses pair quotient
    mu=Fraction(sum(E),63);bar=63*mu**2;assert bar.denominator>1 and mu>max(max(row) for row in L)
    v=hp2
    for _ in range(12):v=times(v)
    u=times(v);lower=min(Fraction(a,b) for a,b in zip(u,v));upper=max(Fraction(a,b) for a,b in zip(u,v))
    assert lower>bar
    return {'base':f.name,'reachable_states':len(reachable),'q':63,'unrestricted_base':[mu.numerator,mu.denominator],
            'forbidden_rational_eigenvalue':[bar.numerator,bar.denominator],'sum_word_moments_at_depth_1_and_2':[hp[0],brute],
            'second_moment_perron_bounds':[[x.numerator,x.denominator] for x in (lower,upper)],
            'second_moment_transfer_digest':sha256(json.dumps(B,separators=(',',':')).encode()).hexdigest()}
from hashlib import sha256
if __name__=='__main__':
    if len(sys.argv)==3 and sys.argv[1]=='--verify':
        f=Path(sys.argv[2]);d=json.loads(f.read_text());assert calc(P/d['base'])==d;print('verified pair moments',f.name)
    else:
        o=calc(Path(sys.argv[1]));Path(sys.argv[2]).write_text(json.dumps(o,indent=2)+'\n');print((float(Fraction(*o['second_moment_perron_bounds'][0]))/63)**0.5)

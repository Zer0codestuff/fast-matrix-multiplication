"""Certified all-length upper via componentwise suffix domination. Pure integer arithmetic."""
from fractions import Fraction
from phase import loadcert,data,P,json,Path,sys
def add(x,y,z=1):return ((x//7+z*(y//7))%9)*7+(x%7+z*(y%7))%7
plus=[[add(x,s) for s in range(63)] for x in range(63)]
minus=[[add(x,s,-1) for s in range(63)] for x in range(63)]
def solve(f):
    z=json.loads(f.read_text());T=loadcert(P/z['base']);E,L=data(T,T);h=z['shifts'];G=[[0]*63 for _ in range(63)]
    for s in range(63):
        for r,v in enumerate(L):G[s][plus[s][h[r]]]+=v[s]
    # M_d[s,t] = G[s+d,t+d]. Sparse columns allow exact application without matrix libraries.
    cs=[[(s,v) for s,v in enumerate(c) if v] for c in zip(*G)]
    def step(v,d):
        # ((v M_d)[t])_t. Change predecessor s to k=s+d.
        a=[v[minus[k][d]] for k in range(63)]
        b=[sum(a[k]*c for k,c in l) for l in cs]
        return [b[k] for k in plus[d]]
    one=[1]*63;e0=step(one,0); assert e0==z['metrics']['column_sums']
    e1=[step(e0,d) for d in range(63)]
    out={}
    def calc(save,n,keys):
        best=(0,1);arg=()
        for w,v,b in keys:
            for j,(x,y) in enumerate(zip(v,b)):
                if x*best[1]>y*best[0]:best=(x,y);arg=(w,j)
        q=Fraction(*best);save[str(n)]={'ratio':[q.numerator,q.denominator],'word_and_terminal_state':arg}
    calc(out,1,[((0,),e0,one)])
    calc(out,2,[((0,d),e1[d],[e0[k] for k in plus[d]]) for d in range(63)])
    calc(out,3,(((0,d,e),step(e1[d],e),[e1[minus[e][d]][k] for k in plus[d]]) for d in range(63) for e in range(63)))
    # Any word gives a lower bound via its cyclic repetition. Min column ratio of M0 on a strictly positive covector suffices.
    lo={}
    words=[(0,)]+[(0,d) for d in range(63)]
    for w in words:
        v=one
        for _ in range(14):
            for d in w:v=step(v,d)
        v2=v
        for d in w:v2=step(v2,d)
        q=min(Fraction(a,b) for a,b in zip(v2,v));t=len(w)
        if str(t) not in lo or Fraction(*lo[str(t)]['power_ratio'])<q:lo[str(t)]={'word':w,'power_ratio':[q.numerator,q.denominator]}
    return {'base':f.name,'upper_suffix_certificates':out,'lower_periodic_certificates':lo}
if __name__=='__main__':
    if len(sys.argv)==3 and sys.argv[1]=='--verify':
        f=Path(sys.argv[2]);d=json.loads(f.read_text());assert json.loads(json.dumps(solve(P/d['base'])))==d;print('verified all suffix bounds',f.name)
    else:
        f=Path(sys.argv[1]);out=solve(f);Path(sys.argv[2]).write_text(json.dumps(out,indent=2)+'\n')
        print([float(Fraction(*x['ratio'])) for x in out['upper_suffix_certificates'].values()])
        print([float(Fraction(*x['power_ratio']))**(1/int(t)) for t,x in out['lower_periodic_certificates'].items()])

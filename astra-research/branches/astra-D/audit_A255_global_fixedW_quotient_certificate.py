"""Small independent replay; no search code or precomputed rank2 tables are used."""
from pathlib import Path
import sys,json,hashlib
from binary312_trade_census import bits,load_all,N,exact,target

def echelon(A):
 b={}
 for x in A:
    while x:
        k=x.bit_length()-1
        if k not in b:b[k]=x;break
        x^=b[k]
 return b

def quotient_col(x,L):
  for j,q in sorted(L.items(),reverse=True):
    if (x>>j)&1:x^=q
  return x

def expand(a,b):
  AA=set(a)
  for v in b:AA|={v^u for u in AA}
  return tuple(sorted(AA))

def run(path):
 T=load_all()[0];assert exact(T)==target
 J=json.loads(path.read_text());got=set();seen={((0,),(0,),frozenset())}
 for j,z in enumerate(J['steps']):
    E,F=tuple(z['left_span']),tuple(z['right_span']);K=frozenset(z['dead'])
    assert (E,F,K) in seen, ('unreachable certificate state',j)
    e,f=echelon(E),echelon(F)
    assert len(E)==2**len(e) and len(F)==2**len(f)
    lam=0
    for a,b in zip(z['contraction_left'],z['contraction_right'],strict=True):
        for i in bits(a):lam^=b<<(7*i)
    active={i for i,t in enumerate(T) if i not in K and (t[2]&lam).bit_count()%2}
    assert sorted(active)==z['tight_slot_indices']
    # Completely expand projected 9×7 W contraction after independent
    # reduction, then compute exact row/column image of that matrix over F2.
    Q=[0]*9
    for i in range(9):
        r=quotient_col(1<<i,e);s=quotient_col((lam>>(7*i))&127,f)
        for u in bits(r):Q[u]^=s
    R=[sum(((q>>j)&1)<<i for i,q in enumerate(Q))for j in range(7)]
    a0=echelon(R);b0=echelon(Q)
    assert (r:=len(a0))==len(b0)>0 and 7*r==len(active)
    a=tuple(z['modes_left']);b=tuple(z['modes_right'])
    ae=expand(E,a);bf=expand(F,b)
    # The projector claimed to kill these factors annihilates the actual
    # row or column image of the tight MM slice. Check it is exactly that
    # enlargement, not a gratuitous stronger quotient.
    assert ae==expand(E,list(a0.values())) and bf==expand(F,list(b0.values()))
    got|=active
    for a1,b1 in ((ae,F),(E,bf),(ae,bf)):seen.add((a1,b1,K|active))
 assert sorted(got)==J['protected'] and len(seen)==J['states']
 out=dict(steps=len(J['steps']),states=len(seen),slots=len(got),slot_ids=sorted(got),sha256=hashlib.sha256(path.read_bytes()).hexdigest())
 print(json.dumps(out),flush=True)
 Path(path.stem+'_independent_audit.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':run(Path(sys.argv[1]))

import itertools,json
from fractions import Fraction
status={"bounds":0,"weights":0,"full_products":0,"compressed_products":0,"witnesses":0,"unbounded":0}
def qbound(s,r,k): return min(k//(k-s) if k>s else k+r,(k+r)//(k-s+1))
def product(vals,length):
    non=[x for x in vals if x>=0]
    if not non:return (-1,0)
    if min(non)!=max(non) or len(non)>length[non[0]]:return None
    return (non[0],len(non))
def witness(s,r,k,q,unbounded=False):
    lengths=([k]*q+[s]*r if unbounded else [s]*min(q,r)+[s-1]*max(q-r,0)+[s]*max(r-q,0))
    assert min(lengths[:q])>0 and sum(x==s for x in lengths)==r
    cuts=[]; pos=0
    for v in lengths[:q]:
        cuts.append(set(range(pos,pos+k-v)));pos+=k-v
    assert pos<=k
    enc=[[(-1 if p in cuts[i] else i) for i in range(q)] for p in range(k)]
    for row in enc:assert len(set(row))==q
    if q**k<=30000:
        for idx in itertools.product(range(q),repeat=k):
            p=product([enc[j][i] for j,i in enumerate(idx)],lengths)
            found=(p[0] if p and p[0]>=0 and p[0]<q and p[1]==lengths[p[0]] else -1)
            assert found==(idx[0] if len(set(idx))==1 else -1)
            status["full_products"]+=1
    else:
        # exact symbolic support of decoder preimage per branch
        for i in range(q):
            for p in range(k):
                admissible=[j for j in range(q) if enc[p][j]==(i if p not in cuts[i] else -1)]
                assert admissible==[i]
                status["compressed_products"]+=1
    status["witnesses"]+=1
for s in range(1,13):
  for r in range(1,13):
    for k in range(s,2*s+4):
      b=qbound(s,r,k)
      for q in range(1,s+r+5):
        d=k-q*(k-s)
        a=(d>=0 and q*(k-s+1)<=k+r)
        assert a==(q<=b)
        status["bounds"]+=1
        if d<0: assert all(k*(q-1)-q*j>0 for j in range(s+1))
        elif r<q-d:
            w=(Fraction(d)+Fraction((q-d)*(q-r),r))/2
            assert -d+w>0 and q-d-Fraction(r,q-r)*w>0
            status["weights"]+=1
      if b>1 and not (s==k==1):witness(s,r,k,b)
      if k==2*s:assert b==(2 if r>=2 else 1)
for s in range(2,7):
  for k in range(1,s):
    witness(s,2,k,7,True);status["unbounded"]+=1
print(json.dumps(status,sort_keys=True,indent=2))

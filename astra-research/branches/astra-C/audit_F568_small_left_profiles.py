"""Exact raw Cartan/Yang profile enumeration; nothing assumed about geometric eliminations."""
def compositions(total,cap,count):
    if total==0:
        yield (0,)*count
        return
    if count==0:return
    for a in range(min(total,cap),0,-1):
        for p in compositions(total-a,a,count-1): yield (a,)+p
def ledger(d,r,l):
    res=[]
    for inc in compositions(l-r,r,d-1):
        es=(r,)+inc
        res.append((sum((d-i)*e for i,e in enumerate(es,1)), es[1]))
    return min(res) if res else (1<<20,0)
for d in (6,7,8):
    n=d+1
    print("n",n)
    phys=[]
    for r in range(d,d+3):
      for l in range(max(d+1,r),2*d+1):
        C,e2=ledger(d,r,l)
        if d*r+(d-4)*l<=2*d*(d-1) and C<=l+d*(d-1):
          phys.append((r,l,C,e2))
    print("physical r,l,Cartan minimum,e2 for that minimum",phys)
    for r0 in (d,d+1):
      for q in range(1,d+2):
        ps=[]
        for r in range(max(0,r0-q),d+2):
          for l in range(max(r,d+1-q),3*d+1):
            C,e2=ledger(d,r,l)
            if d*r+(d-4)*l<=2*(d-1)*(d-q) and C<=l+d*(d-1)-(d-1)*q:
              ps.append((r,l,C,e2))
        if ps:print("crossed",r0,q,ps)
for n in range(7,80):
  for m in (n,n+1,n+10):
    R=(n+2)*m+n-2
    assert (n+3)*m>R
    assert 3*n*m>2*R
    assert 2*(n-1)*m-6>R
    assert (n-2)*m-4*n+3>m+2
    assert (n-3)*(m-2)>m+n-5
    assert (n-4)*(m-2)>m+1
    assert (m+2)*(n-3)>3*(2*n-5)
    assert (n-1)*(m-2)>m+n-4
print("Boundary arithmetic passed n7..79 for m=n,n+1,n+10.")

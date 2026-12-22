from zero_packet_cp7_full_bank import bits,xor,span,ip
def legal(V):
 S=[span(x) for x in V];r=8
 K=[{t for t in range(1<<r) if all(not ip(t,u) for u in W)} for W in V]
 d,e,f=map(len,V)
 def coeff(M):
  P=[0];H=[0]
  for x in M:H+=[h^(p&x) for h,p in zip(H,P)];P+=[p^x for p in P]
  return H
 HA,HB,HC=map(coeff,V)
 for j,y in enumerate(S[1]):
  if not j:continue
  for k,z in enumerate(S[2]):
   if not k or y&z not in K[0]:continue
   v=sum(k<<(f*t) for t in bits(j))
   bc=(HB[j]&z)^(HC[k]&y)
   for i,x in enumerate(S[0]):
    if not i or x&z not in K[1] or x&y not in K[2]:continue
    ev=(x&y&z).bit_count();assert ev%2==0
    yield sum(v<<(e*f*t) for t in bits(i)),(ev//2+ip(x,bc)+ip(HA[i],y&z))%2,(i,j,k)

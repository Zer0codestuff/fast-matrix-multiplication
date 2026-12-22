import gzip,sys
with gzip.open(sys.argv[1],'rt')as f:
 m,n,k,j,R=f.readline().split();n=int(n); assert k==j==str(n)
 print(n,R)
 for q in f:
  s,den,*z=map(int,q.split());assert den==1 and abs(s)==1
  t=0;out=[]
  for a in range(3):
   nx=z[t];assert nx>=1;t+=1;b=[]
   for _ in range(nx):
    i,v=z[t:t+2];t+=2;assert abs(v)==1
    if a==2:i=i%n*n+i//n;v*=s
    b.append((i,v))
   out.extend([nx,*[l for p in sorted(b)for l in p]])
  assert t==len(z)
  print(*out)

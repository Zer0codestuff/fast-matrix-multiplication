"""Finite dimension audit: crossing subtotal <= 7 has a flattening gap <= 2."""
import itertools as it,json
def bound(d):
 a,b,c=sorted(d)
 r=a*b
 if a==1:return b
 if a==2 and b==2 and c<=3:return min(r,3)
 if a==2 and b<=3 and c<=3:return min(r,4)
 if a==2 and b<=4 and c<=4:return min(r,6)
 if c<=3:return min(r,5)
 return r
def partitions(k,j=1):
 if k==0:yield ()
 for a in range(j,k+1):
  for b in partitions(k-a,a):yield (a,*b)
def main():
 P={j:[d for d in it.product(range(1,j+1),repeat=3)if bound(d)>=j]for j in range(1,7)}
 R=[]
 for k in range(2,8):
  for p in partitions(k):
   if len(p)<2:continue
   n=0;worst=0;ex=None
   for D in it.product(*(P[j]for j in p)):
    gap=k-max(map(sum,zip(*D)));n+=1
    if gap>worst:worst=gap;ex=D
    assert gap<=2,(p,D,gap)
   R.append(dict(k=k,parts=p,profiles=n,max_gap=worst,example=ex))
   print(k,p,n,worst,flush=True)
 with open('FMM-A1874-crossing-profile-gap-two-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()

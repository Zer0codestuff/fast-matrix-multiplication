def bits(x):
 while x:
  q=x&-x;x^=q
  yield q.bit_length()-1
def xor(L):
 x=0
 for a in L:x^=a
 return x
def rank(L):
 B={}
 for a in L:
  while a:
   j=a.bit_length()-1
   if j not in B:B[j]=a;break
   a^=B[j]
 return len(B)

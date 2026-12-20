"""Verify symbolic rational branch found in C738 (does not prove uniqueness)."""
from sympy import *
p,q=symbols('p q');F=Matrix([[1,1,1],[1,p,p/q],[1,q,p]]);G=Matrix([[1,1,p/q],[1,p,p],[1,q,1]]);s=Matrix([1,(q+2*p)/(p*(2*q+1)),(q+2*p)/(q*(p+2))]);T=(-(G.T).inv(method='DM')*F.T*s).applyfunc(factor);print('T',T)
he=lambda v,u,i,j:factor(sum(u[r]*u[(r+(1 if v==F else -1))%3]*v[r,i]*v[(r+(1 if v==F else -1))%3,j] for r in range(3)))
l=factor(-he(F,s,1,1)/he(G,T,1,1));print('lambda=',l)
h=lambda i,j:factor(he(F,s,i,j)+l*he(G,T,i,j));v,w=h(0,1),h(1,0);d=factor(v-w);K=factor(prod(s)*(p-1)*(p-q)*(q-1)/q);tau=factor(prod(s)*F.det()-l*prod(T)*G.det())
print('remaining moments',h(1,2),h(2,1),factor(h(0,2)-h(2,0)),factor(prod(s)+l**2*prod(T)))
print('d,K,tau,HZZ',d,K,tau,h(2,2))
print('radical condition',factor(d*tau-K*(v+w)))
print('Gram condition',factor((1+l)*K**2-l*d*d*h(2,2)/3))

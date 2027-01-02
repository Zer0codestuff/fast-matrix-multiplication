# Sampled checks of one-scale.md: slope in Lemma 1, bound in Proposition 2. Not a proof.
import random, math
random.seed(3); worst=9; worstd=-9
for _ in range(4000):
    n=random.choice([2,3,4]); P=[[random.gauss(0,1)*random.choice([1,1,10]) for _ in range(n)] for _ in range(random.choice([n,n+1,12]))]
    N=lambda x:max(abs(sum(a*b for a,b in zip(p,x))) for p in P)+random_eps*math.sqrt(sum(a*a for a in x))
    random_eps=random.choice([1e-6,.1,1])
    w=[random.gauss(0,1) for _ in range(n)]; s=random.uniform(.5,2)/N(w); w=[a*s for a in w]
    u=[random.gauss(0,1) for _ in range(n)]; s=random.uniform(0,1/16)/N(u); u=[a*s for a in u]
    q=N([a-b for a,b in zip(w,u)]); t=random.uniform(1e-4,.06); v=[b+t*(a-b)/q for a,b in zip(w,u)]
    worst=min(worst,(N([a+b for a,b in zip(v,w)])-N([a+b for a,b in zip(u,w)]))/t)
for _ in range(20000):     # product bound with X=R^2 in a max-type norm (R=-1)
    d1=lambda a,b:max(abs(a[0]-b[0]),abs(a[1]-b[1])); j=3; r=1; e=.05
    z1=[random.gauss(0,1) for _ in range(2)]; T=[random.gauss(0,1) for _ in range(j)]; s=r/math.hypot(d1(z1,[0,0]),math.sqrt(sum(a*a for a in T))); z1=[a*s for a in z1];T=[a*s for a in T]
    x=[random.uniform(-e,e)/2 for _ in range(2)]; tau=[random.uniform(-e,e)/2 for _ in range(j)]
    f=lambda sg:math.sqrt(d1(z1,[sg*a for a in x])**2+sum((a-sg*b)**2 for a,b in zip(T,tau)))
    worstd=max(worstd,abs(f(1)+f(-1)-2*r)-2*d1(x,[0,0])-e*e/r)
print('min slope in (U):',worst,' (claimed >= .5);  max of |Delta|-2|x|-e^2/r:',worstd,'(claimed <= 0)')

# Euclidean check of section 3 of odd-spheres.md (k=2 picture in R^3, not a proof).
# Equatorial wall: v=(cos t cos f, cos t sin f, sin t), q(v)=e/2+(e/2)S(t/width), S odd, C^2, =+-1 for |t|>width.
# Counts components of {Phi(w,.)=0}-complement on the sphere for w just either side of the predicted bad radius.
import math
def comps(w,e,width,n=241):
    S=lambda x: max(-1,min(1,1.875*x-1.25*x**3+.375*x**5)) if abs(x)<1 else math.copysign(1,x)
    M=2*n; g=[[0]*M for _ in range(n)]
    for i in range(n):
        # refine latitude near the wall: t = (pi/2) * odd power map
        x=2*(i+.5)/n-1; t=math.pi/2*(0.1*x+0.9*x**3) if width<.5 else math.pi/2*x
        q=e/2*(1+S(t/width))
        for j in range(M):
            f=2*math.pi*j/M; v=(math.cos(t)*math.cos(f),math.cos(t)*math.sin(f),math.sin(t))
            d=lambda s: math.dist(w,[s*c for c in v])
            g[i][j]= 1 if d(q)-d(q-e)<0 else 0
    seen=[[0]*M for _ in range(n)]; out=[]
    for i in range(n):
        for j in range(M):
            if seen[i][j]: continue
            c=g[i][j]; st=[(i,j)]; seen[i][j]=1; size=0
            while st:
                a,b=st.pop(); size+=1
                for A,B in ((a+1,b),(a-1,b),(a,(b+1)%M),(a,(b-1)%M)):
                    if 0<=A<n and not seen[A][B] and g[A][B]==c: seen[A][B]=1; st.append((A,B))
            # poles: join handled by size threshold only
            out.append((c,size))
    return sorted(out,key=lambda z:-z[1])[:6]
e=1.
for width in (.05,1.2):
    gmax=(e/2)*1.875/width
    print('width',width,'max|grad q| =',round(gmax,2))
    for r in (1.5,3.5):
        for ang in (90,80): # w near the axis, where grad q points
            a=math.radians(ang); w=(r*math.cos(a)+1e-3,2e-3,r*math.sin(a))
            print('  |w|',r,'latitude',ang,'components (sign,cells):',comps(w,e,width))

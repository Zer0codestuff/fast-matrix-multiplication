"""Small exact signed/dyadic linear circuit utilities, no third-party deps."""
from fractions import Fraction as F
import ast,re,itertools
from pathlib import Path
from collections import Counter,defaultdict

UNIT=lambda n,i:tuple(F(int(i==j)) for j in range(n))
ADD=lambda x,y:tuple(a+b for a,b in zip(x,y))
SUB=lambda x,y:tuple(a-b for a,b in zip(x,y))
SCALE=lambda x,p:tuple(a*p for a in x)
NEG=lambda x:tuple(-a for a in x)
CANO=lambda x:NEG(x) if next((a for a in x if a),0)<0 else x

def parse(path,nin,nout):
    env={f'i{j}':(j,F(1)) for j in range(nin)}
    nodes=[('in',i,0) for i in range(nin)]
    def emit(a,b=None,minus=False):
        if b is None:
            i,c=a
            if abs(c)==1:return a
            j=len(nodes);nodes.append(('sca',a[0],abs(c)));return (j,F(-1 if c<0 else 1))
        a,b=emit(a),emit(b)
        if minus:b=(b[0],-b[1])
        j=len(nodes);nodes.append(('add',a,b));return (j,F(1))
    def walk(v):
        if isinstance(v,ast.Name):return env[v.id]
        if isinstance(v,ast.Constant) and isinstance(v.value,int):return (None,F(v.value))
        if isinstance(v,ast.UnaryOp):
            x,p=walk(v.operand)
            return (x,-p if isinstance(v.op,ast.USub) else p)
        assert isinstance(v,ast.BinOp)
        u,p=walk(v.left);x,q=walk(v.right)
        if isinstance(v.op,(ast.Add,ast.Sub)):
            assert u is not None and x is not None
            return emit((u,p),(x,q),isinstance(v.op,ast.Sub))
        if isinstance(v.op,ast.Mult):
            assert (u is None)!=(x is None)
            return (u if u is not None else x,p*q)
        assert isinstance(v.op,ast.Div) and x is None
        return (u,p/q)
    for line in Path(path).read_text().splitlines():
        line=line.split('#')[0].strip()
        if not line:continue
        for expr in line.split(';'):
            if not expr.strip():continue
            k,vs=expr.split(':=')
            env[k.strip()]=emit(walk(ast.parse(vs.strip(),mode='eval').body))
    outputs=[env[f'o{i}'] for i in range(nout)]
    return dict(nin=nin,nodes=nodes,outputs=outputs)

def info(s):
    D=Counter(i[0] for i in s['nodes'])
    return {k:D[k] for k in ('add','sca')}

def calc(s):
    v=[UNIT(s['nin'],i) for i in range(s['nin'])]
    for op,a,b in s['nodes'][s['nin']:]:
        if op=='sca':w=SCALE(v[a],b)
        else:
            assert op=='add';w=ADD(SCALE(v[a[0]],a[1]),SCALE(v[b[0]],b[1]))
        v.append(w)
    return v,[SCALE(v[i],c) for i,c in s['outputs']]

def prune(s):
    seen=set(range(s['nin']));live=[i for i,c in s['outputs']]
    while live:
        i=live.pop()
        if i in seen:continue
        seen.add(i);op,a,b=s['nodes'][i];live.extend([a] if op=='sca' else [a[0],b[0]])
    ren={a:i for i,a in enumerate(sorted(seen))}
    arr=[]
    for i in sorted(seen):
        op,a,b=s['nodes'][i]
        if op=='add':a,b=(ren[a[0]],a[1]),(ren[b[0]],b[1])
        elif op=='sca':a=ren[a]
        arr.append((op,a,b))
    return dict(nin=s['nin'],nodes=arr,outputs=[(ren[i],c) for i,c in s['outputs']])

def transpose(s):
    s=prune(s)
    M=len(s['outputs']);V=[('in',i,0) for i in range(M)];d={}
    def receive(target,u,sgn):
        if target in d:
            j=len(V);V.append(('add',d[target],(u,sgn)));d[target]=(j,F(1))
        else:d[target]=(u,sgn)
    for i,(u,c) in enumerate(s['outputs']):receive(u,i,c)
    for i in range(len(s['nodes'])-1,s['nin']-1,-1):
        if i not in d:continue
        op,a,b=s['nodes'][i];u,c=d[i]
        if op=='sca':
            j=len(V);V.append(('sca',u,b));receive(a,j,c)
        else:
            receive(a[0],u,a[1]*c);receive(b[0],u,b[1]*c)
    assert all(i in d for i in range(s['nin']))
    return dict(nin=M,nodes=V,outputs=[d[i] for i in range(s['nin'])])

def fmt(s):
    n=s['nin'];names=[f'i{i}' if i<n else f't{i}' for i in range(len(s['nodes']))]
    def ss(z):
        i,c=z
        assert abs(c)==1
        return ('-' if c<0 else '')+names[i]
    out=[]
    for i,(op,a,b) in enumerate(s['nodes'][n:],n):
        if op=='sca':
            expr=f'({names[a]})*({b})'
        else:
            u,z=ss(a),ss(b);expr=u+('' if z.startswith('-') else '+')+z
        out.append(names[i]+':='+expr+';')
    out.extend(f'o{i}:={ss(z)};' for i,z in enumerate(s['outputs']))
    return '\n'.join(out)+'\n'

def tensor_ok(U,V,W,n=4):
    T={}
    for l,r,s in zip(U,V,zip(*W)):
        for i,u in enumerate(l):
            if not u:continue
            for j,v in enumerate(r):
                if not v:continue
                for c,z in enumerate(s):
                    if z:T[i,j,c]=T.get((i,j,c),F(0))+u*v*z
    flat={x:v for x,v in T.items() if v}
    for ta,tb,tc in itertools.product((0,1),repeat=3):
        ii=lambda i,j,t:i*n+j if not t else j*n+i
        exp={(ii(i,m,ta),ii(m,j,tb),ii(i,j,tc)):F(1) for i,m,j in itertools.product(range(n),repeat=3)}
        if flat==exp:return [ta,tb,tc]
    raise AssertionError('tensor identities do not match')

if __name__=='__main__':
    A=parse('sources/201_L.slp',16,48);B=parse('sources/201_R.slp',16,48);C=parse('sources/201_P.slp',48,16)
    Ct=transpose(C)
    a,b,c=map(lambda z:calc(z)[1],[A,B,C])
    assert calc(Ct)[1]==list(zip(*c))
    print(tensor_ok(a,b,c),*[info(x) for x in (A,B,C,Ct)])
    Path('201-Pt.slp').write_text(fmt(Ct))

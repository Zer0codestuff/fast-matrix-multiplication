"""Repeated shears on the shared contraction dimension (standard-basis cost)."""
from public_axis_shear import *

def run(depth,beam):
 A=[(1,i,j,s) for i in range(4) for j in range(4) if i!=j for s in (-1,1)]
 front=[(201,(),(57,55,89))];seen=set();records=[]
 for m in range(1,depth+1):
    nexts=[]
    for cost,u,H in front:
        for k in A:
            if u and k[:3]==u[-1][:3] and k[3]==-u[-1][3]:continue
            v=u+(k,);c,P,_=evaluate(v);nexts.append((c,v,tuple(P)))
    nexts=sorted(set(nexts));front=[]
    for q in nexts:
        c,v,P=q
        z=tuple(tuple(y) for t in range(3) for y in [tuple(x for w in v for x in shifts(*w)[t])]);
        if z in seen:continue
        seen.add(z);front.append(q)
        if len(front)>=beam:break
    print('depth',m,'checked',len(nexts),'best',front[:6],flush=True);records.extend(front[:20])
 out=[];done=set()
 for n,(x,u,P) in enumerate(sorted(set(records))[:25]):out.append(save(u,f'T-BEAM-{depth}-{n}'))
 Path(f'AXIS-INTERNAL-BEAM-{depth}-{beam}.json').write_text(json.dumps(out,indent=2)+'\n');print(out[:10],flush=True)
if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 4,int(sys.argv[2]) if len(sys.argv)>2 else 32)

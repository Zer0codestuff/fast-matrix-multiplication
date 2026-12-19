from binary425_D182_complete_rank28_double_orphan_lift import *
T=[];U=[]
for r in range(2):
    a0,a1=1<<(2*r),1<<(2*r+1)
    w=1<<r
    for a,b,w0,tail,ghost in [
        (a0,1,w,1,1),(a1,1,w,2,1),(a0^a1,1,w,0,1),
        (a0,2,w,1,0),(a1,2,w,2,0)]:
        T.append((a,b,w0));U.append((a,b|(16 if tail&1 else 0)|(512 if tail>>1 else 0),w|(1<<(16+r) if ghost else 0)))
for j in range(18):
    a=1<<(4+j//8); b=1<<(j%8); w=1<<(j%16)
    T.append((a,b,w))
    U.append((a,(b&15)|((b>>4)<<5),w))
assert len(T)==28
U.extend((1<<(2*r+q),1<<(q*5+4),1<<(16+r))for r in (2,3)for q in range(2))
z=test(T,verify_projected=False)
assert z['status']=='EXACT' and len(z['terms'])==32
assert calc(z['terms'])==calc(U) and z['orphan_basis']==[1,2]
Path('binary425-D186-rank28-double-orphan-positive-control.json').write_text(json.dumps(z,indent=2)+'\n')
print({k:v for k,v in z.items()if k!='terms'},flush=True)

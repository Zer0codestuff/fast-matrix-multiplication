"""Independently replay every binary correction and allowed adaptive-check error schedule."""
from verify import D,states
from math import comb
from itertools import combinations
from collections import Counter,defaultdict
import argparse,json
def basis_data():
    w=sorted({sum((x&1)<<j for j,x in enumerate(v)) for v in states})
    assert len(w)==283 and all(w)
    e={0:0}
    for v in w:e[v]=1
    for v,u in combinations(w,2):e.setdefault(v^u,2)
    return w,e
def parity(x):return x.bit_count()%2
def unpack(x):
    assert 0<x<1<<63
    a=next(x>>(7*j)&127 for j in range(9) if x>>(7*j)&127)
    parts=[x>>(7*j)&127 for j in range(9)]
    assert set(parts)<={0,a}
    return a,sum(int(v!=0)<<j for j,v in enumerate(parts))
def read(name):
    with open(D/name) as f:
        nr,maxd,m,plen=map(int,f.readline().split())
        prefix=list(map(int,f.readline().split()));roots=list(map(int,f.readline().split()))
        nodes=[tuple(map(int,l.split())) for l in f if l.strip()]
    assert len(prefix)==plen and len(roots)==1<<nr and len(nodes)==m
    for x in prefix:unpack(x)
    for i,(p,z,u,ans) in enumerate(nodes):
        if p:
            unpack(p);assert 0<=z<i and 0<=u<i and not ans
        else:assert z==u==-1
    assert all(0<=x<m for x in roots)
    return nr,maxd,prefix,roots,nodes
def sig(p,v):return sum(parity(x&v)<<j for j,x in enumerate(p))
def replay(path):
    w,e=basis_data();nr,maxd,prefix,roots,nodes=read(path)
    cases=Counter();depths=Counter();min_clean=0;worst=0
    reach=set()
    for x,c in e.items():
        assert c in (0,1,2)
        clean=sig(prefix[:nr],x) 
        for h in range(3-c):
            for false in combinations(range(maxd),h):
                low=sum(1<<j for j in false)
                start=clean^(low&((1<<nr)-1));j=roots[start];k=nr
                while nodes[j][0]:
                    reach.add(j);p,z,u,a=nodes[j];v=parity(p&x)^(low>>k&1);j=(z,u)[v];k+=1
                reach.add(j);assert k<=maxd and nodes[j][3]==x,(x,false,start,k)
                cases[c,h]+=1;worst=max(worst,k);depths[k]+=1
                if x==0 and not low:min_clean=k
    assert len(reach)<=len(nodes)
    vol=sum(sum(comb(15,i) for i in range(3-c)) for c in e.values())
    assert vol>32768 and worst==16
    result=dict(cert=path,output_correction_counts=dict(Counter(e.values())),input_prefix=nr,clean_queries=min_clean,max_queries=worst,binary_transcripts_checked=sum(cases.values()),sphere_size_15=vol,reached_nodes=len(reach),certificate_nodes=len(nodes),leaf_depth_counts=dict(depths))
    if nr==10:
        h=defaultdict(list)
        for v in w:h[sig(prefix[:10],v)].append(v)
        tail=prefix[10]
        assert min(s.bit_count() for s in h)>=2 and max(map(len,h.values()))==2
        coll={s:vv for s,vv in h.items() if len(vv)==2}
        assert len({sig(prefix,v) for v in w})==len(w)
        assert all(parity(tail&(a^b)) for a,b in coll.values())
        assert nodes[roots[0]][0]==tail
        for s,(a,b) in coll.items():assert parity(nodes[roots[s]][0]&(a^b))
        result['characteristic_2_lift']={'collided_signatures':len(coll),'minimum_weight':min(s.bit_count() for s in h),'max_multiplicity':2,'all_collided_prefix_roots_separate':True}
    return result
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('witness',nargs='?',default='binary-two-char2.txt');f=ap.parse_args()
    print(json.dumps(replay(f.witness),indent=2))

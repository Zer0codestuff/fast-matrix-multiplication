"""Check whether C17's exact bridge can be repeated at a moving vertex or another fixed vertex."""
import json
from five_cut_symbolic import co,init,zero,cuts
from six_cut_partial_symbolic import PartialCut,ix
from partial_chain_symbolic import terminal_coords,HERE

RULES=[(2,{14:1,16:-1}),(2,{15:1,23:-1}),(2,{14:1,15:-1,0:-1}),
       (1,{14:1,16:-1,0:-1}),(0,{14:1,16:2,15:1,23:1})]


def rot(k,b):return (k//3)*3+(k%3+b)%3


def run():
    init(5);A=json.load(open(HERE/'six-cut-partial-scout-d9.json'));P=A['results'][4];Z=PartialCut(P,A['d']);cuts.append(Z)
    results=[]
    for stage in (5,6):
        delta=[set() for _ in range(3)]
        if stage==6:delta[P['cut'][0]].add(ix(P['original'],A['d']))
        for v in range(7):
            X=('boundary',(v,),0)
            for k in range(3):
                passes=[]
                for g,r in RULES:
                    j=(g+k)%3
                    for u,w in terminal_coords(X,j,delta):
                        t=sum((co(stage,j,('boundary',(v,),rot(s,k)),u,w)*h for s,h in r.items()),zero)
                        if t:
                            passes.append(dict(ok=False,coordinate=[u,w],witness=str(t)));break
                    else:passes.append(dict(ok=True))
                count=sum(h['ok'] for h in passes)
                report=dict(stage=stage,vertex=v,rotation=k,identities=count,all=count==5,rules=passes)
                results.append(report)
                if count>=3:print(stage,v,k,count,flush=True)
    (HERE/'repeat-boundary-bridge-scout.json').write_text(json.dumps(results,indent=2))

if __name__=='__main__':run()

"""Checked cleanup of an ambiguous correction class by redoing original products."""
from collections import Counter
import json
from verify import D, W, states, sign_normal
def evaluate(path):
    v=json.loads((D/path).read_text());m=Counter(map(sign_normal,W));mult=[m[w] for w in states]+[0]*v['early'];hist=Counter()
    def recurse(tree):
        if type(tree) is int:return {tree},0
        sub=[recurse(k) for k in tree['branches'].values()];ids=set().union(*(s for s,c in sub))
        weights=[mult[k] for k in ids];cost=sum(weights)-(max(weights) if min(weights)>0 else 0)
        return ids,min(cost,7+max(c for s,c in sub))
    for p,classes in v['trees'].items():
        for it in classes:
            ids,c=recurse(it['tree']);assert ids==set(it['group']);hist[c]+=1
    r=7-len(v['shared']['residual']) if 'shared' in v else 0
    base=313+7*v['early']-r
    return {'prefix_products':base,'adaptive_tail_products_max':max(hist),'total_products_max':base+max(hist),'profile':dict(sorted(hist.items())),'multiplicity':dict(Counter(mult[:len(states)]))}
if __name__=='__main__':print(json.dumps(evaluate('shared4.json'),indent=2))

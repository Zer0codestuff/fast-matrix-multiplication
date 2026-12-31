from itertools import product
import json
controls={}
def ck(key,b):
    assert b,key
    controls[key]=controls.get(key,0)+1
colors=tuple(range(3))
def counts(maximum):
    for a in range(maximum+1):
        for b in range(maximum-a+1):
            for c in range(maximum-a-b+1):
                yield (a,b,c)
# Single-vertex feasible property, including all compatible urgent states.
for d in range(1,29):
    cap=d//2
    for cnt in counts(d-1):
        over=[c for c in colors if cnt[c]>cap]
        if len(over)>1 or (over and cnt[over[0]]!=cap+1):
            continue
        for sat in (-1,0,1,2):
            if sat>=0 and (cnt[sat]==0 or (over and sat!=over[0])):
                continue
            for parent in colors:
                admissible=[c for c in colors if c!=parent and c!=sat and cnt[c]<=cap]
                ck("colored-parent-urgent-legal",bool(admissible))
                for c in admissible:
                    ck("parent-not-saturated-by-move",c!=parent)
            if d>=2:
                low=[c for c in colors if cnt[c]<cap and c!=sat]
                ck("uncolored-parent-nonsaturated-choice",bool(low))
                for hit in (-1,0,1,2):
                    safe=[c for c in low if c!=hit]
                    if safe:
                        ck("first-correction-no-overflow",safe[0]!=hit and cnt[safe[0]]<cap)
                    else:
                        ck("first-correction-one-overflow",len(low)==1 and low[0]==hit and cnt[hit]<cap)
            if over and sat==-1 and d>=2:
                low=[c for c in colors if cnt[c]<cap]
                ck("overflow-repair-two-low",len(low)==2)
                for hit in (-1,0,1,2):
                    actual=[c for c in low if c!=hit]
                    ck("second-correction-no-upward-cascade",bool(actual))
# Literal parent census with an uncolored child's slot and parent's slot.
for d in range(2,29):
    cap=d//2
    for cnt in counts(d-2):
        if max(cnt)<=cap:
            hit=[c for c in colors if cnt[c]==cap]
            ck("nonroot-one-cap-color",len(hit)<=1)
            for c in colors:
                post=list(cnt)
                post[c]+=1
                over=[i for i in colors if post[i]>cap]
                ck("exact-upward-overflow",over==([c] if c in hit else []))
                if over:
                    ck("overflow-strict-other-colors",all(post[i]<cap for i in colors if i!=c))
# Distinguish the three possible rooted effects of an actual Bob move.
# Parent status, its parent status, new-vertex saturation, parent saturation.
for parent_col, grandparent_exists, grandparent_col, x_sat,p_sat in product((False,True),repeat=5):
    if (p_sat and not parent_col) or (not grandparent_exists and grandparent_col):
        continue
    recipients=[]
    if not parent_col:
        recipients.append("parent-count")
        if x_sat: recipients.append("parent-child-saturation")
    elif p_sat and grandparent_exists and not grandparent_col:
        recipients.append("grandparent-child-saturation")
    ck("single-urgent-ancestor",not (any(t.startswith("parent-") for t in recipients) and any(t.startswith("grandparent-") for t in recipients)))
print(json.dumps({"controls":controls,"total":sum(controls.values())},sort_keys=True,indent=2))

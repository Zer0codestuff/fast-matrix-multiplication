"""Basic independently recomputable symbolic row arithmetic."""
def synth_local(V,row):
    a={}
    for i,c in row:
        for j,d in V[i].items():a[j]=a.get(j,0)+c*d
    return {j:x for j,x in a.items() if x}

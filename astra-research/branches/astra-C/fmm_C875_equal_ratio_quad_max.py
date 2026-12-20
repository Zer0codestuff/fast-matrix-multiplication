from fmm_C875_equal_ratio_gram_scout import *
for ph,sg in itertools.product((0,2),(1,-1)):
    diff,rho,_=build(ph,sg,sg)
    sigma=rho-diff[0]+diff[1]
    result=[]
    for eq,variable in ((rho,c),(sigma,e)):
        coeff=Poly(eq,variable)
        A,B,C=(cancel(coeff.nth(i)) for i in (2,1,0))
        result.append((factor(A),factor(C-B*B/(4*A)),factor(-B/(2*A))))
    print(ph,sg,result,flush=True)
    for ind,(A,M,_) in enumerate(result):
        var=n if ind==0 else m
        if ph==0: assert A==-18*d/(d-2) or factor(A+18*d/(d-2))==0
        else: assert A==18*d**2/(2*d-1) or factor(A-18*d**2/(2*d-1))==0
        expected = (var+3)**2*(var**2+3)/(18*(var+1)**2) if sg==1 else 0
        assert factor(M-expected)==0

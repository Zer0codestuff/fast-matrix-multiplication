#!/usr/bin/env python3
"""Read the project FMMQ primitive data and derive p=3 term weights."""
import gzip,sys
def val(n):
    assert n
    j=0
    while n%3==0:j+=1;n//=3
    return j
with gzip.open(sys.argv[1],'rt') as f:
    assert f.readline().strip()=='FMMQ1 4 4 4 50'
    n=0
    for line in f:
        I=iter(map(int,line.split())); a,b=next(I),next(I);w=val(a)-val(b)
        arr=[]
        for _ in range(3):
            z=[0]*16
            for _ in range(next(I)):k=next(I);z[k]=next(I)
            arr+=z
        print(w,*arr);n+=1
    assert n==50

"""Exact integer dynamics. Requires Python 3.10+ and SymPy.
isprime for integers above 2**64 is a probable-prime screen, not a certificate.
Run the default samples or use --large for the 885-digit example.
"""
from sympy import isprime, nextprime
from sympy.ntheory.modular import crt
from collections import Counter
from decimal import Decimal
import sys

def v(x,p):
    assert x>0
    if p==2:return (x&-x).bit_length()-1
    k=0
    while x%p==0: k+=1; x//=p
    return k

def candidate(r,m):
    for j in range(10000):
        if isprime(r+j*m):return r+j*m
    raise RuntimeError("candidate search cap reached")

def first(k):
    r,m=map(int,crt([2**k,3**k],[-1,1]))
    return candidate(r,m)

def orbit(x):
    odds=[x];steps=[0]; events=[]; record=x
    while x!=1:
        i=len(odds)-1
        a,b=v(x+1,2),v(x-1,3)
        if i and a>=2 and b>=2:
            h=min(i,b); cost=steps[i]-steps[i-h]; z=odds[i-h]
            shadow=z-2**cost*((x-1)//3**h)
            assert 1<=shadow and 3**h*shadow<2**cost and z>x
            peak=2*3**(a-1)*((x+1)>>a)-1
            events.append((min(a,b),peak>record))
        y=3*x+1; e=v(y,2);x=y>>e
        record=max(record,x)
        odds.append(x);steps.append(steps[-1]+e)
        if len(odds)>100000:raise RuntimeError('orbit cap reached')
    return odds,steps,events

def build(k,r):
    D=2**(3*k-1); A=3**(2*k-1); C=A+D-6**k
    M=D**r
    endconst=C*((A**r-M)//(A-D))
    # Force endpoint to be -1+2^k mod 2^(k+1).
    Q=M*2**(k+1)
    t=((M*(2**k-1)-endconst)*pow(A**r,-1,Q))%Q
    z,m=map(int,crt([Q,3**(k+1)],[t,1+3**k]))
    p=candidate(z,m)
    odds,steps,_=orbit(p);l=2*k-1
    for i in range(r+1):
        x=odds[i*l]
        assert v(x+1,2)==k==v(x-1,3)
        if i<r:
            assert [steps[j+1]-steps[j] for j in range(i*l,(i+1)*l)]==[1]*(k-1)+[2]*k
            assert D*odds[(i+1)*l]==A*x+C
    print(k,r,'start',p,'digits',len(str(p)),'ratio',Decimal(odds[r*l])/Decimal(p),'steps to 1',steps[-1])
    if r<=4:print('boundaries',odds[:r*l+1:l])

if __name__=='__main__':
    counts=Counter();records=Counter()
    for k in range(1,101):
        odds,steps,events=orbit(first(k))
        for strength,hit in events:
            for j in range(2,strength+1):counts[j]+=1;records[j]+=int(hit)
    print('threshold, starts of runs, new odd records')
    for j in sorted(counts):print(j,counts[j],records[j])
    for k,r in [(4,3),(4,100),(6,50)]+([(10,100)] if '--large' in sys.argv else []): build(k,r)

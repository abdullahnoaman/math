"""Exact positive-base counts before sieving. No runtime extrapolation."""
def exps(cap):
    return [n for n in range(7,cap+1) if n==7 or all(n%p for p in (2,3,5,7))]
def radius(k,bits):
    lo,hi=0,1<<15
    assert hi**k>=1<<bits
    while lo+1<hi:
        m=(lo+hi)//2
        if m**k<1<<bits:lo=m
        else:hi=m
    return lo
for cap,b in [(103,102),(97,95)]:
    e=exps(cap)
    pairs=[(j,k) for j in e for k in e if j<=k]
    rows=sum(radius(k,b) for j,k in pairs)
    box=sum(radius(j,b)*radius(k,b) for j,k in pairs)
    print('cap, bits, exponent pairs, rows, positive pairs, seventh root:',cap,b,len(pairs),rows,box,radius(7,b))
for cap in (103,101):
    print('mixed cap, exponents, rows per small/large rectangle:',cap,len(exps(cap)),*[sum(radius(k,b) for k in exps(cap)) for b in (102,99)])

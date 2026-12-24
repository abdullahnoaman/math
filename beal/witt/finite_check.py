"""Exhaustive finite residue-ring analogue. No p-adic or Witt assumptions."""
from itertools import combinations, product
from math import prod

def valuation(n,p):
    if n==0:
        raise ValueError("duplicate evaluation point")
    k=0
    while n%p==0:
        n//=p
        k+=1
    return k

def pivots(points,weights,p):
    left=list(range(len(points)))
    result=[]
    a=list(weights)
    while left:
        i=min(left,key=a.__getitem__)
        result.append(a[i])
        left.remove(i)
        for j in left:
            a[j]+=valuation(points[j]-points[i],p)
    return result

def image_size(points,weights,p,x):
    # Monic reduction modulo the product of X - point leaves n coefficients.
    n=len(points)
    modulus=p**x
    matrix=[[p**a*r**k % modulus for k in range(n)] for a,r in zip(weights,points)]
    return len({tuple(sum(c*z for c,z in zip(coeff,row))%modulus for row in matrix)
        for coeff in product(range(modulus),repeat=n)})

count=0
for p,x in [(2,1),(2,2),(2,3),(3,1),(3,2)]:
    for n in [1,2,3]:
        for pts in combinations(range(6),n):
            for a in product(range(2),repeat=n):
                q=pivots(pts,a,p)
                predicted=p**sum(min(x,v) for v in q)
                actual=image_size(pts,a,p,x)
                if actual*predicted!=p**(n*x):
                    raise ValueError((p,x,pts,a,q,predicted,actual))
                count+=1
print(count,'exact weighted image-size checks passed')

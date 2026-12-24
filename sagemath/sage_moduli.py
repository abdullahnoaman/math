"""Run with sage -python sage_moduli.py. No field multiplication used for expected results."""
from sage.all import GF, PolynomialRing, matrix
x=PolynomialRing(GF(7),'x').gen()
count=0
for a in range(7):
    for c in range(7):
        f=x**2+a*x+c
        if not f.is_irreducible(): continue
        F=GF(49,'b',modulus=f)
        b=F.gen()
        elems={(i,j):F(i)+j*b for i in range(7) for j in range(7)}
        assert len(set(elems.values()))==49
        mats={k:matrix(F,[[v]]) for k,v in elems.items()}
        bad=outside=0
        for (i,j),M in mats.items():
            for (u,v),N in mats.items():
                expected=elems[((i*u-c*j*v)%7,(i*v+j*u-a*j*v)%7)]
                if (M*N)[0,0]!=expected:
                    bad+=1
                    if not (j and v): outside+=1
        print(f, type(M).__name__, 'Conway', F.is_conway(), 'errors',bad,'errors with a prime-field operand',outside,flush=True)
        count+=1
assert count==21

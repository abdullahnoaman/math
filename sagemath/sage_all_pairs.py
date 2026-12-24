"""Run with sage -python sage_all_pairs.py on SageMath 10.9."""
from sage.all import GF, PolynomialRing, matrix
R = PolynomialRing(GF(7), 'x')
x = R.gen()
for label,F in [('custom',GF(49,'b',modulus=x**2+x-1)),('default',GF(49,'d'))]:
    b=F.gen()
    elts=list(F)
    assert len(set(elts))==49
    for mode,kw in [('dense',{}),('sparse',{'sparse':True}),('generic',{'implementation':'generic'})]:
        M={a:matrix(F,[[a]],**kw) for a in elts}
        bad=sum((M[a]*M[c])[0,0]!=a*c for a in elts for c in elts)
        print(label,mode,type(M[b]).__name__,bad,'mismatches / 2401','generator square',(M[b]*M[b])[0,0],'scalar',b*b,flush=True)

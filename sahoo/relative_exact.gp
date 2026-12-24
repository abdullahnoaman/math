\\ Exact relative class number by the odd-character product at prime conductor.
\\ F(X) = sum_i [g^i]_r X^i. The roots of X^n+1 enumerate odd characters.
{
  forprime(r=5,199,
    if (!setsearch(Set([5,7,11,13,19,23,37,47,53,59,61,67,71,79,83,101,103,107,131,139,149,163,167,173,179,181,191,197,199]),r),next);
    my(n=(r-1)/2,g=znprimroot(r),f=sum(i=0,r-2,lift(g^i)*x^i));
    my(h=2*r*polresultant(x^n+1,-f,x)/(2*r)^n);
    if(type(h)!="t_INT" || h<1,error("nonpositive or nonintegral"));
    my(o=znorder(Mod(2,r)),inert=if(o%2,o,o/2)==n);
    print(r," ",h," ",valuation(h,2)," ",inert," ",r%8!=1);
  );
}
quit;

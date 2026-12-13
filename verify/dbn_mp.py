import mpmath as mp
def integrals(nu,t,y):
    a=nu-mp.mpf(1)/2
    # substitution x = 1 - u, 1 - x^2 = u (2 - u).  On [0, 1/m] the factor u^a is removed exactly by
    # u = s^p, p = 1/(a+1)  (u^a du = p ds), so tanh-sinh sees an integrand without endpoint
    # singularity; on [1/m, 1] the integrand is smooth.
    m=max(4,int(abs(y)/2)+2)
    pts=[mp.mpf(k)/m for k in range(1,m+1)]
    p=1/(a+1)
    g=lambda u,k,trig: (1-u)**k*mp.exp(t*(1-u)**2)*(2-u)**a*trig(y*(1-u))
    def I(k,trig,sgn):
        near=p*mp.quad(lambda s: g(s**p,k,trig),[0,(mp.mpf(1)/m)**(1/p)])
        far=mp.quad(lambda u: u**a*g(u,k,trig),pts)
        return 2*sgn*(near+far)
    H  = I(0,mp.cos, 1)
    Hy = I(1,mp.sin,-1)
    Ht = I(2,mp.cos, 1)
    Hyt= I(3,mp.sin,-1)
    return H,Hy,Ht,Hyt
def collide(nu,t,y,tol=None,maxit=40,verbose=False):
    nu=mp.mpf(nu); t=mp.mpf(t); y=mp.mpf(y)
    tol=tol or mp.mpf(10)**(-mp.mp.dps+5)
    for it in range(maxit):
        H,Hy,Ht,Hyt=integrals(nu,t,y)
        Hyy=-Ht
        # F=(H,Hy); J=[[Ht,Hy],[Hyt,Hyy]] in (t,y)
        det=Ht*Hyy-Hy*Hyt
        dt=( H*Hyy-Hy*Hy)/det
        dy=( Ht*Hy-Hyt*H)/det
        t-=dt; y-=dy
        if verbose: print(it, mp.nstr(t,20), mp.nstr(y,20), mp.nstr(dt,3))
        if abs(dt)<tol and abs(dy)<tol: break
    return t,y
if __name__=='__main__':
    import sys
    mp.mp.dps=int(sys.argv[1]) if len(sys.argv)>1 else 30
    t,y=collide(1,-2.30653,7.303,verbose=True)
    print(mp.nstr(t,mp.mp.dps), mp.nstr(t/4,mp.mp.dps), mp.nstr(y,mp.mp.dps))

import numpy as np, sys
from scipy.special import iv
def M(G,N,z):
    z=np.asarray(z,dtype=complex)
    if G=='U':
        A=np.empty(z.shape+(N,N),complex)
        for j in range(N):
            for k in range(N): A[...,j,k]=iv(j-k,z)
        return np.linalg.det(A)
    if G=='SU':
        s=0
        L=int(np.abs(z).max())+25
        for l in range(-L,L+1):
            A=np.empty(z.shape+(N,N),complex)
            for j in range(N):
                for k in range(N): A[...,j,k]=iv(j-k+l,z)
            s=s+np.linalg.det(A)
        return s
    if G=='Sp':
        n=N; A=np.empty(z.shape+(n,n),complex)
        for j in range(n):
            for k in range(n): A[...,j,k]=iv(j-k,2*z)-iv(j+k+2,2*z)
        return np.linalg.det(A)
    if G=='SO':
        if N%2==0:
            n=N//2; A=np.empty(z.shape+(n,n),complex)
            c=lambda j:1.0 if j==0 else np.sqrt(2)
            for j in range(n):
                for k in range(n): A[...,j,k]=(iv(j-k,2*z)+iv(j+k,2*z))*c(j)*c(k)/2
            return np.linalg.det(A)
        n=N//2; A=np.empty(z.shape+(n,n),complex)
        for j in range(n):
            for k in range(n): A[...,j,k]=iv(j-k,2*z)-iv(j+k+1,2*z)
        return np.exp(z)*np.linalg.det(A) if n>0 else np.exp(z)
    if G=='O':
        if N%2==0:
            n=N//2
            if n-1>0:
                A=np.empty(z.shape+(n-1,n-1),complex)
                for j in range(n-1):
                    for k in range(n-1): A[...,j,k]=iv(j-k,2*z)-iv(j+k+2,2*z)
                m=np.linalg.det(A)
            else: m=np.ones(z.shape,complex)
        else:
            n=N//2
            if n>0:
                A=np.empty(z.shape+(n,n),complex)
                for j in range(n):
                    for k in range(n): A[...,j,k]=iv(j-k,2*z)+iv(j+k+1,2*z)
                m=np.exp(-z)*np.linalg.det(A)
            else: m=np.exp(-z)
        return 0.5*(M('SO',N,z)+m)
gu,gw=np.polynomial.hermite_e.hermegauss(80); gw=gw/gw.sum()
def F(G,N,t,y):
    y=np.atleast_1d(y)
    if t==0: return M(G,N,1j*y)
    a=np.sqrt(complex(2*t))
    z=a*gu[None,:]+1j*y[:,None]
    return (M(G,N,z)*gw).sum(1)
def check(G,N,t,Y=40,n=8001):
    ys=np.linspace(0.0,Y,n); f=F(G,N,t,ys)
    fr=f.real; imr=np.abs(f.imag).max()/np.abs(f).max()
    sc=int(np.sum(np.sign(fr[1:])!=np.sign(fr[:-1])))
    d=np.diff(fr); viol=[]
    for i in range(1,len(d)):
        if d[i-1]<0<=d[i] and fr[i]>0: viol.append(ys[i])
        if d[i-1]>0>=d[i] and fr[i]<0: viol.append(ys[i])
    return sc, viol[:4], imr
if __name__=='__main__':
    G=sys.argv[1]; N=int(sys.argv[2])
    for t in [float(s) for s in sys.argv[3:]]:
        print(G,N,t,check(G,N,t),flush=True)

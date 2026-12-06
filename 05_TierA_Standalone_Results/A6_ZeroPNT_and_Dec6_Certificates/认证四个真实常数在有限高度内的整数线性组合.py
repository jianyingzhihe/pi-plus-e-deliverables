"""用整系数格基变换和精确投影长度排除有限高度的 1,e,e²,π² 关系。"""
from fractions import Fraction as F
from math import isqrt
from sympy import Matrix
from 核对相邻指数逼近平方的分母与带符号误差 import apery
from 精确求普通阿佩里分母首次进入零余数的乘数 import factorial_interval


def arctan_bounds(den,bits):
    power=den
    partial=F(0)
    n=0
    while True:
        term=F((-1)**n,(2*n+1)*power)
        if abs(term)*(1<<bits)<1:
            return tuple(sorted((partial,partial+term)))
        partial+=term
        power*=den*den
        n+=1


def certificate(bits,height):
    scale=1<<bits
    e,tail=factorial_interval(bits+64)
    intervals=[(F(1),F(1)),(e,e+tail),(e*e,(e+tail)**2)]
    n=64
    while True:
        x,y=apery(n)
        if round(scale*x)==round(scale*y):
            break
        n*=2
    intervals.append(tuple(sorted((x,y))))
    nearest=[]
    for lo,hi in intervals:
        assert round(scale*lo)==round(scale*hi)
        nearest.append(round(scale*lo))
    al,au=arctan_bounds(5,bits+20)
    bl,bu=arctan_bounds(239,bits+20)
    assert round(scale*(16*al-4*bu)**2)==nearest[-1]==round(scale*(16*au-4*bl)**2)
    gram=Matrix.eye(4).row_join(Matrix(nearest))
    reduced, change = integer_reduce(gram)
    assert change*gram==reduced and abs(change.det())==1
    # 前缀Gram行列式之比是正交化基向量的平方长度。
    # 任一非零格向量在最后使用的基方向上投影，模至少为其中相应的一份长度。
    prev=1
    lengths=[]
    for i in range(1,5):
        part=reduced[:i,:]
        det=int((part*part.T).det())
        lengths.append(F(det,prev))
        prev=det
    lower=isqrt(min(lengths).__floor__())
    assert lower**2 > 8*height*height
    print("bits, last Apéry row, guaranteed lattice norm at least 10^k, excluded height",bits,n,len(str(lower))-1,height)
    return lower


def integer_reduce(gram):
    # 分母清掉的Gram-Schmidt系数和前缀Gram行列式，全程用整数。
    b=[list(map(int,gram.row(j))) for j in range(4)]
    u=[[int(i==j) for j in range(4)] for i in range(4)]
    d=[1]*5
    coeff=[[0]*4 for _ in range(4)]
    for i in range(4):
        for j in range(i+1):
            value=sum(x*y for x,y in zip(b[i],b[j]))
            for k in range(j):
                value,rem=divmod(d[k+1]*value-coeff[i][k]*coeff[j][k],d[k])
                assert rem==0
            if i==j:
                d[i+1]=value
            else:
                coeff[i][j]=value

    k=1
    while k<4:
        for j in reversed(range(k)):
            r=(2*coeff[k][j]+d[j+1])//(2*d[j+1])
            if r:
                b[k]=[x-r*y for x,y in zip(b[k],b[j])]
                u[k]=[x-r*y for x,y in zip(u[k],u[j])]
                for i in range(j):
                    coeff[k][i]-=r*coeff[j][i]
                coeff[k][j]-=r*d[j+1]
        lam=coeff[k][k-1]
        old=d[k]
        new,rem=divmod(d[k+1]*d[k-1]+lam*lam,old)
        assert rem==0
        if 4*new>=3*old:
            k+=1
            continue
        b[k-1],b[k]=b[k],b[k-1]
        u[k-1],u[k]=u[k],u[k-1]
        coeff[k-1][:k-1],coeff[k][:k-1]=coeff[k][:k-1],coeff[k-1][:k-1]
        for i in range(k+1,4):
            nextval,rem=divmod(d[k+1]*coeff[i][k-1]-lam*coeff[i][k],old)
            assert rem==0
            prevval,rem=divmod(new*coeff[i][k]+lam*nextval,d[k+1])
            assert rem==0
            coeff[i][k-1],coeff[i][k]=prevval,nextval
        d[k]=new
        k=max(1,k-1)
    return Matrix(b),Matrix(u)


if __name__=="__main__":
    q0,q=1,1
    for m in range(1,20):
        q0,q=q,(4*m+2)*q+q0
    inverse_precision=10**20
    H=1000*q*q*inverse_precision
    assert H**2*(12*H+50000*inverse_precision+1)<10**246
    assert certificate(3500,10**250)>10**263

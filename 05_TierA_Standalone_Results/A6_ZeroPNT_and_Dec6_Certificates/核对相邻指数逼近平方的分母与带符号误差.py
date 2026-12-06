"""用整数递推、素数幂上的线性方程及有理区间核对平方组合。"""
from fractions import Fraction
from math import comb, factorial, gcd, lcm, prod, log


def exponential_rows(last):
    Q, P = [1, 1], [1, 3]
    for j in range(1,last):
        Q.append((4*j+2)*Q[-1]+Q[-2])
        P.append((4*j+2)*P[-1]+P[-2])
    return [(q*q,q*p,p*p) for q,p in zip(Q,P)]


def rows(start, order, length):
    source=exponential_rows(start+order+length-1)
    weights=[comb(order,j) for j in range(order+1)]
    result=[]
    for i in range(start,start+length):
        values=tuple(sum(w*source[i+j][a] for j,w in enumerate(weights)) for a in range(3))
        assert all(value % 2**order == 0 for value in values)
        result.append(tuple(value//2**order for value in values))
    return result


def apery(n):
    a0,a1=1,3
    b0,b1=Fraction(0),Fraction(5)
    for j in range(1,n+1):
        v=11*j*j+11*j+3
        a0,a1=a1,(v*a1+j*j*a0)//(j+1)**2
        b0,b1=b1,(v*b1+j*j*b0)/(j+1)**2
    return 6*b0/a0,6*b1/a1


def vp(x,p):
    if x==0:
        raise ValueError("零没有有限的素数指数")
    v=0
    while x%p==0:
        x//=p
        v+=1
    return v


def weights_for(prime, power, d, c, samples):
    u=vp(d,prime)
    modulus=prime**max(power,2*u+1)
    first=[q % modulus for q,_,_ in samples]
    second=[(v if u else c*c*q-2*c*d*b+d*d*v)%modulus for q,b,v in samples]
    for i in range(len(first)):
        for j in range(i+1,len(first)):
            det=first[i]*second[j]-first[j]*second[i]
            if det%prime:
                inv=pow(det,-1,modulus)
                w=[0]*len(first)
                w[i]=-first[j]*inv%modulus
                w[j]=first[i]*inv%modulus
                return w,modulus
    raise AssertionError("相应的两列没有找到可逆子式")


def combine(samples,c,d,factors):
    ws=[0]*len(samples)
    period=1
    for p,a in factors:
        new,mod=weights_for(p,a,d,c,samples)
        ws=[w+period*((z-w)*pow(period,-1,mod)%mod) for w,z in zip(ws,new)]
        period*=mod
    sums=[sum(w*row[i] for w,row in zip(ws,samples)) for i in range(3)]
    Q,B,C=sums
    top=c*c*Q-2*c*d*B+d*d*C
    bot=d*d*Q
    reduced=Fraction(top,bot)
    for p,a in factors:
        assert vp(reduced.denominator,p)>=a
    return top,bot,reduced,ws


def e_error(top,bot,c,d):
    num,den,j=1,1,0
    while den<=bot*10**80:
        j+=1
        num,den=j*num+1,j*den
    lo=Fraction(num,den)
    hi=lo+Fraction(2,(j+1)*den)
    r=Fraction(c,d)
    assert hi<r
    return max(abs(top-bot*(r-lo)**2),abs(top-bot*(r-hi)**2))


def rank_three(samples,p):
    base=[]
    for row in samples:
        vec=[x%p for x in row]
        for col,pivot in base:
            factor=vec[col]
            vec=[(a-factor*b)%p for a,b in zip(vec,pivot)]
        if any(vec):
            col=next(i for i,v in enumerate(vec) if v)
            vec=[z*pow(vec[col],-1,p)%p for z in vec]
            base.append((col,vec))
            # 保持各主元在插入前已被消去；按插入顺序消元。
            if len(base)==3:
                return True
    return False


def full_apery_denominator(n):
    """使有符号组合的第一列为完整阿佩里分母的非零倍数；行选择不使用候选分数。"""
    z,_=apery(n)
    R,S=z.numerator,z.denominator
    m=1
    while rows(m+1,m+1,1)[0][0]<=n:
        m+=1
    bottom=rows(m,m,1)[0][0]
    assert bottom<=n
    block=8
    while True:
        data=rows(m,m,block)
        if data[-1][0]>bottom*S:
            break
        block*=2
    data=[v for v in data if v[0]<=bottom*S]
    seen={}
    for j in range(bottom+1):
        remainder=j*S
        B=C=0
        for q,b,c in reversed(data):
            digit,remainder=divmod(remainder,q)
            B+=digit*b
            C+=digit*c
        if remainder not in seen:
            seen[remainder]=(j,B,C)
            continue
        prev,old_b,old_c=seen[remainder]
        t=j-prev
        D=t*S
        B-=old_b
        constant=C-old_c-t*R
        discriminant_quarter=B*B-D*constant
        assert discriminant_quarter>0
        from math import isqrt
        return m,prev,j,discriminant_quarter,isqrt(discriminant_quarter)**2==discriminant_quarter
    raise AssertionError("余数抽屉计数失败")



if __name__=="__main__":
    trial_primes=(3,5,7,11,13,17,19,23,29,31,37,41,43)
    count=0
    for j,(_,mixed,_) in enumerate(exponential_rows(25)):
        expansion=sum((-1)**b*comb(2*b,b)*factorial(2*b)*comb(j+b,2*b) for b in range(j+1))
        assert expansion==(-1)**j*mixed
    for k in range(1,11):
        for m0 in (3,19,41):
            data=rows(m0,k,2*k+6)
            odd_factorial=factorial(k) >> vp(factorial(k),2)
            assert all(b%odd_factorial==0 for _,b,_ in data)
            for p in trial_primes:
                if p>k+1:
                    assert rank_three(data[:5],p)
                weights_for(p,2,1,6,data)
                count+=1
    print("已检验的阶数、起点与奇素数组合数",count)
    n=625
    p0,p1=apery(n)
    m=int(n/(2*log(n)))
    data=rows(m,m,2*m+6)
    assert vp(p0.denominator,5)==7
    factors=[(5,8)]
    for p in (3,7,11,13,17,19):
        depth=vp(p0.denominator,p)
        if depth and prod(b**v for b,v in factors)*p**depth < 2**m:
            factors.append((p,depth))
    top,bot,x,ws=combine(data,6,1,factors)
    err=e_error(top,bot,6,1)
    arch_gap=bot*abs(p0-p1)
    leftover=p0.denominator//gcd(p0.denominator,bot)
    assert err>0 and err<Fraction(1,10**12)
    assert arch_gap<Fraction(1,10**12)
    assert x!=p0
    print("阿佩里阶数、起始行、指定的素数幂",n,m,factors)
    print("指定模数、保留的五指数、分母比、尚余分母的二进位数",
          prod(p**v for p,v in factors),vp(x.denominator,5),bot//x.denominator,leftover.bit_length())
    for label,bound in [("自然常数一侧",err),("圆周率一侧",arch_gap)]:
        bits=bound.denominator.bit_length()-bound.numerator.bit_length()-1
        assert 2**bits*bound < 1
        print(label,"通分前整数误差严格小于 2 的负次幂",bits)
    # 候选分母本身含 5。50 次相加清除混合列的 25 余数。
    data=rows(50,50,106)
    _,_,fraction,_=combine(data,29,5,[(5,8),(7,3)])
    assert all(b%25==0 for _,b,_ in data)
    print("候选 29/5 的既约分母中 5 和 7 的指数",vp(fraction.denominator,5),vp(fraction.denominator,7))
    for n in (25,125,625):
        order,prev,now,disc,square=full_apery_denominator(n)
        assert not square
        print("完整分母碰撞：阶、加权次数、两乘数、四分之一判别式模29、是否平方",n,order,prev,now,disc%29,square)


"""M+ and M-. Exact reproduction of the residue formula and the telescoper."""
from pathlib import Path
from math import prod
import json,sys
from n6proof import Q,QP,X,A,U,fa,fb,h0,mul,inverse,sgn
import mseries

scale=-612018696179906019695001600
q=[Q(-768398401,717445350000),Q(1509277,1992903750)]
coefficients=[
    (186334580291186183776920000,-175606461150495363948960000),
    (17160256303930847563904448000,-18336430516167316350749952000),
    (694018898032223214830760364800,-869965694057550173373342950400),
    (16713981332218320154899957043200,-24233258823894488991753170288640),
    (271968369669008019260646469420032,-445620060877017257867865536999424),
    (3203712087696508583639422131363840,-5804574022267402664475739185315840),
    (28517999938857214099325151183572992,-56110262817236823904977393108566016),
    (197405822816341031641681951162105856,-415684804585365396361732275993575424),
    (1083937806322841205517191591785070592,-2414599477837433247719002248421834752),
    (4787342590542789102553241173896986624,-11177466536893822530872019019298242560),
    (17169979882455150834183032335529672704,-41705386895094852001093783500638650368),
    (50309863590958540311387707889479057408,-126366887918273058633507313393116119040),
    (120796775037563980630992775901616275456,-312220828445465005451815306686111940608),
    (237710857904117095889240433187738353664,-629697293629745899846408255533546995712),
    (382321511140217071565410717959937064960,-1034522761060186180871952664741049008128),
    (499511434170212981052910195877468962816,-1376825911780476114770348570523727822848),
    (524770995859934302216877074084039491584,-1469988346093314350620927840917255094272),
    (436395597520482950499285991164624240640,-1239883082563438951039638584367456976896),
    (280507730564839801160036695477007155200,-807004727673362558355703858537395388416),
    (134320327355713805303639729696271237120,-390736746677660254478477839813991989248),
    (45079954884836539323176740501309095936,-132435748104251401586678549741247135744),
    (9456181776169857172906783077021253632,-28025778584078866884910278315387912192),
    (932555375025828183793268957531602944,-2785726946473205592372873935267561472),
]
weight=[QP(list(t))for t in zip(*coefficients)]

def solve(P,D,verbose=False):
    # T - P_M/(scale*h0) = q*fa/fb R(n+1)-R(n).
    W=[a*h0-b*D/scale for a,b in zip(P,weight)]
    D0=D*h0
    z=inverse(q);R=[QP([]),QP([])];V=[Q(0),Q(0)];basis=QP([1])
    for i in range(D.degree()+5):
        R=[u+basis*((v*D(i)-u(i))/basis(i)) for u,v in zip(R,V)]
        V=mul(z,[(f(i)/D0(i)+v)*fb(i)/fa(i)for f,v in zip(W,V)])
        basis*=X-i
    L=mul(q,[fa*f(X+1)for f in R])
    diff=[d*fb*D*D(X+1)-D0*(w*D-fb*D(X+1)*f)for d,w,f in zip(W,L,R)]

    assert not any(diff) and all(f(0)==0 for f in R)
    g=D.gcd(R[0]).gcd(R[1])
    return [f//g for f in R],D//g


def degrees():
    half=(6,7,3,2,4,4,8,1)
    fact=(6,7,5,8,9)
    f=prod(d*X+Q(1,2)+j for d in half for j in range(d))
    g=prod(d*X+1+j for d in fact for j in range(d))
    v=[Q(-1,2**22),0]
    for i in range(6):v=mul(v,(17,-12))
    assert all(x*f*fb==y*g*fa for x,y in zip(v,q))
    d=fb*h0(X+1)/h0
    assert d==prod(X+1+j for j in U+[0]*5)
    diff=[u*d+z for u,z in zip(weight,mul(q,[f(X+1)*fa for f in weight]))]
    for e in (1,-1):
        assert sgn(q[0],e*q[1])==-1 and sgn(q[0]+1,e*q[1])==1
        for a,b in (weight,diff):
            assert all(sgn(a[i],e*b[i])==-e for i in range(a.degree()+1))
    t=(Q(4,scale),0)
    S=(0,0)
    for i in range(12):
        S=[x+y for x,y in zip(S,mul(t,[w(i)for w in weight]))]
        t=mul(q,[u*fa(i)/d(i) for u in t])
        if i in (10,11):
            for e,j in ((1,4),(-1,-28)):
                for pi2 in (Q(49,5),Q(10)):
                    a,b=pi2*S[0]-j,e*pi2*S[1]
                    assert sgn(a+Q(1,2),b)>0 and sgn(a-Q(1,2),b)<0
    print('M+ and M- signed integers: 4, -28',flush=True)

def certificate(T,D,R,E):
    def dump(x):return [str(a)for a in x.coeffs()]
    return {'field':'Q(sqrt(2))','order':'ascending','T_numerator':[dump(f)for f in T],
            'T_denominator':dump(D),'R_numerator':[dump(f)for f in R],'R_denominator':dump(E)}

def finish(T,D,export=False):
    R,E=solve(T,D)
    for d in (D,E):
        assert d.leading_coefficient()==1
        for f,e in d.factor()[1]:
            assert f.degree()==1
            x=-f[0]/f[1]
            assert x<0 or x.denominator!=1
    print('M: rational functions',T[0].degree(),D.degree(),R[0].degree(),E.degree(),flush=True)
    doc=certificate(T,D,R,E)
    name=Path(__file__).with_name('M_certificate.json')
    if export:name.write_text(json.dumps(doc,indent=2)+'\n',encoding='utf8')
    else:assert json.loads(name.read_text(encoding='utf8'))==doc

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run with assertions enabled.')
    degrees()
    finish(*mseries.transform(),export='--export'in sys.argv)

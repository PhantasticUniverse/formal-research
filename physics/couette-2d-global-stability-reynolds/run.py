#!/usr/bin/env python3
"""
Rigorous global asymptotic stability certificate for 2D plane Couette flow at
streamwise period L = 1659/1000 for all Reynolds numbers 0 < Re <= 210, certifying
    kappa(1659/1000) = 1 / Re_G(1659/1000) in [0, 1/210].

Complete self-contained verification in 35-digit mpmath.iv interval arithmetic:
1. Orr energy stability on (0, 177] and tail dissipation Gamma(v; 1/Re) <= kappa ||v||^2
   on [177, 210] certified on infinite-dimensional H^2_0(-1/2, 1/2) via exact mpmath.iv
   Legendre inner products, exact Legendre-tail Schur-complement bounds (k = 1, 2, 3),
   and elementary Poincare bounds (k = 0, |k| >= 4).
2. Exact L^2-orthonormal 8-mode basis defined via exact mpmath.iv Gram-Schmidt
   orthonormalization of the polynomial streamfunction seeds (zero orthonormality error).
3. All Galerkin tensors (L_D, L_A, N), trial-Leray tail bounds (g_0, G_aa), and the
   exact resolved-tail energy coupling matrix H(nu) for 4 (dV/dQ) <v, S_nu u_a> are
   computed via exact mpmath.iv polynomial and Taylor-remainder trigonometric integrals
   (zero float64 quadrature), with rigorous additive Weyl spectral-norm upper bounds
   (zero multiplicative hacks).
4. Single 8-mode quartic Lyapunov functional V(a, Q) = E^2 + P(a, Q) with degree-4
   Schur-AM-GM tail bounds and Young resolved-tail coupling (eta Q + (4/eta) a^T H(nu) a)
   * (dV/dQ) certified at BOTH endpoints nu_a = 1/210 and nu_b = 1/177 via exact mpmath.iv
   polynomial residual absorption + Weyl/Cholesky + Higham Thm. 3.1; convexity of H(nu)
   and the PSD cone certifies every Re in [177, 210].
"""
import base64
from itertools import combinations_with_replacement
import json
import lzma
import mpmath as mp
import numpy as np
from numpy.polynomial.legendre import leggauss, legval, legder

SCALE = float(1 << 27)
CERT_B85 = """
{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;A+_;7hM1?;Dqd77yHNm)3JHEWP*kir4@W~Efg%*IE&uF8OI{1(p2aW&MvXwImpt{>N{ai
wFTcSt@C|51rtP;KPdMs+5aFx(F58QXj(#YNbt7oC#hh|&EuV!2H7c(RDEiV<TcHw!-ywvU3<F}*aFMTN$ID^$jYSyNgvb?1vqEi
9(8njFlHK`N8(OZ@5Zmn`Rhi!TI+p^d5F9Gnj~T}2&~Fe#x5(F))^$4b!!GEk6%=b*xrk<CZ8zw`>-F}#_O-@fd+D9NUt3Ufv8KR
CG}QDco?RT1JG=;y_Rjcp3e~}@VOv-vPgdQ4kynaXgPcwnhy(f=m?+zf<6{PkX?NKV<z8IRv)C}m^*wA;f+jgbzY3TT+L;xAATXv
I12lOu#y+1fMmIAIUE?D`l?V}%N?dM)MEopszN9-bXtE2-EOrKnKV7-SX~v^E4VIAd%ays*3V`lB^MS=UWbk*Pq117mKizV$r*dm
FBE!&0(8QBZ3huB(EzG*W7&=}TBB~fF&f)%Fo%7Y@4d<OJoT2#8GoR*im3KAKK?ngvNjG2m4N>Eo08klTN4v!5WmWw0{D2sdHQK3
60xBF?pG61y2_G@TNf*i;&SBQYFRz0x6CVxHBIic2|#ANrUt~xqHb{9D<>g5i|CQIj<KsR&G;+5!}znMiwLL4<1|{iG%cu^BWan_
&wFw&v&C{G?q8j{ADp264tcfOxbpPCFD?~MBbBEK<|j{E?=P;%hBCQF4baef6)|7-lm2LYeS((>uTy-cK+?{qkVJu*!rjuf3#$+V
14rj361B&KH7@*=GM>7ee=hP#6o1`a`s~5vv2?~MuX2z=u+JL?9TBL$c@+PDE{sk>4(i}!3NGUyT_=Ax*(|hZ^W4giSm=C5?(Env
sgp6stSw2hpx9W-?C5S#kN?2A{Bqb;-lI`I7p>gvgh^N#!q!BrwU596bk(6%q|H!huFmYKA2BwG{b2R^>Ki^_azh<^Y(b42sIZl#
^%nwmu1bybT&E34C=+&Oos>w7HT|V4>u!2?NB9E}Kvv6|>tPq24-_mC4MCfu;|#GiAn)}>>%U5ual6dYLD~xun=f^q)){zwS09NB
u3aX6zrphoGS1@(@5kY=H3{*t@*CfC0Gzq=)de*L)C|OfR?IxD6B=>J5lWmx0Dhf-8Bl>Bse;T7@@FKc%EidEa6_>A0NYzPh`doM
nyb4Qr>|HqVk9~-LfQN&GoPgvMLtT8o3bOAfb*@<_&KLb*x9J0xS)E|JIwQGL93M9YviO?;sPhExIpbf6zee)8)>sw^ir<D1k)PS
Hv@22-)1g!vxjz#Si8SOQr!a(_3TE1wOo9a=3mLk%hHK>9T>0Z4|)bY)rQUd2MCV10#mEp?2;?ABZl*~?$DW>_I@*w5S=x2(l}Jv
@eUtIsUHvTENw{lLk+cLKc%}7bbt)Zp`8y)3F1i+I(WdcAcDZB?iouboMkh5MMBwAA73}FqyI#esz%N;98;wgNp}#prEUKvrQg1m
U5K5%JgAdp1aa^q!%6)1X9N3lMy{jH7)FYqDzm+GmH@GJlIP#Ym4WdAz|KrO{Ki;DaHnl?Uo;tfLzq>F03-|$f-ZOG2)nA|qJ@2d
0$%i6@#<ll0DW3XUX5U0|2GT9$zhbmZru-|M*w-%yN6GIu+p85L}F;d(Mxl9yTe}c&&;3EQmU@ux9hz|k67%Xpfe?z6e^^-j~GvJ
=$ZDqY*vQ=BON?n-)WTaHnZX!m|qI$v}~%fjal4lu;!Z<&jFdZb~!2X&Rugd*AUCHlO_v6KyT`Ullbff0w|Tx551R1NzzU*;|UXA
d0w*)3IRVR^DVH8EK%`YcTaZ7K|)0`9_4KZPMU}CiooeNvkK}X5HHm_pcT08(m5gQNn)&Fy=r&3o3oHKm0Sgziv?6W{DyKGY5G@!
+6<-wsK-T2t^8~;ZA5DFu+=cDRYs?mL@-gWy6?cB!2=&x&6O~AsM+fQ*y_9d)uhC3%}I6g?CR@H7qM-eBP2;51f)7Qx2gYL1IMXH
toKRVOt_8d+$+?V!D>Z`uc?(of7$!-b1P;2{)L9}pTNEr{`!)YsYt`3_Y~o9PW7m`^meVF{CFvz7&9svm17oRm<J(mT%y$|GK7lY
2fpR+<$6;ShgTgo?FaM_s5w~&4j<JTRgywiHtq=$0=IRY4Pn=1Tg~clbo}HioWZ?31F)CB5*KbQte*i2AA@FDvO?T@83;-ZKS1sP
_xB$2u=ScxndznS!8mP)=A)c$)yus7>&h$gNgg;}!>@GF%3mgZCi1~I9fgaE>>%GQ0emAmfn!N8w+ihY^j2VG2U&7!z*HxwKrETK
WOM1UTvT^3NkDgat<f|!wlRQeb;SR=ZQ4k3S}?xG!-8E~#;Cq>-F5n@N;c*L8_H5Y0D27`86ARcZwY$(omo{>FTcyoodRLz+&fT&
?ITKM(ef-b?g=ctPx+}=898{$Hbgo9o}ChYK_?a<=(t>Fc!QRzd56@sD9xg{?r_wUtDs{mQH@J9eF1a<uNCEwa)RJcZZJB$mzx;@
{6?fc(ksXjIxyurapP7heNn}2gPO^1ciBPe`*VS+zR&X-hrkz<$-Uv@l(WCmgWnE8CwlJ7rLFaT;ejOuZM+|vGVdUGW%0x{n;Zsf
dZ*G7W-+2~_!5Q01`*6lYg}Z9E<Swf#&rB`oc>-`kD1xscCXxAi1cd(zw$9+^9D-(E5hVuhJxc8xJu%USATp9@+txYT4F{57np8L
myLd_Z$NOX-{R`uhSEkP&q|fIe44l!V2DCJo2P{q#0nd4nq)5+gOZbB!I`i3ZoDRiN~OsH34x2#GHh3P;m*0RN@1MPww<lwzi?=s
jmk4IL0vOn^-!PV(K>9-md)mG1_3#{*btpJ<mubHX;`@c!*OdJ26wpX&DhNX7;Pe4T+-~(g;c#I1x6H<vklStm}Q4ym>uKTCzwm$
R`R+AhA8i0%vuD(XVv{cEPdey$2jN=K5PV~IIkufdcy>0N+SqvuNzYyrP?yD?P6jHRsZO+_0Es(l$FIIvL_4-ZNQb8wQFfJpsU5>
UJ9ec*Ze{dvnlQ}#DvbemPPuK3lC?#eTa;(ozW{$=-59I$-kMV3z;%u(Z9O7gayEx@+`0!!G9c*&!h-ec<Cd}K7)qd$R1QdW*U}>
3&Nu_0)>k>yx9I;(10k&n(A}U{I6yO8bX9bjD~>}qI!HjHc9E$1MIPTpbdPwmmrC7#|KJx_Wj2uof<f#w4dOOc@KC#Eh+!7i&`y1
WG>cTA@;cX0`>yXKZtPmXk<fGDxo_U-m^Ppm7}Cbrx+`hmg<0#{5T;FjB=W|dIfYzg`3P40nDVq#kX(mu4fCZpkAawW79WCGl)H>
xiGK1LsmpA_^P@r({|K#qR{ZvrrppnWbHdGuVX}&em*gj>?Y&LAncI$2iB{;i<7S0o6Djd6_eOr298g5)#@>VSt<Er5ecJcWAqhv
&z1}gZ3F>m*`@x{n{ga_Te!<ZE6!8FYy9GdR7Ev7``%}@bU))uwptHfM8x{~7xLW?LfLVjTFynNB^VM(kP&kOj3UOJh%_x?P^KN4
u;tH#Vz&tTd(fKQ=rc8P$+oRWZX1Q9atxyYMSzM3U9)#6v}%g1r@)NJD)mu{I99043)j|DPUBSOIDOGIusPB7URKG!;1t`NF+pYi
rV7Nqs6%J3ei!C#<fY-sZ!0V-?!oVE86ROe@(5GGYUh?b?~6W2$(8|Jg$yTnKyfq9=peun5p5IuH$w0Ec|dlh(&xp0-pXZ{8KXNa
sE|wR**M50;&UZS?iuiSW`N*@2-5Ycx?I0(0ctc{+5#8Moc@R{Wo7}Q0X6jzOCYh5S09DY<=P+im+?G{+C^b)<sf$h9GaoWWC{?^
@IHC$X$`5AW?!ysnA=NPu!c~9SnFQc^REV+^W`7~OsuOlu{n59dt+{7eWRG$OEh46$yhy>2}EH$mUUU>M!@=2y>jQXRR{O>v`?!E
si98YbI`~=Eo(C=7SEc^4zRO7su`U15;b+4_R?Fsx5C4)bOAstt<NvH>jJLbX=my*JuK#)o4kM}SI#uCC`FmPJ-=9)(M*@+wJ~Jz
VvxI_VcQ^O;#yNVh0AmZ%G_{tT29-8UK&suMa<YO<3iZ?JMN`>j-pP(u$gOXJ>V+8)<S}HG1HhaouYKg)scd%AOSzdbsj8k$zKz1
z-_^vkXgHSraxulAZM;D3POI~j~<(HBQy2LwHKb07Fg}K<!0aAzq~l^{)!7xhy|*aoM&s6Lk(g4%Kl{Q1rcDsQmC94PPwj-K`HuI
;IMJO%6+;w>T?^r_z1h71xvLCmmA3023ILoYUUgXQ4%~?ThiP&r_Z}#H%h8{uZneB)A{q~eEd?eg#I#h>?VqHt1Dx_MJ_uVdAZH+
xr|eJyf+_Zfmu9*1DQL|pr$|{GMAa-hycqEwg=yS1P%+`jCGFlppQd?<$`uR`P7sz7lF*GMJns3M~td<t9v8H{x(Z?j^h$Ie-~h<
?*}Nn&zBmK#Zl`6^1pqvmMr&3=Md_1108tRF|=p^2MjZt<4a##<0)0WnECZNM%Wl&ud;4+9YLxNK7=TMP3@=vS{3Brk4Mvv8`=!K
BVL7N3}2Rc74A9=Rn;zSNy3}xr_UmTm+{tRR48njmQL+2fLsq6ZqsNQy~rqJ1wEtR{cXLF_(@9mzN8XVlas*)^;H7-*QA>aq}|t9
>mx8+CHx=F<)N+-EG?G=(&ctnCD0ZF4PCR4(~xfwVf=D1AVkX{|1U|}81Jxv!)zc<Ztwwg!i204r~h)L2vRUQTOs;xD}6Qq-H@Jl
;IhJbYd?n^bDSgN&ZYlSlc%DMqs~FMD|0*cvMqy`cma#EB@*=T`>~<*i!t}Tzmd|&Z-!BC8Phi#oNYTmV-5>-jC=5p0QTQxJWA#k
Q;2F3lRN=`+owuh6X0$)tOi)X;5V{LPlo~i$YoBUrJm4ShSRqTWm+qv?%#A>3Fjo#z!Yd}1ziH-F2Oz8MBb||axBFbwg$f*uKDWf
PKSp(H@B2;`ei;29Q?fbi7I;y%3z*w+8m16<=A>Y#z^^hb?N!iRAq*e@+OJZ6)sJ+&j%nR6ru1;flJj<)QTr3NESZ^dh}*fGJ>c<
aAG~W4r2NfDK`N*Vd2;+PP5kUi=);KNb1&96FP&xb7C%kJued=W3gnD)CD5=EALurjGj$zDi4VaHgBKd4s;Sn9F`w=^FBOZYxu%B
r=u{{)KstxeXZz8y#2F^8d)+1c-xu?N>6VNo4oEM<rpLBoo)>~O%LJc5-F&qk1f)uoxq?8;(v~M=jV8qEfdD>hsn-t)K@R9l|q)l
CVnXx(S*i0+UPoSEXoD%B}hURpt9-;Zb&O*=DqR|W6{XThx#_l$FIjr;b5O%*K=reD1jyKDNGq>Ty%MDAd5@j!~3m#m1H&7v8a+4
gdd1`4%>*euCi>yAQ7KgNL3hL+rCnwJv5)}WRh2Pi6MBljIujnvt=>f^C9wY7W%3AWb8~94Cd;~Rz2cCBv*7uZnuv%KHretrKF+f
AmLev81#?x1GFmjB9$TUE6%sSKoQgbcU}*Ko!1$3S017<>7e*y(AM&oi-p2A9w4f9EHZ>^#3ZJYDZMKrPeXF@UYrFr4=doQNVVh=
A}XzfQZrhThTQXYvFdt!k&f=YoZP}QIBkKd!NfmPbp<m=3=v`?_WdRr`2WY{z!vBsJt>n{7b{nw9ObQ#71LToqa}ySvJQGXKnD(Z
qC{5$X4RA<0M1fx;>bb>VXfrp8i~nitUX4jY*sn&1U>XHjzWgYsw4TT^9(-vf*uSvmlN220+lKySUClLdQkhJbh=5S_y^`XwC(7#
sKd3L$2t*Pbv#t{Q5AO0L!W>^JhFijLJ(+izm%#d<dKDPg<kEfaPkB#w}HLR3F;343i3T*5}Gav!l5Aj6Jj|FLxC7xG^|01fw@C(
;&mzG4&;ZD1O7g^{8g|bxp#h1v3`#q$sF{(XsXT_^j9oZz`!9p<8ki+7#z*xQhVcvVIb3|W*D{F@HdT=zQD~>e^-tBaEJE=ppR>K
8EId!t-8JnGDOtYi=4W`9~^BAm_;C?35}y?J)8QV%FxT<F>G*!VM;{?37LAT&gwO~)FFbb)rQ$BpNpgZDnAKm#u+hcuastv7da&S
0ZmXZ?$iQx?-Z9!OP&XGpg?uAzju*mH0Lf2`VfYV>bisx`WOyNn*Vo(f*l)P3LztDto`-xSLOb-uOWj;ohaLpgOfb<wra+!3v?|4
n1a~(r{~g=%TGSjtmF?76Ra96W=cn*MHk#Eflww=rAK)+!wt(k2Y168RK|rvEx72|JLP^0j2vKjeP@kaKT`a76t-C!qSm*!<NV-|
CtBj2`6r?t8E26h;8m!9pG)_2cX?rT-DQSigXorv%IBU(sv}v#iqWI+U97s=QXy3lE>nMyrffZG4%BcFhobUeNnHJ3DMwl$h#<?P
A!K-x6!=wh$`uK6GL&EcLkE}*7vODVF~G=|J)n=`uL0q(X_;5hZu!-=#?`Y~6ZR4*Cl(aG$L42-E<ASqy+8;l`n$A{xm?R{=A!Wq
hf3#6CbQg`oN0xCVyEnw1r7sZDKH)9A`}-G(#~U~=mmJ|z{JWI%A&sOcPk1NFC54^Dqz|#cVS53vE%i;+=ld5eK*`;<vCa%`=xnE
c~v{pj7YHcJ6ZBZJ|y~kRZ8wT9GM$ZmmST+lx=;t&`6st2tGlVUSjHBX<M-@Da;fOa$t~v6(k1{PfO%P49s)<OMa=`HB}M`I~wnW
_qbJxq_IM1y&JhBT?5PcZzTGOou;vTt2Vue2z+)gdUbd*+|m|FvgNd-)_ud!obFAYR8|d|U2KUBv`Dwi4vo_49$w%=0xk9EPAXoR
4{xRffm;Ixd9#XS?FgU<o_|C(KZ>Amr6r862ttqvx)j5N7plXXL+(nk_is$L#TW^*y-}J3QqA5R9GmE_kngK;-*jwcx!?t2kC>nG
JK=%p{*pcnd)_E?xEUy*Ik!<;4cC*b_HAx({JOkPsNNxq^sU#<OCWiL|5E5t0uY589{Bq)Tua@h*c&K1J=l-;)NZU(c<M>{9`>04
Ht3VqE?06#2Kr;W+%p?30<4CP8Q;Ubo~xjUQ4>5{2jL=q>EUE<5TnS}fdEDpDjQ89dmCx!gc>l;CF_pfjnXwkY8@L6PGoamzq-AA
A1X5Qr0tN&MKFrpWrnbaJ`2$~;H0D(%7mbMHy6h_y~Y)9`CqJ-axk*_zv$HlQ~3jc6@No~nPLCkSom1iAI`|RfO{$tbgl`NlX|;D
Nzu4vkt2{|HJfjepDsfn2eh@QT5L4ZBmcy_m!KMjg}UvLl$sg$|JwwX;tNrIju&4|ERjv(-x)IT5LxNvZaLiNGndwN9y}zXF?uT+
C8aw9yD|SG4S_(B?xT+~UJxNPosXSF*!c9-*DTI{@i@zBqsse@#}+#Rj&YkKENn{sCk2vi<XypQ6duExAFR6Q*L1&|A)&=ZNuw|7
Pt#9ndMVeB3a^syaa+CLMl|k9A(Tm9eGqVG$-lbyO3jJ*@(E*=v0P;_;u^_NBzM7D;>vd;WJ3x4p4P&ydni7Oa#R45-vU82w05#^
Z*mpP)Holuq2wz%0wDJ2m)NMy&v~DnmYyBL_W>9hkNX0*|3a`DKyhFgf5jI<ftB~oB{E+`NLQAgI6Er!*@|8^81d03Gkmik06O;r
&PGNR^ze6Rz#O-LdSQj<P^GBu^J@|`B|Vj`=cuPC!i`x7&d+{>$v!yf7;N^K9WoM4@RS^y6;8(puMJ(gx<1KJUfaox#j|x`*_uHV
rv<N!=!S}ze6#q$IZj~#>;G?H2o~%7yK!cLZ0DwqMTG4wAbL?v$V8S>2u5IaI_`L<lLk3F*r>xVE=YL4A{TOod#{#0Hna3MR@mmI
^MN8Ha!SNIlW7E_b->;;=A2hydmLG-X1w*K`=2A&&ZV@T`+LQ~mO}@=AK$)iwNWmhLi`nlZ_+i&kXIcmm={znT`7B{gTD>}4uHL_
$>g8O?W<)vJnUrfv@;YN4#b%XcXK+ky^8UTNLo9;U0v3QE`6VL8BMX%>xTH2YHEg^sempy;S2Ey89OQm15b2QAL|@rI^ZD0<6Xw!
14oBF+gYoGU1uDpN~mh~sFb3_3chG7d;Qm9;Y(v3B2;=4kcUp_JRxU@*T8$5zx!9WTy1|2>5eP$(RQ5Jry+BxjFoQvV~b8UP@FtZ
hHNU#Ojmtf@vwzyL3Zk7f9Gd;zf-AqF`T<FHgrCuKYtvj38B*1lM&RHgp{b-+KeRRz>8wDZSg1b|3;*Z;8KCH5oZl8W_6Je?D};j
KCg?cBwA0Bddv2F6WmKgq1%?|xBpqXVuFbYT2F;+hM-X}ayt8TU`M{YC~G50U(=d8@jWmWK{M{nfL!aO%S+pRZR7RYgm7|fh8>u3
y6x7}+Qd!N%RVl>*)e*9PoUF`Q6oMWhGw@b(PCrA$+E+^>kS9-_jPYeX-f)1PfLwXEI<msDP2Q^23Pe>Y7YYQv?LRK;0`$SAz3g@
3sJ^t^<Kkpp0m0sbfJH=1-vHN4@2e@cIMLFt3DvPi9SDXgy2-8krIFSIJf8*H8S+W=+(W(mUV@qLdL7E=+zkMsoO4W-jPRJ<t*E;
L`FqXREEp$ak34Sh(RNY$Wi8O=5_1R;F0DgMq!qP3?>4}G%ddB41QG8sQM0i2THyQRaA^jXp-a03S5L6VupmlHH@K`!l_RcaMScd
h+8^SW_glC<w5@Pd2F1+ta}v|L~0_u-o*KaCz6<c2;sDm56K$D<+R9*u>SXx(h}ookM>YWaTmLZ$J%x4mWjK1sqg3mSv#njzQt80
!bOkulJb3|rVqv48xX7=Y1{E#VF1Mx(u{FU36G=kXRHUWv?%UC_>r1P|1Hy|6+P(GXR*!={AVt#1>$}U1lFs8;6?qVnw*?2G-Q96
`W@@cq>irTUvouoBU(a{*MNtPN)3*S`|0HmU${98Jp~UFe~CWjZk^r5QuG@$4d7(hxoN;N=jrm!EEBxWVjjjqvj;5AUMbBGVRHW&
WS39Z@`_AKpS4q)`zxf+mfzG(JU*Ksf^Rr0!UG25*nL)-B|E(0$E1)`$yCLd29RZ_u{s!*+r+{wii@EVOQ-?7)QvN7)BkG;_z&MY
rd~9Ul#v`vchi05%aqi^$1y5jN~b09lG@wF<PK5|+Am~O7U0oyQDA;B`n+DJ%M7VnSlkq~K&c8U0bB;&$Zbef_-zKS;4X{Gjnp;y
Wdc6wE1&5s1PSDMnfz0^V2#6=PMOu5w7cc-@gr|9!~w<jxWBP@=Uyd<tP88#_S-Lb`rjvR;7Bz?@p}=yPm#C}Lb+k#4Djj(wJRnm
1_@eKKyH8dQ|Z@CMp3a*q(-^1CImlPok4~<2?bo%X0GkyG!d(cd=aECi;C@{T?rjl>e~0&NM8JIZs0DAwDkSy*QzOjUX5fZf+}o)
<-HgQyA(v`GH0cRG0W)U68luoWX(g7%Ki@Uw?y;!mTgxv1Gs-S1wh|%I)<?nAjQs(;YI0F#BD5*>Z=mk2zEKLBeeMkR7#4o5Vi8^
*tY$@B<Ti$;qaT{Q672iE5ozM?_(0j>YOlq>%Xa{j6!udP(08uZ*1PMQL?YU?@3NWM;c<{9zamzvmENA*!r;AHi*31omRU(^BQ<b
(|j4Q*=9Yb8Gi#b1Y6U$K5p=qcb)m1MtLH@!R3Dn1T24uPb^&S!{u28EEJ`2yEq^$<Ig;nxy+tyqouCqFtTuRRuU?E(5mGPK_(jR
JAPdbi&0;eRbaO+jJyFW#m!(_QQnZz?#&6Prl4TYutAI?+SZL@p5v`yCuQ<K$XH1nZ@|ZC)Ry8Z%0TAdR|$L*Xepb0tEK%891xoy
d%nR>2hxc5q1?oYPn!l7Tcj_bn{4~6FWDvx^KsnhXwpN3xG5vSgH2-!+cNCk;t%f~?>vne4Y`G0k!iQ#;?}i(|JqB+FzD7^X~~5|
dx)H8Ngss{)|67pXcPd%L}rPx53UDCpcU%{huvJc8}k~Yp!dQH7B>7rwQ<9FRX80K84F1!M~Cida%W<8;yTP#o+%iU0FW7a$&dd;
YyFO{t50Nvd+0w%_I?J|1-w?@0dTnhc^kdR;kOg*!U*89ep6|pe7iY1)C|Dtng!2rG+c^s^KLS0gc&jL0(hnt^42b4<|?mnH^C07
UmF5Pjk+XfvJK-^s7O-Z$%?AYca4FsnKI%J&T5DaqV<gArjrA+-4NSM{L5k5`r|Y=?_R^YZ@OiLyQ9}X0MWMZVIK9;PzLGO3GM;w
@v4idc^+vTzIZfrWkBd9)_9OD#l0+Pv+&Db4yj91UrSrXMw#}Mz*#K`b|2$kxeI_4Ilpy}qOk6~%)2bt5!gMW_t`lqb5JOwhm_$1
>nOlWHk#8-{(>iOs%oh~95q|%ZMVZS8{Uc$I-msI6RWzs5^WRrU?n<J)`Pvtp*>x$yH~{w0nOllWaAJf!UI;O5(2OtLgF|E_s4?(
{2=a`=h?Kzl$K}B(j<g@_%(pyPu;f;D193z#a+wgHwpESX7KSQP5T}fD%s(c*4gWi)TZ;=`_TY;m@(L00F9ck&0Y6<29ot~{~}=T
JV0*uoHjiaD;UvGams22EisKUkLr-pY)DA-H7ZbP2F2*$G|=74k&p=(TyIAxpGd*PU^AbJIr5o6Bh!u+6vfxB#;h~x%A@fuV4|=m
fc0M@5Ct=|hX10Yk))=0e|{B}Qv~`gmZG=ryG<^$0YX#5!uNIJ?04s)m=0mAxzxIiSR~e+;OFB4!mBDt=QYrVnP!75&A0EN((3<J
ZbWX5tgN0a&dBQ8Eug7>-g5X>c{8HNmg;SU9g(B(iQH)Ql=1!<r1|(9rEaWj+>>A8z3Bsf%jpiXeP_GZjlDIN*VzK|l2~+DE-Cl*
-7^RZpuj-Sta?>pJyk|-XdlYU`t+?b>hRADnO&#8eG80bVi$fArI78GOgKD=4@{5cwwS+a^DjF0Wt{cNaQtL>sXjnOnel70t6KEJ
yGLc9?#3A6koY;qC4b1BcPz!>nNP_xmzWq%qbE9W>IfdV(dw6Qen5Z+d5;1SZ)bYpB#D<tuWwMSwiC1u=Z{a%`LjGENQ_k&k(K;a
a7;=#nQYbrrsfyaBA=j`3~MW?3X+~5Xw0GcC77+&Thll-W!@+43(sMe6X$EJhftj<zT^EL!EzNBT&2e*;bFTya3*DX+uPpeAVWBz
ig0i8cReY{zJ`<MqF{b3mfiXZl|d$?I{mQL0ouLKOnPsWV^KdumhVOuoDxLPkaNy&V-FzA6R6QaECrS4)MFW7N*R;c!DkMOb>XL+
8Rft}e>kp;L28K6j8msiOplICI_)HLfw082BcEi~mz}~retHTdhj8QFKC^f?lr$0{<ru#XgbPfD_XviR7>M{?-US?TX(!kwhy(a1
Bv`;lyL{)yG-%iKviwT|n+|_S=pW=SYFxhY7Q@wwRV*CEbsd3!aa6Q=5{)H<xdaL1n3<rU&o0e-a0b5D&!%Xyf|nLgofvwZKO)rc
(W3Mn0kfa9;M|8|jE=z_7KJh<vvv-FU#@Ljh3yu0=-7iH3$>4FTQiG#4r9y^9cm%g$-)2tRcS!{ZG#Ka00FZ`+SLI7h=&MMvBYQl
0ssI200dcD
"""


def decode_cert():
    raw = lzma.decompress(base64.b85decode("".join(CERT_B85.split())))
    nl = raw.index(b"\n")
    meta = json.loads(raw[:nl].decode("ascii"))
    data = memoryview(raw)[nl + 1:]
    pos = 0
    out = {}
    for name, kind, shape, nbytes in meta:
        chunk = data[pos:pos + nbytes]
        pos += nbytes
        if kind == "c16":
            half = nbytes // 2
            re = np.frombuffer(chunk[:half], dtype="<f8").reshape(shape).copy()
            im = np.frombuffer(chunk[half:], dtype="<f8").reshape(shape).copy()
            out[name] = re + 1j * im
        elif kind == "sym_i4":
            n = shape[0]
            vals = np.frombuffer(chunk, dtype="<i4").astype(np.float64) / SCALE
            mat = np.zeros((n, n), dtype=np.float64)
            iu = np.triu_indices(n)
            mat[iu] = vals
            mat[(iu[1], iu[0])] = vals
            out[name] = mat
        elif kind == "i4":
            out[name] = np.frombuffer(chunk, dtype="<i4").astype(np.float64).reshape(shape).copy() / SCALE
        else:
            raise ValueError(kind)
    assert pos == len(data)
    return out


# ==============================================================================
# Exact 35-digit mpmath.iv polynomial & trig-polynomial integration engine
# ==============================================================================
def build_legendre_power_polys(N_max):
    """Exact power-basis coefficients of Legendre polynomials P_0 .. P_{N_max-1} in mpmath.iv."""
    P = []
    for n in range(N_max):
        if n == 0:
            pc = [mp.iv.mpf(1)]
        elif n == 1:
            pc = [mp.iv.mpf(0), mp.iv.mpf(1)]
        else:
            p2, p1 = P[n - 2], P[n - 1]
            pc = [mp.iv.mpf(0)] * (n + 1)
            for j in range(n):
                pc[j + 1] += (2 * n - 1) * p1[j] / n
            for j in range(n - 1):
                pc[j] -= (n - 1) * p2[j] / n
        P.append(pc)
    return P


def poly_mul_iv(a, b):
    out = [mp.iv.mpf(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai.a == 0 and ai.b == 0:
            continue
        for j, bj in enumerate(b):
            if bj.a == 0 and bj.b == 0:
                continue
            out[i + j] += ai * bj
    return out


def poly_diff_iv(a):
    return [j * a[j] for j in range(1, len(a))] or [mp.iv.mpf(0)]


def poly_add_iv(a, b, scale=None):
    n = max(len(a), len(b))
    out = [mp.iv.mpf(0)] * n
    for i in range(len(a)):
        out[i] += a[i]
    for i in range(len(b)):
        out[i] += b[i] if scale is None else scale * b[i]
    return out


def build_trig_moment_tables(max_deg=84):
    """
    Rigorous mpmath.iv tables for:
        I_c[m][r] = (1/2) * int_{-1}^1 z^r cos(m * pi * z / 2) dz
        I_s[m][r] = (1/2) * int_{-1}^1 z^r sin(m * pi * z / 2) dz
    for m in 0..8 and r in 0..max_deg, using exact Taylor series (50 terms) +
    exact Lagrange remainder interval (width < 1e-48).
    """
    pi_iv = mp.iv.pi
    I_c = {}
    I_s = {}
    # m = 0: exact rational moments
    I_c[0] = [mp.iv.mpf(1) / (r + 1) if r % 2 == 0 else mp.iv.mpf(0) for r in range(max_deg + 1)]
    I_s[0] = [mp.iv.mpf(0) for _ in range(max_deg + 1)]

    N_terms = 50  # (4*pi)^100 / 100! < 1e-48
    fact = [mp.iv.mpf(1)]
    for k in range(1, 2 * N_terms + 4):
        fact.append(fact[-1] * k)

    for m_freq in range(1, 9):
        w = m_freq * pi_iv / 2
        w_pows = [mp.iv.mpf(1)]
        for k in range(1, 2 * N_terms + 2):
            w_pows.append(w_pows[-1] * w)
        rem_c_mag = (w_pows[2 * N_terms] / fact[2 * N_terms]).b
        rem_s_mag = (w_pows[2 * N_terms + 1] / fact[2 * N_terms + 1]).b
        rem_c = mp.iv.mpf([-rem_c_mag, rem_c_mag])
        rem_s = mp.iv.mpf([-rem_s_mag, rem_s_mag])

        ic_row = []
        is_row = []
        for r in range(max_deg + 1):
            if r % 2 == 0:
                acc = mp.iv.mpf(0)
                for n in range(N_terms):
                    term = w_pows[2 * n] / (fact[2 * n] * (r + 2 * n + 1))
                    acc = acc + term if n % 2 == 0 else acc - term
                ic_row.append(acc + rem_c / (r + 1))
                is_row.append(mp.iv.mpf(0))
            else:
                acc = mp.iv.mpf(0)
                for n in range(N_terms):
                    term = w_pows[2 * n + 1] / (fact[2 * n + 1] * (r + 2 * n + 2))
                    acc = acc + term if n % 2 == 0 else acc - term
                ic_row.append(mp.iv.mpf(0))
                is_row.append(acc + rem_s / (r + 1))
        I_c[m_freq] = ic_row
        I_s[m_freq] = is_row
    return I_c, I_s


# Complex interval helpers: represented as (re_iv, im_iv) tuples
def c_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def c_sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def c_mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def c_conj(a):
    return (a[0], -a[1])


def c_scale(s_iv, a):
    return (s_iv * a[0], s_iv * a[1])


def cpoly_add(p, q, scale_c=None):
    n = max(len(p), len(q))
    zero = (mp.iv.mpf(0), mp.iv.mpf(0))
    out = [zero] * n
    for i, v in enumerate(p):
        out[i] = c_add(out[i], v)
    for i, v in enumerate(q):
        out[i] = c_add(out[i], v if scale_c is None else c_mul(scale_c, v))
    return out


def cpoly_mul(p, q):
    zero = (mp.iv.mpf(0), mp.iv.mpf(0))
    out = [zero] * (len(p) + len(q) - 1)
    for i, pi in enumerate(p):
        if pi[0].a == 0 and pi[0].b == 0 and pi[1].a == 0 and pi[1].b == 0:
            continue
        for j, qj in enumerate(q):
            if qj[0].a == 0 and qj[0].b == 0 and qj[1].a == 0 and qj[1].b == 0:
                continue
            out[i + j] = c_add(out[i + j], c_mul(pi, qj))
    return out


def cpoly_conj(p):
    return [c_conj(v) for v in p]


def cpoly_scale_c(p, s_c):
    return [c_mul(s_c, v) for v in p]


def cpoly_shift_z(p):
    """Multiply polynomial by y = (1/2) * z."""
    half = mp.iv.mpf("0.5")
    return [(mp.iv.mpf(0), mp.iv.mpf(0))] + [(half * v[0], half * v[1]) for v in p]


# Trig-polynomial: dict mapping (kind, m_freq) -> cpoly, where kind in ('c', 's'), m_freq in 0..4
def tp_add(a, b, scale_c=None):
    out = {k: list(v) for k, v in a.items()}
    for k, v in b.items():
        sv = v if scale_c is None else cpoly_scale_c(v, scale_c)
        if k in out:
            out[k] = cpoly_add(out[k], sv)
        else:
            out[k] = sv
    return out


def tp_conj(a):
    return {k: cpoly_conj(v) for k, v in a.items()}


def tp_scale_c(a, s_c):
    return {k: cpoly_scale_c(v, s_c) for k, v in a.items()}


def tp_mul_y(a):
    return {k: cpoly_shift_z(v) for k, v in a.items()}


def tp_mul(a, b):
    """Exact product of two trig-polynomials using angle-sum identities."""
    half = (mp.iv.mpf("0.5"), mp.iv.mpf(0))
    neg_half = (mp.iv.mpf("-0.5"), mp.iv.mpf(0))
    out = {}

    def add_term(kind, mf, poly, fac):
        if mf < 0:
            mf = -mf
            if kind == "s":
                fac = (-fac[0], -fac[1])
        if kind == "s" and mf == 0:
            return
        sp = cpoly_scale_c(poly, fac)
        key = (kind, mf)
        if key in out:
            out[key] = cpoly_add(out[key], sp)
        else:
            out[key] = sp

    for (k1, m1), p1 in a.items():
        for (k2, m2), p2 in b.items():
            prod = cpoly_mul(p1, p2)
            if k1 == "c" and k2 == "c":
                if m1 == 0:
                    add_term("c", m2, prod, (mp.iv.mpf(1), mp.iv.mpf(0)))
                elif m2 == 0:
                    add_term("c", m1, prod, (mp.iv.mpf(1), mp.iv.mpf(0)))
                else:
                    add_term("c", m1 - m2, prod, half)
                    add_term("c", m1 + m2, prod, half)
            elif k1 == "s" and k2 == "s":
                add_term("c", m1 - m2, prod, half)
                add_term("c", m1 + m2, prod, neg_half)
            elif k1 == "s" and k2 == "c":
                if m2 == 0:
                    add_term("s", m1, prod, (mp.iv.mpf(1), mp.iv.mpf(0)))
                else:
                    add_term("s", m1 + m2, prod, half)
                    add_term("s", m1 - m2, prod, half)
            else:  # c * s
                if m1 == 0:
                    add_term("s", m2, prod, (mp.iv.mpf(1), mp.iv.mpf(0)))
                else:
                    add_term("s", m2 + m1, prod, half)
                    add_term("s", m2 - m1, prod, half)
    return out


def tp_integrate_re(a, I_c, I_s):
    """Real part of int_{-1/2}^{1/2} a(y) dy in mpmath.iv."""
    acc = mp.iv.mpf(0)
    for (kind, mf), poly in a.items():
        tab = I_c[mf] if kind == "c" else I_s[mf]
        for r, coeff in enumerate(poly):
            if coeff[0].a == 0 and coeff[0].b == 0:
                continue
            acc += coeff[0] * tab[r]
    return acc


def inner_fields_iv(f1, f2, g1, g2, L_iv, I_c, I_s):
    """Exact L^2(Omega) real inner product of two Fourier-mode trig-polynomial vector fields."""
    tot = mp.iv.mpf(0)
    for k in f1:
        if k in g1:
            t1 = tp_mul(f1[k], tp_conj(g1[k]))
            tot += tp_integrate_re(t1, I_c, I_s)
    for k in f2:
        if k in g2:
            t2 = tp_mul(f2[k], tp_conj(g2[k]))
            tot += tp_integrate_re(t2, I_c, I_s)
    return L_iv * tot


# ==============================================================================
# Rigorous Pure-mpmath.iv Cholesky Residual + Weyl Hermitian PD Certification
# ==============================================================================
def certify_hermitian_pd_iv(A_iv_mid, A_iv_rad_frob, name):
    """
    Certify every Hermitian matrix A with ||A - A_iv_mid||_F <= A_iv_rad_frob
    is strictly positive definite using NumPy Cholesky strictly as an untrusted
    oracle (L, s), then verifying R = A_mid - s*I - L L^* and ||R||_inf + rad < s
    entirely inside 35-digit outward-rounded mpmath.iv (zero float64 error bounds).
    """
    n = A_iv_mid.shape[0]
    A = 0.5 * (A_iv_mid + A_iv_mid.conj().T)
    evals = np.linalg.eigvalsh(A)
    min_ev = float(evals[0])
    assert min_ev > 0.0, f"{name}: min_ev={min_ev:.3e} <= 0"
    s = 0.45 * min_ev
    B = A - s * np.eye(n, dtype=A.dtype)
    L = np.linalg.cholesky(B)

    s_iv = mp.iv.mpf(s)
    rad_iv = A_iv_rad_frob if isinstance(A_iv_rad_frob, mp.iv.mpf) else mp.iv.mpf(A_iv_rad_frob)
    is_cplx = np.iscomplexobj(A)

    if is_cplx:
        Lr = [[mp.iv.mpf(float(L[i, j].real)) for j in range(i + 1)] for i in range(n)]
        Li = [[mp.iv.mpf(float(L[i, j].imag)) for j in range(i + 1)] for i in range(n)]
        Ar = [[mp.iv.mpf(0.5) * (mp.iv.mpf(float(A_iv_mid[i, j].real)) + mp.iv.mpf(float(A_iv_mid[j, i].real))) for j in range(n)] for i in range(n)]
        Ai = [[mp.iv.mpf(0.5) * (mp.iv.mpf(float(A_iv_mid[i, j].imag)) - mp.iv.mpf(float(A_iv_mid[j, i].imag))) for j in range(n)] for i in range(n)]
        normR_inf = mp.iv.mpf(0)
        for i in range(n):
            row_sum = mp.iv.mpf(0)
            for j in range(n):
                kmax = min(i, j) + 1
                pr = mp.iv.mpf(0)
                pi_ = mp.iv.mpf(0)
                for k in range(kmax):
                    pr += Lr[i][k] * Lr[j][k] + Li[i][k] * Li[j][k]
                    pi_ += Li[i][k] * Lr[j][k] - Lr[i][k] * Li[j][k]
                rr = Ar[i][j] - (s_iv if i == j else mp.iv.mpf(0)) - pr
                ri = Ai[i][j] - pi_
                row_sum += mp.iv.sqrt(rr * rr + ri * ri)
            if row_sum.b > normR_inf.b:
                normR_inf = row_sum.b
    else:
        L_iv = [[mp.iv.mpf(float(L[i, j])) for j in range(i + 1)] for i in range(n)]
        A_iv = [[mp.iv.mpf(0.5) * (mp.iv.mpf(float(A_iv_mid[i, j])) + mp.iv.mpf(float(A_iv_mid[j, i]))) for j in range(n)] for i in range(n)]
        normR_inf = mp.iv.mpf(0)
        for i in range(n):
            row_sum = mp.iv.mpf(0)
            for j in range(n):
                kmax = min(i, j) + 1
                p = mp.iv.mpf(0)
                for k in range(kmax):
                    p += L_iv[i][k] * L_iv[j][k]
                r_ij = A_iv[i][j] - (s_iv if i == j else mp.iv.mpf(0)) - p
                row_sum += abs(r_ij)
            if row_sum.b > normR_inf.b:
                normR_inf = row_sum.b

    total_err = normR_inf + rad_iv
    assert total_err.b < s_iv.a, f"{name}: shift s={s_iv} <= total_err={total_err} (normR_inf={normR_inf}, rad={rad_iv})"
    return float((s_iv - total_err).a)


def iv_matrix_mid_and_frob_rad(M_iv, is_complex=False):
    """Convert list-of-lists of mpmath.iv (or complex (re, im) tuples) to (mid_np, mp.iv upper_frob_rad)."""
    n = len(M_iv)
    if is_complex:
        mid = np.zeros((n, n), dtype=np.complex128)
        rad_sq = mp.iv.mpf(0)
        for i in range(n):
            for j in range(n):
                re_iv, im_iv = M_iv[i][j]
                rm = float(re_iv.mid)
                im = float(im_iv.mid)
                mid[i, j] = rm + 1j * im
                rm_iv = mp.iv.mpf(rm)
                im_iv_pt = mp.iv.mpf(im)
                dr = max(abs(re_iv.a - rm_iv).b, abs(re_iv.b - rm_iv).b)
                di = max(abs(im_iv.a - im_iv_pt).b, abs(im_iv.b - im_iv_pt).b)
                rad_sq += dr * dr + di * di
        return mid, mp.iv.sqrt(rad_sq).b
    else:
        mid = np.zeros((n, n), dtype=np.float64)
        rad_sq = mp.iv.mpf(0)
        for i in range(n):
            for j in range(n):
                v = M_iv[i][j]
                vm = float(v.mid)
                mid[i, j] = vm
                vm_iv = mp.iv.mpf(vm)
                dv = max(abs(v.a - vm_iv).b, abs(v.b - vm_iv).b)
                rad_sq += dv * dv
        return mid, mp.iv.sqrt(rad_sq).b


def weyl_upper_bound_sym_iv(M_iv):
    """
    Given symmetric mpmath.iv matrix M_iv, return (M_mid, delta_iv) such that
    M_mid + delta_iv * I >= M for EVERY M in M_iv, rigorously by Weyl's inequality.
    """
    n = len(M_iv)
    mid = np.zeros((n, n), dtype=np.float64)
    rad_sq = mp.iv.mpf(0)
    for i in range(n):
        for j in range(n):
            v = M_iv[i][j]
            vm = float(v.mid)
            mid[i, j] = vm
            vm_iv = mp.iv.mpf(vm)
            dv = max(abs(v.a - vm_iv).b, abs(v.b - vm_iv).b)
            rad_sq += dv * dv
    rad_ub = mp.iv.sqrt(rad_sq).b
    # Build exact mpmath.iv matrix M_ub = mid + rad_ub * I
    M_ub = [[mp.iv.mpf(float(mid[i, j])) + (mp.iv.mpf(rad_ub) if i == j else mp.iv.mpf(0))
             for j in range(n)] for i in range(n)]
    return M_ub


# ==============================================================================
# Exact mpmath.iv Infinite-Dimensional PDE Tail Certification on H^2_0(-1/2, 1/2)
# ==============================================================================
def certify_pde_tail_iv(Re, kappa_iv, res_vecs_iv_by_k, mu_by_k, P_leg, N=48, N_leg_mode=16):
    """
    Certify Gamma(v; 1/Re) <= kappa * ||v||^2 for ALL divergence-free no-slip
    v orthogonal to resolved modes across ALL streamwise wavenumbers k in Z,
    with ALL Legendre inner products and mode overlaps computed in 35-digit mpmath.iv.
    """
    L_iv = mp.iv.mpf(1659) / mp.iv.mpf(1000)
    pi_iv = mp.iv.pi
    alpha1_iv = 2 * pi_iv / L_iv
    nu_iv = mp.iv.mpf(1) / mp.iv.mpf(Re)

    # 1. k = 0: exact Dirichlet eigenfunctions
    n0 = len(res_vecs_iv_by_k.get(0, []))
    lam0_iv = -((n0 + 1) * pi_iv) ** 2 * nu_iv
    assert lam0_iv.b <= kappa_iv.a, f"k=0 failed at Re={Re}: {lam0_iv} > {kappa_iv}"

    # 2. |k| >= 4: elementary Poincare + Cauchy-Schwarz
    lam4_iv = -nu_iv * (16 * alpha1_iv ** 2 + pi_iv ** 2) + mp.iv.mpf("0.5")
    assert lam4_iv.b <= kappa_iv.a, f"|k|>=4 failed at Re={Re}: {lam4_iv} > {kappa_iv}"

    # 3. k = 1, 2, 3: exact Legendre-basis band matrices in mpmath.iv!
    # Basis: f_n''(y) = sqrt(2n+1) P_n(z), z = 2y in [-1, 1], n = 2..N-1 (nb = N - 2).
    # Orthonormal norm: (1/2) int_{-1}^1 P_m(z) P_n(z) dz = delta_{mn} / (2n+1).
    # Exact Legendre antiderivatives:
    #   F1_n(z) = f_n'(y) = (P_{n+1} - P_{n-1}) / (2 sqrt(2n+1))
    #   F0_n(z) = f_n(y)  = [(P_{n+2} - P_n)/(2n+3) - (P_n - P_{n-2})/(2n-1)] / (4 sqrt(2n+1))
    nb = N - 2
    # Express F1_idx and F0_idx as sparse dicts {deg: coeff_iv} in Legendre basis P_deg!
    F1_leg = []
    F0_leg = []
    for n in range(2, N):
        s = mp.iv.sqrt(2 * n + 1)
        F1_leg.append({n + 1: 1 / (2 * s), n - 1: -1 / (2 * s)})
        c_p2 = 1 / (4 * s * (2 * n + 3))
        c_m2 = 1 / (4 * s * (2 * n - 1))
        c_0 = -(c_p2 + c_m2)
        F0_leg.append({n + 2: c_p2, n: c_0, n - 2: c_m2})

    def leg_inner(d1, d2):
        acc = mp.iv.mpf(0)
        for deg, c1 in d1.items():
            if deg in d2:
                acc += c1 * d2[deg] / (2 * deg + 1)
        return acc

    M0 = [[leg_inner(F0_leg[i], F0_leg[j]) for j in range(nb)] for i in range(nb)]
    M1 = [[leg_inner(F1_leg[i], F1_leg[j]) for j in range(nb)] for i in range(nb)]
    C10 = [[leg_inner(F1_leg[i], F0_leg[j]) for j in range(nb)] for i in range(nb)]

    # Express resolved polynomial basis Phi_m(z) = (1-z^2)^2 P_m(z) and D1_m(z) = 2 d/dz Phi_m(z)
    # in the Legendre basis P_0 .. P_{N_leg_mode+3} via exact inner product with P_deg!
    w_poly = [mp.iv.mpf(1), mp.iv.mpf(0), mp.iv.mpf(-2), mp.iv.mpf(0), mp.iv.mpf(1)]
    Phi_pow = [poly_mul_iv(w_poly, P_leg[m_i]) for m_i in range(N_leg_mode)]
    D1_pow = [[2 * c for c in poly_diff_iv(Phi_pow[m_i])] for m_i in range(N_leg_mode)]
    max_mode_deg = N_leg_mode + 4

    def poly_leg_coeffs(p_pow):
        """Expand power-basis polynomial in Legendre basis P_0..P_{deg} via exact rational moments."""
        res = {}
        deg_p = len(p_pow) - 1
        for d in range(deg_p + 1):
            prod = poly_mul_iv(p_pow, P_leg[d])
            val = mp.iv.mpf(0)
            for r in range(0, len(prod), 2):
                val += prod[r] / (r + 1)
            c_d = (2 * d + 1) * val
            if not (c_d.a == 0 and c_d.b == 0):
                res[d] = c_d
        return res

    Phi_leg = [poly_leg_coeffs(Phi_pow[m_i]) for m_i in range(N_leg_mode)]
    D1_leg = [poly_leg_coeffs(D1_pow[m_i]) for m_i in range(N_leg_mode)]

    # Exact Legendre tail bounds in mpmath.iv
    N_iv = mp.iv.mpf(N)
    g1_iv = (
        1 / (2 * mp.iv.sqrt((2 * N_iv + 1) * (2 * N_iv + 3)))
        + 1 / (2 * mp.iv.sqrt((2 * N_iv - 1) * (2 * N_iv + 1)))
    )
    g0_iv = (
        1 / (4 * mp.iv.sqrt(2 * N_iv + 1) * (2 * N_iv + 3) * mp.iv.sqrt(2 * N_iv + 5))
        + (1 / (2 * N_iv + 3) + 1 / (2 * N_iv - 1)) / (4 * (2 * N_iv + 1))
        + 1 / (4 * mp.iv.sqrt(2 * N_iv + 1) * (2 * N_iv - 1) * mp.iv.sqrt(2 * N_iv - 3))
    )

    for k in (1, 2, 3):
        a_iv = k * alpha1_iv
        a2_iv = a_iv ** 2
        a4_iv = a2_iv ** 2
        c1_iv = 2 * nu_iv * a2_iv + kappa_iv
        c0_iv = nu_iv * a4_iv + kappa_iv * a2_iv

        # Lower bound on tail dissipation tau_perp in mpmath.iv
        neg_c1 = mp.iv.mpf(max(mp.mpf(0), (-c1_iv).b))
        neg_c0 = mp.iv.mpf(max(mp.mpf(0), (-c0_iv).b))
        tau_iv = nu_iv - neg_c1 * (g1_iv ** 2) - neg_c0 * (g0_iv ** 2) - a_iv * g1_iv * g0_iv
        assert tau_iv.a > 0, f"tau_perp <= 0 at Re={Re}, k={k}"
        tau_lo = mp.iv.mpf(tau_iv.a)

        pen1_iv = (3 / tau_lo) * ((c1_iv ** 2) * (g1_iv ** 2) + mp.iv.mpf("0.5") * a2_iv * (g0_iv ** 2))
        pen0_iv = (3 / tau_lo) * ((c0_iv ** 2) * (g0_iv ** 2) + mp.iv.mpf("0.5") * a2_iv * (g1_iv ** 2))

        # Assemble complex Hermitian matrix Q_eff in mpmath.iv
        zero_c = (mp.iv.mpf(0), mp.iv.mpf(0))
        Q_iv = [[zero_c for _ in range(nb)] for _ in range(nb)]
        for i in range(nb):
            for j in range(nb):
                re_v = (nu_iv if i == j else mp.iv.mpf(0)) + c1_iv * M1[i][j] + c0_iv * M0[i][j]
                if i >= nb - 4 and j >= nb - 4:
                    re_v -= pen1_iv * M1[i][j] + pen0_iv * M0[i][j]
                # -i * a * C10[i][j] has imaginary part -a * C10[i][j]
                # Make explicitly Hermitian: (1/2)(-i a C10 + i a C10^T) = (-i a / 2)(C10 - C10^T)
                # Note: C10 is skew-symmetric since int F1_i F0_j = -int F0_i F1_j (by IBP, zero BCs)!
                im_v = -a_iv * mp.iv.mpf("0.5") * (C10[i][j] - C10[j][i])
                Q_iv[i][j] = (re_v, im_v)

        mu_iv = mp.iv.mpf(mu_by_k.get(k, 0.0))
        for v_iv in res_vecs_iv_by_k.get(k, []):
            # Overlap vector ov[i] = <F1_i, D1 v> + a^2 <F0_i, Phi v> in mpmath.iv
            ov = []
            for i in range(nb):
                acc_re = mp.iv.mpf(0)
                acc_im = mp.iv.mpf(0)
                for m_i in range(N_leg_mode):
                    ip = leg_inner(F1_leg[i], D1_leg[m_i]) + a2_iv * leg_inner(F0_leg[i], Phi_leg[m_i])
                    if ip.a == 0 and ip.b == 0:
                        continue
                    acc_re += ip * v_iv[m_i][0]
                    acc_im += ip * v_iv[m_i][1]
                ov.append((acc_re, acc_im))
            for i in range(nb):
                for j in range(nb):
                    prod = c_mul(ov[i], c_conj(ov[j]))
                    Q_iv[i][j] = c_add(Q_iv[i][j], c_scale(mu_iv, prod))

        Q_mid, Q_rad = iv_matrix_mid_and_frob_rad(Q_iv, is_complex=True)
        certify_hermitian_pd_iv(Q_mid, Q_rad, f"PDE_tail_Re{Re}_k{k}")


# ==============================================================================
# Rigorous 35-digit mpmath.iv upper bound on C_i = sup_{x,y} rho(D_i(x,y))
# ==============================================================================
def certify_C_vec_iv(modes_poly_iv, P_leg):
    L_iv = mp.iv.mpf(1659) / mp.iv.mpf(1000)
    pi_iv = mp.iv.pi
    alpha1_iv = 2 * pi_iv / L_iv
    N_leg = 16

    def eval_poly_iv(coeffs, z_iv):
        acc = mp.iv.mpf(0)
        for c in reversed(coeffs):
            acc = acc * z_iv + c
        return acc

    def eval_poly_centered(coeffs, dcoeffs, z_mid, dz_iv, z_iv):
        return eval_poly_iv(coeffs, z_mid) + dz_iv * eval_poly_iv(dcoeffs, z_iv)

    C_ub = []
    C_ub.append(mp.iv.mpf((pi_iv / mp.iv.sqrt(2 * L_iv)).b))
    C_ub.append(mp.iv.mpf((2 * pi_iv / mp.iv.sqrt(2 * L_iv)).b))

    w_poly = [mp.iv.mpf(1), mp.iv.mpf(0), mp.iv.mpf(-2), mp.iv.mpf(0), mp.iv.mpf(1)]
    n_sub = 512
    scale_iv = 1 / mp.iv.sqrt(2 * L_iv)
    for k, v_iv in modes_poly_iv:
        ak_iv = k * alpha1_iv
        psi_r = [mp.iv.mpf(0)] * (N_leg + 4)
        psi_i = [mp.iv.mpf(0)] * (N_leg + 4)
        for n in range(N_leg):
            phi_n = poly_mul_iv(w_poly, P_leg[n])
            vr, vi = v_iv[n]
            for j, cj in enumerate(phi_n):
                psi_r[j] += vr * cj
                psi_i[j] += vi * cj
        d1_r = [2 * c for c in poly_diff_iv(psi_r)]
        d1_i = [2 * c for c in poly_diff_iv(psi_i)]
        d2_r = [2 * c for c in poly_diff_iv(d1_r)]
        d2_i = [2 * c for c in poly_diff_iv(d1_i)]
        sr = [d2_r[j] + (ak_iv ** 2) * psi_r[j] if j < len(d2_r) else (ak_iv ** 2) * psi_r[j] for j in range(len(psi_r))]
        si = [d2_i[j] + (ak_iv ** 2) * psi_i[j] if j < len(d2_i) else (ak_iv ** 2) * psi_i[j] for j in range(len(psi_i))]
        dd1_r = poly_diff_iv(d1_r); dd1_i = poly_diff_iv(d1_i)
        dsr = poly_diff_iv(sr); dsi = poly_diff_iv(si)

        max_val = mp.mpf(0)
        for s_idx in range(n_sub):
            a_pt = -1 + mp.mpf(2 * s_idx) / n_sub
            b_pt = -1 + mp.mpf(2 * (s_idx + 1)) / n_sub
            z_iv = mp.iv.mpf([a_pt, b_pt])
            z_mid = mp.iv.mpf((a_pt + b_pt) / 2)
            dz_iv = z_iv - z_mid
            v_d1r = eval_poly_centered(d1_r, dd1_r, z_mid, dz_iv, z_iv)
            v_d1i = eval_poly_centered(d1_i, dd1_i, z_mid, dz_iv, z_iv)
            v_sr = eval_poly_centered(sr, dsr, z_mid, dz_iv, z_iv)
            v_si = eval_poly_centered(si, dsi, z_mid, dz_iv, z_iv)
            t1_sq = (2 * ak_iv * scale_iv) ** 2 * (v_d1r ** 2 + v_d1i ** 2)
            t2_sq = (scale_iv ** 2) * (v_sr ** 2 + v_si ** 2)
            rad = mp.iv.sqrt(t1_sq + t2_sq)
            if rad.b > max_val:
                max_val = rad.b
        ub_iv = mp.iv.mpf(max_val)
        C_ub.append(ub_iv)
        C_ub.append(ub_iv)
    return C_ub


def main():
    mp.iv.dps = 35
    cert = decode_cert()

    L_iv = mp.iv.mpf(1659) / mp.iv.mpf(1000)
    pi_iv = mp.iv.pi
    alpha1_iv = 2 * pi_iv / L_iv
    nu_a_iv = mp.iv.mpf(1) / mp.iv.mpf(210)
    nu_b_iv = mp.iv.mpf(1) / mp.iv.mpf(177)
    eps_iv = mp.iv.mpf(1) / mp.iv.mpf(100000)  # 1e-5
    N_leg = 16
    N_p = N_leg + 8

    kappa_iv = mp.iv.mpf(float(cert["kappa"][0]))
    eta_iv = mp.iv.mpf(float(cert["eta"][0]))
    assert kappa_iv.b < 0 and eta_iv.a > 0

    P_leg = build_legendre_power_polys(max(N_leg, N_p) + 2)
    I_c, I_s = build_trig_moment_tables(max_deg=84)

    # Exact polynomial basis Phi_n(z) = (1-z^2)^2 P_n(z) and derivatives in mpmath.iv
    w_poly = [mp.iv.mpf(1), mp.iv.mpf(0), mp.iv.mpf(-2), mp.iv.mpf(0), mp.iv.mpf(1)]
    Phi_pow = [poly_mul_iv(w_poly, P_leg[n]) for n in range(N_leg)]
    D1_pow = [[2 * c for c in poly_diff_iv(Phi_pow[n])] for n in range(N_leg)]
    D2_pow = [[2 * c for c in poly_diff_iv(D1_pow[n])] for n in range(N_leg)]
    D3_pow = [[2 * c for c in poly_diff_iv(D2_pow[n])] for n in range(N_leg)]

    def poly_inner_iv(p, q):
        prod = poly_mul_iv(p, q)
        acc = mp.iv.mpf(0)
        for r in range(0, len(prod), 2):
            acc += prod[r] / (r + 1)
        return acc

    # Exact mpmath.iv Gram-Schmidt orthonormalization of polynomial streamfunction seeds!
    B_iv_by_k = {}
    for k in (1, 2):
        ak2 = (k * alpha1_iv) ** 2
        B_iv_by_k[k] = [
            [poly_inner_iv(D1_pow[r], D1_pow[c]) + ak2 * poly_inner_iv(Phi_pow[r], Phi_pow[c])
             for c in range(N_leg)]
            for r in range(N_leg)
        ]

    def b_inner_iv(k, u, v):
        B = B_iv_by_k[k]
        acc_re = mp.iv.mpf(0)
        acc_im = mp.iv.mpf(0)
        for r in range(N_leg):
            for c in range(N_leg):
                prod = c_mul(c_conj(u[r]), v[c])
                acc_re += B[r][c] * prod[0]
                acc_im += B[r][c] * prod[1]
        return (acc_re, acc_im)

    def to_cvec_iv(arr):
        return [(mp.iv.mpf(float(x.real)), mp.iv.mpf(float(x.imag))) for x in arr]

    def gs_orthonormalize_iv(k, seed_list):
        out = []
        for s_arr in seed_list:
            v = to_cvec_iv(s_arr)
            for prev in out:
                proj = b_inner_iv(k, prev, v)
                v = [c_sub(v[idx], c_mul(proj, prev[idx])) for idx in range(N_leg)]
            nrm2 = b_inner_iv(k, v, v)[0]
            assert nrm2.a > 0
            inv_nrm = 1 / mp.iv.sqrt(nrm2)
            v = [c_scale(inv_nrm, x) for x in v]
            out.append(v)
        return out

    v1_list = gs_orthonormalize_iv(1, [cert["v_1_1"], cert["v_1_2"]])
    v2_list = gs_orthonormalize_iv(2, [cert["v_2_1"]])
    v_1_1_iv, v_1_2_iv = v1_list[0], v1_list[1]
    v_2_1_iv = v2_list[0]

    # Step 1: Certify Orr energy stability on (0, 177] (all k in Z, kappa = 0)
    certify_pde_tail_iv(177, mp.iv.mpf(0), {}, {}, P_leg)

    # Step 2: Certify infinite-dimensional tail dissipation Gamma(v; 1/Re) <= kappa ||v||^2
    # for all Re in [177, 210] (by monotonicity, certifying at Re = 210 suffices!)
    certify_pde_tail_iv(
        210, kappa_iv,
        {0: [1, 2], 1: [v_1_1_iv, v_1_2_iv], 2: [v_2_1_iv]},
        {1: 5.0, 2: 5.0},
        P_leg,
    )

    # Step 3: Build the 8 EXACTLY orthonormal modes as mpmath.iv trig-polynomial fields!
    modes_iv = []
    s0_iv = mp.iv.sqrt(2 / L_iv)
    zero_c = (mp.iv.mpf(0), mp.iv.mpf(0))
    # k = 0, j = 1: s0 * cos(pi y) = s0 * cos((pi/2) z)
    modes_iv.append({
        "k": 0,
        "u1": {0: {("c", 1): [(s0_iv, mp.iv.mpf(0))]}},
        "u2": {0: {("c", 0): [zero_c]}},
        "u1_y": {0: {("s", 1): [(-s0_iv * pi_iv, mp.iv.mpf(0))]}},
        "u2_y": {0: {("c", 0): [zero_c]}},
        "lap1": {0: {("c", 1): [(-s0_iv * (pi_iv ** 2), mp.iv.mpf(0))]}},
        "lap2": {0: {("c", 0): [zero_c]}},
    })
    # k = 0, j = 2: s0 * sin(2 pi y) = s0 * sin(pi z)
    modes_iv.append({
        "k": 0,
        "u1": {0: {("s", 2): [(s0_iv, mp.iv.mpf(0))]}},
        "u2": {0: {("c", 0): [zero_c]}},
        "u1_y": {0: {("c", 2): [(s0_iv * 2 * pi_iv, mp.iv.mpf(0))]}},
        "u2_y": {0: {("c", 0): [zero_c]}},
        "lap1": {0: {("s", 2): [(-s0_iv * ((2 * pi_iv) ** 2), mp.iv.mpf(0))]}},
        "lap2": {0: {("c", 0): [zero_c]}},
    })

    def lincomb_cpoly(v_iv, basis_pow):
        deg = max(len(p) for p in basis_pow)
        out = [zero_c] * deg
        for n in range(N_leg):
            vn = v_iv[n]
            for r, c_r in enumerate(basis_pow[n]):
                out[r] = c_add(out[r], c_scale(c_r, vn))
        return out

    sc_iv = 1 / mp.iv.sqrt(2 * L_iv)
    for k, v_iv in ((1, v_1_1_iv), (1, v_1_2_iv), (2, v_2_1_iv)):
        ak = k * alpha1_iv
        ak2 = ak ** 2
        psi_p = lincomb_cpoly(v_iv, Phi_pow)
        d1_p = lincomb_cpoly(v_iv, D1_pow)
        d2_p = lincomb_cpoly(v_iv, D2_pow)
        d3_p = lincomb_cpoly(v_iv, D3_pow)
        neg_i_ak = (mp.iv.mpf(0), -ak)
        lap1_p = cpoly_add(d3_p, d1_p, (-ak2, mp.iv.mpf(0)))
        lap2_p = cpoly_scale_c(cpoly_add(d2_p, psi_p, (-ak2, mp.iv.mpf(0))), neg_i_ak)
        u2_p = cpoly_scale_c(psi_p, neg_i_ak)
        u2y_p = cpoly_scale_c(d1_p, neg_i_ak)
        for fac in ((sc_iv, mp.iv.mpf(0)), (mp.iv.mpf(0), -sc_iv)):
            u1_k = {("c", 0): cpoly_scale_c(d1_p, fac)}
            u2_k = {("c", 0): cpoly_scale_c(u2_p, fac)}
            u1y_k = {("c", 0): cpoly_scale_c(d2_p, fac)}
            u2y_k = {("c", 0): cpoly_scale_c(u2y_p, fac)}
            l1_k = {("c", 0): cpoly_scale_c(lap1_p, fac)}
            l2_k = {("c", 0): cpoly_scale_c(lap2_p, fac)}
            modes_iv.append({
                "k": k,
                "u1": {k: u1_k, -k: tp_conj(u1_k)},
                "u2": {k: u2_k, -k: tp_conj(u2_k)},
                "u1_y": {k: u1y_k, -k: tp_conj(u1y_k)},
                "u2_y": {k: u2y_k, -k: tp_conj(u2y_k)},
                "lap1": {k: l1_k, -k: tp_conj(l1_k)},
                "lap2": {k: l2_k, -k: tp_conj(l2_k)},
            })
    m = len(modes_iv)
    assert m == 8

    # Verify exact orthonormality in mpmath.iv (must enclose delta_{ij} to < 1e-25!)
    for i in range(m):
        for j in range(i, m):
            ip = inner_fields_iv(modes_iv[i]["u1"], modes_iv[i]["u2"],
                                 modes_iv[j]["u1"], modes_iv[j]["u2"], L_iv, I_c, I_s)
            target = mp.mpf(1) if i == j else mp.mpf(0)
            assert ip.a <= target <= ip.b and (ip.b - ip.a) < mp.mpf("1e-25"), f"Orthonormality failed ({i},{j}): {ip}"

    # Rigorous mpmath.iv upper bound on C_vec, verified <= certified C_vec
    C_ub_iv = certify_C_vec_iv([(1, v_1_1_iv), (1, v_1_2_iv), (2, v_2_1_iv)], P_leg)
    C_cert_iv = [mp.iv.mpf(float(x)) for x in cert["C_vec"]]
    for i in range(m):
        assert C_ub_iv[i].b <= C_cert_iv[i].a, f"C_ub[{i}] > C_cert[{i}]"

    # Build untrusted float64 oracle for trial Leray pressures & trial mode projections
    # (Any smooth trial pressure q and projection scalars c_r give an EXACT upper bound!)
    L_f = 1659.0 / 1000.0
    alpha1_f = 2.0 * np.pi / L_f
    M_q = 64
    z_q, w_q = leggauss(M_q); y_q = 0.5 * z_q; wy_q = 0.5 * w_q
    Pp_q = np.zeros((N_p, M_q)); dPp_q = np.zeros((N_p, M_q))
    for n in range(N_p):
        c = np.zeros(n + 1); c[n] = 1.0
        Pp_q[n] = legval(z_q, c); dPp_q[n] = 2.0 * legval(z_q, legder(c, 1))
    Sp_q = (dPp_q * wy_q) @ dPp_q.T; Mp_q = (Pp_q * wy_q) @ Pp_q.T
    leray_solvers_f = {}

    # Evaluate a trig-polynomial on quadrature grid z_q (for untrusted float64 trial pressure oracle)
    def eval_tp_f(tp_dict):
        val = np.zeros(M_q, dtype=np.complex128)
        for (kind, mf), poly in tp_dict.items():
            pv = np.zeros(M_q, dtype=np.complex128)
            for c_iv in reversed(poly):
                pv = pv * z_q + (float(c_iv[0].mid) + 1j * float(c_iv[1].mid))
            if kind == "c":
                if mf == 0:
                    val += pv
                else:
                    val += pv * np.cos(mf * np.pi * y_q)
            else:
                val += pv * np.sin(mf * np.pi * y_q)
        return val

    modes_f_eval = [
        ({k: eval_tp_f(tp) for k, tp in md["u1"].items()},
         {k: eval_tp_f(tp) for k, tp in md["u2"].items()})
        for md in modes_iv
    ]

    Pp_pow = [P_leg[n] for n in range(N_p)]
    dPp_pow = [[2 * c for c in poly_diff_iv(P_leg[n])] for n in range(N_p)]

    def trial_leray_project_iv(f1_iv, f2_iv):
        """
        Compute untrusted float64 trial pressure q(x,y) and mode-projection scalars c_r,
        then subtract nabla q + sum_r c_r u_r EXACTLY in mpmath.iv!
        Because <v, nabla q + sum_r c_r u_r> = 0 identically for all v in H_perp,
        the resulting residual field g_iv gives a 100% rigorous inner product <v, f> = <v, g_iv>.
        """
        g1_iv = {}; g2_iv = {}
        g1_f = {}; g2_f = {}
        for k in f1_iv:
            if k == 0:
                # For k = 0, (0, f2(y)) = nabla(int f2(y) dy) is an exact gradient, so g2[0] = 0 identically!
                g1_iv[0] = f1_iv[0]
                g2_iv[0] = {("c", 0): [zero_c]}
                g1_f[0] = eval_tp_f(f1_iv[0])
                g2_f[0] = np.zeros(M_q, dtype=np.complex128)
            else:
                ak_f = k * alpha1_f
                ak_iv = k * alpha1_iv
                if abs(k) not in leray_solvers_f:
                    leray_solvers_f[abs(k)] = np.linalg.inv(Sp_q + (ak_f ** 2) * Mp_q)
                f1k_f = eval_tp_f(f1_iv[k])
                f2k_f = eval_tp_f(f2_iv[k])
                coeffs_f = leray_solvers_f[abs(k)] @ (dPp_q @ (wy_q * f2k_f) - (1j * ak_f) * (Pp_q @ (wy_q * f1k_f)))
                g1_f[k] = f1k_f - (1j * ak_f) * (coeffs_f @ Pp_q)
                g2_f[k] = f2k_f - (coeffs_f @ dPp_q)

                # Build exact mpmath.iv trial pressure polynomial from exact float64 coeffs_f
                q_p = [zero_c] * N_p
                dq_p = [zero_c] * N_p
                for n in range(N_p):
                    cn = (mp.iv.mpf(float(coeffs_f[n].real)), mp.iv.mpf(float(coeffs_f[n].imag)))
                    for r, c_r in enumerate(Pp_pow[n]):
                        q_p[r] = c_add(q_p[r], c_scale(c_r, cn))
                    for r, c_r in enumerate(dPp_pow[n]):
                        dq_p[r] = c_add(dq_p[r], c_scale(c_r, cn))
                # Subtract (i * ak * q, dq) from (f1, f2) in mpmath.iv
                neg_i_ak = (mp.iv.mpf(0), -ak_iv)
                g1_iv[k] = tp_add(f1_iv[k], {("c", 0): cpoly_scale_c(q_p, neg_i_ak)})
                g2_iv[k] = tp_add(f2_iv[k], {("c", 0): cpoly_scale_c(dq_p, (mp.iv.mpf(-1), mp.iv.mpf(0)))})

        # Subtract float64 trial mode projections c_r * u_r EXACTLY in mpmath.iv
        for r in range(m):
            u1_rf, u2_rf = modes_f_eval[r]
            tot = 0.0
            for k in u1_rf:
                if k in g1_f:
                    tot += float(np.sum(wy_q * (g1_f[k] * u1_rf[k].conj() + g2_f[k] * u2_rf[k].conj())).real)
            c_r_f = L_f * tot
            if abs(c_r_f) > 1e-16:
                neg_cr = (mp.iv.mpf(-c_r_f), mp.iv.mpf(0))
                for k in modes_iv[r]["u1"]:
                    if k in g1_iv:
                        g1_iv[k] = tp_add(g1_iv[k], modes_iv[r]["u1"][k], neg_cr)
                        g2_iv[k] = tp_add(g2_iv[k], modes_iv[r]["u2"][k], neg_cr)
                        g1_f[k] = g1_f[k] - c_r_f * u1_rf[k]
                        g2_f[k] = g2_f[k] - c_r_f * u2_rf[k]
        return g1_iv, g2_iv

    def advect_iv(u, v):
        f1 = {}; f2 = {}
        for ku in u["u1"]:
            for kv in v["u1"]:
                k = ku + kv
                i_akv = (mp.iv.mpf(0), kv * alpha1_iv)
                t1 = tp_add(tp_mul(u["u1"][ku], tp_scale_c(v["u1"][kv], i_akv)),
                            tp_mul(u["u2"][ku], v["u1_y"][kv]))
                t2 = tp_add(tp_mul(u["u1"][ku], tp_scale_c(v["u2"][kv], i_akv)),
                            tp_mul(u["u2"][ku], v["u2_y"][kv]))
                f1[k] = tp_add(f1[k], t1) if k in f1 else t1
                f2[k] = tp_add(f2[k], t2) if k in f2 else t2
        return f1, f2

    def advect_T_iv(u, v):
        f1 = {}; f2 = {}
        for ku in u["u1"]:
            for kv in v["u1"]:
                k = ku + kv
                i_akv = (mp.iv.mpf(0), kv * alpha1_iv)
                t1 = tp_add(tp_mul(u["u1"][ku], tp_scale_c(v["u1"][kv], i_akv)),
                            tp_mul(u["u2"][ku], tp_scale_c(v["u2"][kv], i_akv)))
                t2 = tp_add(tp_mul(u["u1"][ku], v["u1_y"][kv]),
                            tp_mul(u["u2"][ku], v["u2_y"][kv]))
                f1[k] = tp_add(f1[k], t1) if k in f1 else t1
                f2[k] = tp_add(f2[k], t2) if k in f2 else t2
        return f1, f2

    # Compute L_D, L_A, N_ten EXACTLY in 35-digit mpmath.iv!
    L_D_iv = [[mp.iv.mpf(0)] * m for _ in range(m)]
    L_A_iv = [[mp.iv.mpf(0)] * m for _ in range(m)]
    for j in range(m):
        d1f = modes_iv[j]["lap1"]
        d2f = modes_iv[j]["lap2"]
        a1f = {}
        a2f = {}
        for k in modes_iv[j]["u1"]:
            neg_i_ak = (mp.iv.mpf(0), -k * alpha1_iv)
            a1f[k] = tp_add(tp_mul_y(tp_scale_c(modes_iv[j]["u1"][k], neg_i_ak)),
                            modes_iv[j]["u2"][k], (mp.iv.mpf(-1), mp.iv.mpf(0)))
            a2f[k] = tp_mul_y(tp_scale_c(modes_iv[j]["u2"][k], neg_i_ak))
        for i in range(m):
            L_D_iv[i][j] = inner_fields_iv(modes_iv[i]["u1"], modes_iv[i]["u2"], d1f, d2f, L_iv, I_c, I_s)
            L_A_iv[i][j] = inner_fields_iv(modes_iv[i]["u1"], modes_iv[i]["u2"], a1f, a2f, L_iv, I_c, I_s)

    N_ten_iv = [[[mp.iv.mpf(0)] * m for _ in range(m)] for _ in range(m)]
    adv_cache = {}
    for j in range(m):
        for k in range(m):
            f1, f2 = advect_iv(modes_iv[j], modes_iv[k])
            adv_cache[(j, k)] = (f1, f2)
            for i in range(m):
                N_ten_iv[i][j][k] = -inner_fields_iv(modes_iv[i]["u1"], modes_iv[i]["u2"], f1, f2, L_iv, I_c, I_s)

    # Exact resolved-tail coupling matrix H_ub(nu) for nu_a and nu_b in mpmath.iv (Weyl upper bound!)
    # For k = 0 modes (i = 0, 1): S_nu u_i = nu Delta u_i - (0, u_{i,1}/2) = -nu*(j*pi)^2 u_i + nabla q(y),
    # which is IDENTICALLY orthogonal to H_perp, so w_i(nu) = 0 identically!
    H_ub_by_tag = {}
    for tag, nu_iv in (("a", nu_a_iv), ("b", nu_b_iv)):
        ws = []
        for i in range(m):
            if modes_iv[i]["k"] == 0:
                ws.append(({}, {}))
            else:
                f1 = {k: tp_add(tp_scale_c(modes_iv[i]["lap1"][k], (nu_iv, mp.iv.mpf(0))),
                                 modes_iv[i]["u2"][k], (mp.iv.mpf("-0.5"), mp.iv.mpf(0)))
                      for k in modes_iv[i]["u1"]}
                f2 = {k: tp_add(tp_scale_c(modes_iv[i]["lap2"][k], (nu_iv, mp.iv.mpf(0))),
                                 modes_iv[i]["u1"][k], (mp.iv.mpf("-0.5"), mp.iv.mpf(0)))
                      for k in modes_iv[i]["u1"]}
                ws.append(trial_leray_project_iv(f1, f2))
        H_iv = [[mp.iv.mpf(0)] * m for _ in range(m)]
        for r in range(m):
            for c in range(r, m):
                val = inner_fields_iv(ws[r][0], ws[r][1], ws[c][0], ws[c][1], L_iv, I_c, I_s)
                H_iv[r][c] = H_iv[c][r] = val
        H_ub_by_tag[tag] = weyl_upper_bound_sym_iv(H_iv)

    # Exact g_0 and G_aa bounds in mpmath.iv (Weyl upper bound, ZERO 1.001 hack!)
    g0_cert = cert["g0_max"]
    g0_cert_iv = [mp.iv.mpf(float(x)) for x in g0_cert]
    Gaa_ub_list = []
    for i in range(m):
        if modes_iv[i]["k"] == 0:
            # Exact analytic identity: L_nu^* u_i in span(u_i) + nabla H^1 => g0_i = 0 identically!
            assert g0_cert[i] == 0.0
        else:
            g0_ub_max = mp.mpf(0)
            for nu_iv in (nu_a_iv, nu_b_iv):
                f1 = {k: tp_add(tp_scale_c(modes_iv[i]["lap1"][k], (nu_iv, mp.iv.mpf(0))),
                                 tp_mul_y(tp_scale_c(modes_iv[i]["u1"][k], (mp.iv.mpf(0), k * alpha1_iv))))
                      for k in modes_iv[i]["u1"]}
                f2 = {k: tp_add(tp_add(tp_scale_c(modes_iv[i]["lap2"][k], (nu_iv, mp.iv.mpf(0))),
                                        tp_mul_y(tp_scale_c(modes_iv[i]["u2"][k], (mp.iv.mpf(0), k * alpha1_iv)))),
                                 modes_iv[i]["u1"][k], (mp.iv.mpf(-1), mp.iv.mpf(0)))
                      for k in modes_iv[i]["u1"]}
                h0 = trial_leray_project_iv(f1, f2)
                g0_val = inner_fields_iv(h0[0], h0[1], h0[0], h0[1], L_iv, I_c, I_s)
                if g0_val.b > g0_ub_max:
                    g0_ub_max = g0_val.b
            assert g0_ub_max <= g0_cert_iv[i].a, f"g0_cert[{i}] too small: {g0_ub_max} > {g0_cert_iv[i].a}"

        h_fields = []
        for j in range(m):
            a1, a2 = adv_cache[(j, i)]
            b1, b2 = advect_T_iv(modes_iv[i], modes_iv[j])
            ks = set(a1.keys()) | set(b1.keys())
            f1 = {}; f2 = {}
            for k in ks:
                if k in a1 and k in b1:
                    f1[k] = tp_add(a1[k], b1[k], (mp.iv.mpf(-1), mp.iv.mpf(0)))
                    f2[k] = tp_add(a2[k], b2[k], (mp.iv.mpf(-1), mp.iv.mpf(0)))
                elif k in a1:
                    f1[k] = a1[k]; f2[k] = a2[k]
                else:
                    f1[k] = tp_scale_c(b1[k], (mp.iv.mpf(-1), mp.iv.mpf(0)))
                    f2[k] = tp_scale_c(b2[k], (mp.iv.mpf(-1), mp.iv.mpf(0)))
            h_fields.append(trial_leray_project_iv(f1, f2))
        Gaa_iv = [[mp.iv.mpf(0)] * m for _ in range(m)]
        for r in range(m):
            for c in range(r, m):
                val = inner_fields_iv(h_fields[r][0], h_fields[r][1], h_fields[c][0], h_fields[c][1], L_iv, I_c, I_s)
                Gaa_iv[r][c] = Gaa_iv[c][r] = val
        Gaa_ub_list.append(weyl_upper_bound_sym_iv(Gaa_iv))

    # Step 4: Verify ALL SOS polynomial identities and strict PD of ALL Gram matrices in mpmath.iv!
    par = [md["k"] % 2 for md in modes_iv]
    def monom_parity(ex): return sum(ex[i] * par[i] for i in range(m)) % 2
    def gen_monoms(min_wdeg, max_wdeg, pf=None):
        res = []
        for eQ in range(max_wdeg // 2 + 1):
            for d in range(max(0, min_wdeg - 2 * eQ), max_wdeg - 2 * eQ + 1):
                for comb in combinations_with_replacement(range(m), d):
                    ex = [0] * (m + 1)
                    for idx in comb: ex[idx] += 1
                    ex[m] = eQ; tex = tuple(ex)
                    if pf is None or monom_parity(tex) == pf: res.append(tex)
        return res

    mon12_e = gen_monoms(1, 2, 0); mon12_o = gen_monoms(1, 2, 1)
    mon01_e = gen_monoms(0, 1, 0); mon01_o = gen_monoms(0, 1, 1)
    mon24_e = gen_monoms(2, 4, 0); mon02_e = gen_monoms(0, 2, 0); mon23_e = gen_monoms(2, 3, 0)
    mon02_all = gen_monoms(0, 2)

    def add_ex(e1, e2): return tuple(a + b for a, b in zip(e1, e2))
    def poly_add(p1, p2, scale=None):
        out = dict(p1)
        for ex, val in p2.items():
            v = val if scale is None else scale * val
            out[ex] = out[ex] + v if ex in out else v
        return out
    def poly_mul(p1, p2):
        out = {}
        for e1, v1 in p1.items():
            for e2, v2 in p2.items():
                e = add_ex(e1, e2)
                prod = v1 * v2
                out[e] = out[e] + prod if e in out else prod
        return out
    def poly_diff_a(p, i):
        return {tuple(ex[j] - (1 if j == i else 0) for j in range(m + 1)): ex[i] * val for ex, val in p.items() if ex[i] > 0}
    def poly_diff_Q(p):
        return {tuple(ex[j] - (1 if j == m else 0) for j in range(m + 1)): ex[m] * val for ex, val in p.items() if ex[m] > 0}
    def unit_ex(idx):
        ex = [0] * (m + 1); ex[idx] = 1; return tuple(ex)

    ex_Q = unit_ex(m); Q_poly = {ex_Q: mp.iv.mpf(1)}
    E_poly = {ex_Q: mp.iv.mpf("0.5")}
    for i in range(m):
        ex = [0] * (m + 1); ex[i] = 2; E_poly[tuple(ex)] = mp.iv.mpf("0.5")
    E2_poly = poly_mul(E_poly, E_poly)

    P_vals = cert["P"]
    P_poly = {ex: mp.iv.mpf(float(P_vals[k])) for k, ex in enumerate(mon23_e)}
    V_poly = poly_add(E2_poly, P_poly)
    dV_dQ = poly_diff_Q(V_poly); dP_dQ = poly_diff_Q(P_poly)
    M_polys = [poly_add(poly_diff_a(P_poly, i), poly_mul({unit_ex(i): mp.iv.mpf(1)}, dP_dQ), mp.iv.mpf(-2)) for i in range(m)]

    def to_iv_mat(arr):
        n = arr.shape[0]
        return [[mp.iv.mpf(float(arr[r, c])) for c in range(n)] for r in range(n)]

    def verify_sos_deg4_even(name, poly):
        blocks = [(mon12_e, None), (mon12_o, None), (mon01_e, ex_Q), (mon01_o, ex_Q)]
        Ws_iv = [to_iv_mat(cert[f"W_{name}_b{bi}"]) for bi in range(len(blocks))]
        buckets = {ex: [] for ex in mon24_e}
        for bi, (basis, mult) in enumerate(blocks):
            nb = len(basis)
            for r in range(nb):
                for c in range(nb):
                    ex = add_ex(basis[r], basis[c])
                    if mult is not None: ex = add_ex(ex, mult)
                    if ex in buckets: buckets[ex].append((bi, r, c))
        # Absorb exact mpmath.iv polynomial-matching residual evenly into symmetric Gram blocks!
        for ex in mon24_e:
            lhs = poly.get(ex, mp.iv.mpf(0))
            rhs = mp.iv.mpf(0)
            for bi, r, c in buckets[ex]:
                rhs += Ws_iv[bi][r][c]
            diff = lhs - rhs
            cnt = len(buckets[ex])
            if cnt == 0:
                assert diff.a <= 0 <= diff.b and (diff.b - diff.a) < mp.mpf("1e-20")
            else:
                delta = diff / cnt
                for bi, r, c in buckets[ex]:
                    Ws_iv[bi][r][c] += delta
        for bi, W_iv in enumerate(Ws_iv):
            W_mid, W_rad = iv_matrix_mid_and_frob_rad(W_iv, is_complex=False)
            certify_hermitian_pd_iv(W_mid, W_rad, f"{name}_b{bi}")

    def verify_sos_deg2_even(name, poly):
        blocks = [(mon01_e, None), (mon01_o, None)]
        Ws_iv = [to_iv_mat(cert[f"W_{name}_b{bi}"]) for bi in range(len(blocks))]
        cQ = mp.iv.mpf(float(cert[f"cQ_{name}"][0]))
        buckets = {ex: [] for ex in mon02_e}
        for bi, (basis, _) in enumerate(blocks):
            nb = len(basis)
            for r in range(nb):
                for c in range(nb):
                    ex = add_ex(basis[r], basis[c])
                    if ex in buckets: buckets[ex].append((bi, r, c))
        for ex in mon02_e:
            lhs = poly.get(ex, mp.iv.mpf(0))
            rhs = cQ if ex == ex_Q else mp.iv.mpf(0)
            for bi, r, c in buckets[ex]:
                rhs += Ws_iv[bi][r][c]
            diff = lhs - rhs
            if ex == ex_Q:
                cQ += diff
                assert cQ.a > 0, f"{name}: cQ.a <= 0"
            else:
                cnt = len(buckets[ex])
                delta = diff / cnt
                for bi, r, c in buckets[ex]:
                    Ws_iv[bi][r][c] += delta
        for bi, W_iv in enumerate(Ws_iv):
            W_mid, W_rad = iv_matrix_mid_and_frob_rad(W_iv, is_complex=False)
            certify_hermitian_pd_iv(W_mid, W_rad, f"{name}_b{bi}")

    def verify_sos_deg2_general(name, poly):
        mon01 = mon01_e + mon01_o; n0 = len(mon01)
        W_iv = to_iv_mat(cert[f"W_{name}"])
        cQ = mp.iv.mpf(float(cert[f"cQ_{name}"][0]))
        b0 = {ex: [] for ex in mon02_all}
        for r in range(n0):
            for c in range(n0):
                ex = add_ex(mon01[r], mon01[c])
                if ex in b0: b0[ex].append((r, c))
        for ex in mon02_all:
            lhs = poly.get(ex, mp.iv.mpf(0))
            rhs = cQ if ex == ex_Q else mp.iv.mpf(0)
            for r, c in b0[ex]:
                rhs += W_iv[r][c]
            diff = lhs - rhs
            if ex == ex_Q:
                cQ += diff
                assert cQ.a > 0, f"{name}: cQ.a <= 0"
            else:
                cnt = len(b0[ex])
                delta = diff / cnt
                for r, c in b0[ex]:
                    W_iv[r][c] += delta
        W_mid, W_rad = iv_matrix_mid_and_frob_rad(W_iv, is_complex=False)
        certify_hermitian_pd_iv(W_mid, W_rad, name)

    def verify_schur_and_get_beta(name, M_p, alpha_iv, basis_even):
        nb = len(basis_even)
        W_iv = to_iv_mat(cert[f"W_{name}"])
        assert alpha_iv.a > 0
        W_iv[0][0] = alpha_iv
        for r, ex in enumerate(basis_even):
            val = M_p.get(ex, mp.iv.mpf(0))
            W_iv[0][1 + r] = val
            W_iv[1 + r][0] = val
        W_mid, W_rad = iv_matrix_mid_and_frob_rad(W_iv, is_complex=False)
        certify_hermitian_pd_iv(W_mid, W_rad, name)
        bp = {}
        for r in range(nb):
            for c in range(nb):
                ex = add_ex(basis_even[r], basis_even[c])
                v = W_iv[1 + r][1 + c]
                bp[ex] = bp[ex] + v if ex in bp else v
        return bp

    # Reconstruct Xi strictly in mpmath.iv
    half_iv = mp.iv.mpf("0.5")
    Xi = {}
    for i in range(m):
        pi = par[i]; Mi = M_polys[i]
        Mi_1 = {ex: val for ex, val in Mi.items() if sum(ex[:m]) + 2 * ex[m] == 1}
        Mi_2 = {ex: val for ex, val in Mi.items() if sum(ex[:m]) + 2 * ex[m] == 2}
        b1 = [ex for ex in (mon01_o if pi else mon01_e) if sum(ex[:m]) == 1]
        b2 = [ex for ex in (mon12_o if pi else mon12_e) if sum(ex[:m]) + 2 * ex[m] == 2]
        b12 = b1 + b2
        g0_iv = g0_cert_iv[i]
        if g0_cert[i] > 1e-13:
            a1 = mp.iv.mpf(float(cert[f"al_a1_{i}"][0]))
            beta1 = verify_schur_and_get_beta(f"sc1_{i}", Mi_1, a1, b1)
            Xi = poly_add(Xi, {ex_Q: half_iv * a1 * g0_iv})
            Xi = poly_add(Xi, beta1, half_iv)
            a2 = mp.iv.mpf(float(cert[f"al_a2_{i}"][0]))
            beta2 = verify_schur_and_get_beta(f"sc2_{i}", Mi_2, a2, b2)
            Xi = poly_add(Xi, {ex_Q: half_iv * a2 * g0_iv})
            Xi = poly_add(Xi, beta2, half_iv)
        Gaa_ub = Gaa_ub_list[i]
        gaa_poly = {}
        for j in range(m):
            for k in range(m):
                v = Gaa_ub[j][k]
                if not (v.a == 0 and v.b == 0):
                    ex = add_ex(add_ex(unit_ex(j), unit_ex(k)), ex_Q)
                    gaa_poly[ex] = gaa_poly[ex] + v if ex in gaa_poly else v
        if gaa_poly:
            a3 = mp.iv.mpf(float(cert[f"al_a3_{i}"][0]))
            beta3 = verify_schur_and_get_beta(f"sc3_{i}", Mi, a3, b12)
            Xi = poly_add(Xi, {ex: half_iv * a3 * val for ex, val in gaa_poly.items()})
            Xi = poly_add(Xi, beta3, half_iv)
        si_vals = cert[f"s_{i}"]
        si_poly = {ex: mp.iv.mpf(float(si_vals[k])) for k, ex in enumerate(mon02_e)}
        if pi == 0:
            verify_sos_deg2_even(f"sm_{i}", poly_add(si_poly, Mi, mp.iv.mpf(-1)))
            verify_sos_deg2_even(f"sp_{i}", poly_add(si_poly, Mi, mp.iv.mpf(1)))
        else:
            verify_sos_deg2_general(f"sm_{i}", poly_add(si_poly, Mi, mp.iv.mpf(-1)))
        Xi = poly_add(Xi, poly_mul(Q_poly, si_poly), C_cert_iv[i])

    # Verify V - eps*E >= 0 and dV/dQ >= 0
    verify_sos_deg4_even("V", poly_add(V_poly, E_poly, -eps_iv))
    verify_sos_deg2_even("dVdQ", dV_dQ)

    # Verify -(Gtilde(nu) + (eta*Q + (4/eta)*a^T H_ub(nu) a)*dV/dQ + Xi + eps*E) >= 0
    # at BOTH endpoints nu_a = 1/210 and nu_b = 1/177!
    four_over_eta = mp.iv.mpf(4) / eta_iv
    for tag, nu_iv in (("a", nu_a_iv), ("b", nu_b_iv)):
        L_mat = [[nu_iv * L_D_iv[i][j] + L_A_iv[i][j] for j in range(m)] for i in range(m)]
        Gtilde = {}
        for i in range(m):
            fi = {}
            for j in range(m):
                v = L_mat[i][j]
                if not (v.a == 0 and v.b == 0):
                    ex = unit_ex(j)
                    fi[ex] = fi[ex] + v if ex in fi else v
            for j in range(m):
                for k in range(m):
                    v = N_ten_iv[i][j][k]
                    if not (v.a == 0 and v.b == 0):
                        ex = add_ex(unit_ex(j), unit_ex(k))
                        fi[ex] = fi[ex] + v if ex in fi else v
            term = poly_mul(poly_diff_a(V_poly, i), fi)
            Gtilde = poly_add(Gtilde, term)
        # Degree-5 terms vanish identically by skew-symmetry <u_a, (u_a . nabla) u_a> = 0;
        # verify every degree-5 interval strictly encloses 0!
        for ex, val in list(Gtilde.items()):
            if sum(ex[:m]) + 2 * ex[m] > 4:
                assert val.a <= 0 <= val.b and (val.b - val.a) < mp.mpf("1e-20"), f"Deg-5 non-zero: {ex} -> {val}"
                del Gtilde[ex]
        # Tail dissipation 2*kappa*Q*dV/dQ + resolved-tail coupling (eta*Q + (4/eta)*a^T H_ub(nu) a)*dV/dQ
        H_ub = H_ub_by_tag[tag]
        H_poly = {ex_Q: eta_iv}
        for i in range(m):
            for j in range(m):
                v = H_ub[i][j]
                if not (v.a == 0 and v.b == 0):
                    ex = add_ex(unit_ex(i), unit_ex(j))
                    H_poly[ex] = H_poly[ex] + four_over_eta * v if ex in H_poly else four_over_eta * v
        Gtilde = poly_add(Gtilde, poly_mul(Q_poly, dV_dQ), 2 * kappa_iv)
        Gtilde = poly_add(Gtilde, poly_mul(H_poly, dV_dQ))
        neg_LV = poly_add(poly_add(Gtilde, Xi), E_poly, eps_iv)
        neg_LV = {ex: -val for ex, val in neg_LV.items()}
        verify_sos_deg4_even(f"LV_{tag}", neg_LV)

    print(json.dumps({"interval": ["0", "1/210"]}))


if __name__ == "__main__":
    main()

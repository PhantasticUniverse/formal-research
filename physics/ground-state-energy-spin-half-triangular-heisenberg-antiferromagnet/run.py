#!/usr/bin/env python3
"""
Rigorous exact-integer certified enclosure for the ground-state energy per site e_0
of the spin-1/2 nearest-neighbour Heisenberg antiferromagnet on the 2D triangular lattice (J = 1).

1. Lower bound (e_0 >= -0.579761; exact rational -224104578444331 / 386547056640000):
   16-site D_3-symmetric hexagonal cluster (19-site hexagon minus 3 alternating corners)
   augmented with infinite-lattice space-group-canceling 2-body and 4-body SU(2)-invariant
   dual operators (26 D_3 2-body classes + 371 D_3 disjoint short-range d^2 <= 4 4-body classes,
   quantized to exact integers with common denominator Q = 40,000). Exact integer orbit sums
   verify total nearest-neighbour weight = 3 and exact zero sum on every non-NN 2-body and
   4-body orbit under the full D_6 x Z^2 space group. Positivity across the entire
   2^16 = 65,536-dimensional Hilbert space reduces by exact SU(2) invariance (even N = 16)
   to S_z = 0 (dim = C(16, 8) = 12,870), which is block-diagonalized over all 6 exact integer
   D_3 x Z_2 irreps (entries in {-2, -1, 0, +1, +2}, max dim = 2,145) and certified via
   exact int64 Ozaki-split Cholesky residual bounds (zero floating-point trust).

2. Upper bound (e_0 <= -0.490285):
   Explicit 360-site (6 x 60) open-boundary MPS (d = 64, chi = 12, exact integer tensor
   entries divided by 10^4), evaluated in 100% exact integer / Fraction arithmetic using
   bit-exact 2-limb Ozaki-split matrix products and the Pauli-twirl / SU(2)-averaging theorem.
"""
import base64
import json
import lzma
import math
from fractions import Fraction
import numpy as np

def _require(cond, msg="Certification guard failed"):
    if not cond:
        raise RuntimeError(msg)


# Exact integer 16-site C16_hex16 dual-operator lower-bound certificate (Q_TOT = 40000)
LB_Q_TOT = 40000
LB_MU_INT = -371034
LB_C1_SCALE = 16384
LB_W2_INT = [1821, 4160, 990, 354, -36, -90, -184, -436, 0, 1244, 4370, 1872, 800, 174, -1454, 72, 218, 10, -274, 184, 4552, 5358, -1262, -456, 146, 5252]
LB_W4_INT = [754, -552, 404, 46, -70, 46, 990, 216, 370, -104, 116, 492, -260, -162, 190, -466, 210, 186, -214, -256, -210, -168, -376, -168, -36, -122, -122, -296, -40, 222, -126, -60, -36, -26, -406, -190, 250, 62, -154, 20, 26, 36, -10, 330, -132, -104, 0, 14, 4, -12, 0, -42, 12, 0, 2, -2, 0, 42, -4, 0, 0, 218, -74, 226, -24, 280, 126, 1276, -110, -140, -436, -202, -32, -256, 32, -528, 236, -28, -66, -776, -286, -552, 302, -152, 420, -360, 0, 0, 80, 104, 0, 58, 32, 546, -218, 240, 502, 242, -2, -142, -154, 120, -268, -188, -186, 78, 75, 108, 20, -78, -216, -164, -326, -226, -150, -40, -68, -142, 154, 126, 182, 22, -28, 488, 68, 0, 14, 326, -2, 24, -302, 0, 24, 62, 0, 32, 0, 66, -20, 172, 122, 0, -706, -72, -82, -248, -111, 64, 152, 82, -16, -156, 182, 154, 20, -14, -76, 0, -256, 0, -126, 10, -212, -32, 0, 168, 0, 494, -32, -268, 24, -84, -126, 268, 8, 132, 12, 202, -74, 114, -138, 16, -158, -54, -198, 140, -78, -192, -46, 62, -10, 0, -456, 370, -156, -172, -148, 316, -688, -202, -184, 130, -426, -172, 50, 264, 50, -342, -6, 276, -724, -272, -54, -128, 454, 434, -194, 314, 254, 666, 60, 88, 216, 56, -112, 78, -174, 132, 10, -4, 396, -22, -84, 160, -464, 412, -1320, -1380, 54, -76, -50, -66, -108, -158, -112, 204, 346, -200, -26, 76, -58, -924, -188, 32, 162, 200, 1156, 340, 44, 108, -28, 362, -34, 276, 28, -14, -78, 1320, -20, 48, 538, 60, -18, 48, 98, 252, -76, 32, -162, 78, -62, -294, -142, -100, 380, -250, 282, -88, 66, 228, 78, -80, -56, -244, 76, -236, -82, -36, 76, 96, 28, 56, -222, -224, 290, 168, -32, -184, 0, 334, 0, 4, 536, 152, -94, -168, -244, -702, -186, -320, -104, 296, 78, -68, 262, 354, -506, -284, -190, 476, -126, -96, 560, -102, 68, 732, 36, 400, 172, -160, -434, 326, -248, -54, 14, -148, 330, -220, 132, 526, 146, -328, -364, -674, -612, -162, 928, -68, -588, 348, 80, 750, 190, -766, 88, 36, -522, -164, 42, 424, 196]

# Exact integer 6x60 MPS tensor A_int (shape 64 x 12 x 12, denominator Q_MPS = 10^4)
Q_MPS = 10000
NA = 9216
MPS_B85 = """
{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;4zmbE?ocsZu&=%5-n4m&b;L?o}rt#NQA`$w71x`uVvJc;Y0yc*#PIxArRS6(ct<oe!OPm
E6eDgfF%}>|7GqtRqtc9ABF#$xu!z&FW8qI{AGJi*3=goDO`~lx`VK0h>Is<=Vw=<U;h|f#T^~TON2bJ){?q2YeDI)>*iOIe-@Gs
9cvq#y#PZT#lC+o)H*hdK)z<I5Ux&zrkm4}=X|Ff@{bDx*8|rNdp`}al@QHAKdT6-bBNoOe?fs0ZfkN0nz+n7WO7f}iC#av@fGy|
Yr8QtZ)Dz+^JzFbYdc4ClvR>MTJT>@$86GQlVS>$nyPgL4h)y#5@YEhqBcpOzPs&m<GEUoV|NIg9I2vWOj3q)m^<TQ>(4;H0-i1{
9Pdpb-3r;}^VUq*RxrlT0$uUYY1W$D!+5-BP?VL!ozDHPSgK4dX$`wnh;@($SNLZiFq<6dD*w5c!@ef$#C%+Q)J};CB9u(pw-Y<$
AU&lL-iMsIk!MNzKJSn$CyD!WN}eDLsVSk;(hBq)tpTEyJg3dvk{t)N@I!Rtx?PfP9pTFS{LOcbX9imz?|^@(BX5MPI&BK_039;~
b;q|DB*H9G8%3qwnUQ~@wT?<q7hLSSfj0!q%@p=^_zKj)M&k|(prbg3<=YbehtndcdiQeijAd?fu<uD*cpTs#;0#*!AEWuLe2Ds;
2hbCE(RHZ-gEJfm)Ha=Zp&RZl&phKB;NnyHiLeir*jlw<(YY*dBiBU$?t>qKn|%f0e1Z)TEct7|b_v5gK?iic3ZKGT!v(#jXn`_n
wbsm?auN6H)5i_LOJs~1u-urfc&VKec)z(qVu50{J9N>d!O;h7blXnjI@PoKKCz@M^fXp0|0pvs^}npFm-!AZ?ZZB}2|Jmq#66pR
!}cd(3JfwqOyh7*5x_VZ>q~HRU)18jSPQKB>x8k2QV`FHK*JLGI6L)~iTSCZ;)LRr#9HQ-``%e)!Y?^{Md-7z!bG1cjB`SuKLT6)
MKd}m@!f&REUNQJp6m><ea2~_oP*L6bsQY+t4_TZDM<O?#soVKW=tT%JEbI~RLhZEvH+Ia9X5_G%cUv%tn1cumkE(HXCn`x)szQX
)wMAfz5O-k?D`Q4GpLcTR>=BaQ`l_mYea@=0|R|D^!Y4^Yf<HIflcIKiDDSZJot@6Cq<UPWTGCCVb3T7XP3V(-&!RfWi9+&H4cc@
P`4jtdu2-oUAo~#m%o&4_Cyl|RkoM^&7){hR5V<w!gsK{?9$wfD+MRn{SyKBQ_r*=jRc1?$Z+Qi64WFq;-ZEUq*%YU4VfUiAIa77
Sh{I&KC#ir>ILwBu4b7Ma3Te1wWpj5{lUQK;uS~3KR{kLxj5ufou33W{^{y<6a6}p7VGR2p)9$q2}rV*{q53@N>YX@;bycA)tOLu
t>1U8pVdcl&Pm_+s>;(b%7d?%QxxWj_XX+q5fH*_(*maUo^MO3FaP(M%5vTb^7&Mn0y=|;g5iBE==X+070c}``_;G@=7^Ivzd9M=
L6{tEBft=CiBC$3wUiXhYWt<;*Ah+O=0zCA;s;&n$L5%~8eFG&75I}&6bQ1@o71E8v@VcXu$X%CB>$y=WiiRG!~E^AYEJEW?azJ^
u8>7y^O~pD(g%e6K|1jn%PE6Gm!?23!4+`405)I;43Rga>AgD<$$C$xyKBQ!`ovC#FQ*$XJ~vqU=t<}E@4|2NvR(GeIpU5;29i;m
GM{0|+u3u6?S9$!yE$$-s-W&82i=(NS2qTW(AQ#-;y2huPASafZ|{yj(4*QjnBuL|-#L>t!a~@~F=^fz>hpJq1ol~{{nSaV`?e9T
kyNC$1ON({+8%9ae;phONc}$kk4d6njhvK*EF&kh+GBPRxT^ejMqoNK5l+$@#&IlhvN-?$fFImyJwAi3K~?*hAf_1kyz}s{Vuh?F
8&WB+61^;<X7;F@0i^g-w0WPP<}}=fxoeBx9NgI(75m^%HurzxY`oo4M7Wvc%O1PB;B%bu^YYP~w))gSKXw2G8xF_;5>h}*63mCX
7G=dQ_{=M$ojXwGLw&$cIJ+v+6WUzB55&J(nObEq_XIaol2#0*%O9&A%h~obUPAFc9k*$a4~)*gP2e+xA_r4iCw0A6A(Ii81mGO9
ZM`(|V1fekEh!V;{uI3W@4-O6X&sQeQ8fE^_^Lze=m=$9fjE7CmWxNyJ2d?q(uzb3zhj7_IH57aM^4TMa~s)HpJ#GQ0;{YtI{eOs
(q`E3vD*r71>!y4#OFD2giZN<s|?zc)r%Iaz=?v(4AI2$HWZ>DMy5zc>bv!UiH2^)s1--HNH%Gxe`6DwxV~0oHy>;y)(M>*Y$S}K
9-~wBes|8dbdd@66%n{GM*<yf;F+rQA;8MMwqmL(8Gkm$1pJEf+kqWm9%ujZ#78AvtH9vJp@QpWBR$wOlaRGrq&xI{%S>q?U)}q%
&i-X`)^0A>VveTT^ypErDd`>;VGWZcR)dpcu9g1WaU@8XNQC7i3b;SS98JWsknJnDRH<f;_zfa_Vz@7zT+;#yGn+PDo0qufOk-OE
tpb;aOj|ThmM#Aw=9%O1lOai@HBQcr7g_8MrQXRDH;{6o*giX@hycZge@kqpX8J2KEL{_gtQ`^04;7nc2CYWRLg9s4`C>&(p6@C9
;ka~5eMGZQrQORmO#XX(o+?=BUKJ%lHw*s1BA7AeJCM;Ofap6L&BheDe67mlYm3~zD@7MhVbBWUA%|n?L?^=29TOjOogBo2C$=ol
Byy20C>SOzdOooGJjVLGZ3*`3+?YS1bIL`*&f^qc7LyA7F|3GJi28Ef&BLNj0G~WbU!e6fC5rR3|6a&GYsJnw))9dz*ebpI)P8M|
_yi;1!Jo#-^h46cRtg7=cW67q`t>DgrYwnAho0lA^0y!Ls9S=DdKFo#PZoR>u8MoP?bgx<i(b~WakNVP@4g59vnhD!E7)jToVyH_
kYbe8)G#ajDyglbBN)xLN9)eF0*$v^9GmsivDkCf?ZX{LSn^_mxw-a~vky==qea`fy+`8(D8;Em-xtq0%s8o)lcv~k)HFVC+)A8>
pg6ZjH~B0RV&vS^>*{FbzBp_3ZTbnPPLFeaj=uJC+&#3-XxPMok}UOdWmke^m^Y@NW?mHXCdxS-Q!Hk#d`3QuczC#4{F(G!+Mr&@
x8teu(ba1}J61yiA+KaeahLICn&tvQL7Yy#TlEjGeCL=9+<f!9ROce0AYwBGsbf}UrF#)O8uo5*T{xBEd_G_$BNm)aPwHm1hl<+e
;D`{R(6mSS5t54B*!Vk`NG~qy+;*5oaT&%pEX5ji3x!uu7=-gI4Vj01e~)Z|RZ~IH@x2}ocl$wJV6O+mD&iWjLh<=Z!rbeQDJ?$f
j^rks!*{RZo@-@!a1})RT3|qY_WlY)#wYO~M^HLlSDNHqrho#xC+D8N#K*BzA<Y!@W4hN$B;axZLJgb1m=kw7(CdzL$xy~xgEsS)
E)FvlDGSs}8K1xxEmlU7@nLHfA(_tCDA>(_rIx_WZgEbCv^&Y!7(ld@?R@WJ{S)Vq!Zkt7(t~y-yV33r_yi>9ri<>nhUX$n^J6XY
vPP!;K?F$Ny$Q*+)@tC+{Q8e>5jO5D{_Q@&+R1AmFj1|pNPp<cxO2}y;q;5(j<CTNqu_0Ot)~NC#hN&4!8+iY8M0TwTpu)Dl_d%Z
uhm;$?eMN|0=S$gh_BZ3daqdWrCH06kL(Oh8=!9=>v(FEAvP!;1Ou}#Vm|AG^2@~fQCVN36;3E9%H5vTa%uDz#PtRlOAZqGLsj}~
fOd%;F<6A@sV++&@Zz%jzgzl2KLwruOb(w)!*)t?8MN8rdY#sdrD5QD;S*#J7rBp~gygB)fVLiqH0sJq*$hDL6FwY{ORL)0G{|7$
hUEdCIrRS78T9|Wuubb<2ilACgV^BBP(Ubc7*jmyK=z)HME*+_g(8^VDTN{35x<5Ujqb|=cLaF_Gq3Q47~3u$-+DvA&5#NgTMrXd
ufeCbYACrsq*{rNvE(_8pCSm1!h4#)-6<8wJzrNAd+O(f+U-KA#clwC{N6ZjXX5ecB)CosGC@S?=L^AATznbe*_g=k{#oFPd$b8r
arJA=iz)!@;@u8NGqjzQ<uaD+GOU%uGUpRa^(UkTJH?z!KyMrB`m$<6Id%k>vTY{jOcUYp`B3qm?Y1nU!F46Dw$X8`%5dCsgFIRj
RqY4_$JCq@Pj;S$7BIRG29sIzKCO}>R$T#&q7nmDjx;tB2;uWn67`qfiaA-G_!=PpeU@LI`xkD&2lov5v-Sbl2ALbuz4#Oioeu_K
GMt~y9cpiV6<<(Uw=$=2gkY20p4EyiQu;o~%+|;f?zcXDv`<|NfNNhTTnj9et=9o?Sm=uBK|X(1OnOXCgmE8_D@?RitRSj^-H4^|
c@Bs`AmIeyC4#vd$u2ElM1^c&Q=@pxb~|_XH%8s?r3=+Gs^GOc;@=)JKQ0yN9|6uho+m$Eri9)}GBDq;OX^AfP1W`ZO?_C&#rL}h
i?}F@Ev5Hk;95kEC<6aV2VsGMIE`O0w&kdFBXYF)4PUUv=wCu|eAMj#294?cNRaUegb03|vcQoy6s)~v$V{ZpNxhJ;N);BOzRmHH
TL|$+PqeQ8cT*5A7;=(W+P$@_4?#16NA8>eCG_z(+xwXC>Wj~0zbGmyCU6ESlTfNy_MSDCxC}|rkiIup$~FtuO{I}*482*7+iU5Z
_3xp$wln~Y^I&Td1Sb$|Y@F^cM}^cr^0L9WGCX1v(^>vD^t!PTdsINL9sfyIIqHD(owwiLESm|10Q=txNBk^`1Bw={2AO)A!A+>o
-TY7mY${TdgFfqWIn3iBzaJDioqXtX{5$8uoa)cs-hi(+Ocl^So2AqdMw_e7BkiTeVcIWu+!y1d^PnTzOg<|Co%Uy5L7}0jgr*U;
Cop{4r>tkXjIqQ9p@goDzS7DTSp2ZEcoKQ;PO#GN-u<3B0p9RE1v^DVA$0*D+%j3DNRg}Vun16c6yS_C9sw33?`~HLj9Xp<o+nT1
xb^AOIDw0}0QVq$!nf`iqhdHFyZ?Cf;y-25LCBn>OVi6~=WLe9ELHKTkQa09_hvgPjLX$)wCr2F{ZgBJ8af^7HmvQZ8eR&%&}>xa
eTc^N>i+!Ffu8-A`vXS`yz6&H;)sy#IZ^k7?jE>y!Mo0-&P)k-N#tiag|JrK`8r3H!yOZQ>k!xrx!E>adp{bFK|*$4-Cl{)f-F1>
QWY#KnoX=<ygYUHo=T!o5rtHbu&eW1wrhr4&QbL^oa%cJ@`^P3>jV?^vNsOQf8wCEgzH$BZ{N|H6uC2qz?d3m$mz$zTfScqQ_D`b
yPWmR!$$b>8U;!hHC^h)om79y;ehq2=f3s|T#8(RmzRTk+XYG4x6%P2XT5!V2;bh1N-)(Ii%S-0KgkuYP@@~Z06m`vZ{F{V?l0P>
jCUES3+PW7FBiV>shwb<vfYeo{J|rPQZtM?nE(<I`W}899{kbkAM!}gJqNGsT0{vS8B~SxW6A~-;A|Q7rrt^V*d|pGWuFqPXzb)G
6(@H8{+AbM*8H1_<L<EB4v>#VelD|#3CI*%edOFf?D9mtDDPYMX*Dd$;_S@yQqxv1e!(&;hJ~uumKPS<)130-4k_ZwzyHxji0M8s
yh&4&3S`zBF?$9LWawwoAG5#Y%Or_IeQ>bP8FX=+N3?o+e52Y4erT3q!2dgm&hfml2L7!^xvMI5B;;8OSV(4K;=xy=MGEJE8R?c$
wTMlPZn4y0$j`Avn4Y<IM{rG*E`Tc^Zm2Nn%JGla&mtCvJXi?GmN+El{vPzV*CG5#D*nGI0(FxP8nkUuJ#Uag_bPR8CpDUHcTdFO
_tuJpW4W>vG<)TOr;wBja4%RId;#yO=*L+nS~G6mbnB}&gRtF>{<0~XY=O_TZuF&+L!;eoC)YDQ)i70z)reImNL29nYXA7t(`V+f
bw__#AA4-n*Kf7jt~o^@6SOMxUCPa)Ty-%PZE&UgR|%-EO8p!K+slI9;ZPp-C`N3h++=3bI^gDL=!2y)TG@BfL$aSb7wG^xci$$V
0zZ5h9}iP{i`g9f$80=Eru;UBaIY(_rscc9<(*YLWC?8CER?Rb_5nWAeHtmNY6vY4rVXDm)!dFv%lTwQSfv=9Pnu$BH<H?V9+7v^
*zRZ#@x2zQo*H<kxHYh~EVlFB?jr?rj5;DlTYL70gU%UQmp<h}Hkv1BGYEm1cVyu?XY&b3`;%{WF-fD(aXw85R(x1kR4taPuqbGJ
&h=UC(Fb9QhZ6!?UqxeJE|f6pSkl<nx?DjlWi`ZYh)~}Qo1U5yl4+q*@#KTKc+A(uK1KjFuu^lvnlS}<qt$ou9Fw_RNe)Wv>;Joj
P_uNYDGWu`J*@JgKj=RwL#b4399z@=h0jtdmlAUa8jcJH3H#Q+wM+eOlmw*H9i82dS&Qn;0WJ+VNi_X7Pc~HU_~6d)$^_`l5O+a;
P=TW*a;eh+s~)9*Qk)=PtX<_}sNAKd$336SDAMZa2R*BLK*sx2T)y;uSo7?oh3)@a4bu}F`q?;JZbp00bFXU1wCSy;&vteL`urcO
kS+1yeLE-?VT2RpmpGc`$;sf4DNXQJ_263VtMThBX+Py$PXx5&7)_u=DZvjPAO{w}WFt{+!&vMHZ1Leo^|G_Rsn%|d()<ds!|tsU
uvdd{5clA7`Lu?iw;g0gN+;DQC3vt8i)hUUgosQK71%hJ@Jy3-MlvJGIE8lu7dEE_^(tk|1Yuyq>f}JFZKW5+k0*bi?ZkC>BGuuJ
ou2D|8`$=)9h`uBp!*o1^XV3zMx;<}_ZhwegysU!q?m0$@$a@2H9vC<9TqLF){DD~3tw<HTw5}F!^YtssDSnyEWI*WnvT$7u$zTy
itE`99p1b>ib!i#^RV5F9yf>Su&Lm$ijw&3sbmTtEIc0i;}&4t<^>I`!2GH$o0zeruR4b7!ZI*Wx;z#k^V?>l9W5%D%>TeQ@gpRX
?LBW6T>s-tSi5l7nkePL&Mym7|7!BhB$w$D*P~xlG6*%EChRCc<v81_%wxAf$T=aALe%0Stj!8}k{+ETSffbH`zZvbxtfJF(o4C|
*PaJkDaOT(gST|(UVdZ#)ZSAiFSMq3UWE*_q$_%vlyA`jK_9JqyCbJ-_%nvjnN$R~7vS2pEUUoAy$7VdCBESAw*l)JY1u)M!nxZa
3!2n_Q)O2(7WORg_**k%IRd+^B+2*$M<!&pIxfKdC*qK2Gf|x@cQ{Gc;;rx*;w9Gp{})^LZ;|c+r4sEQRD-x0q>=0)a=i&kv<@cn
eEGz|EkSO56xI7x${Ob)mz<w>0In~~o7c<ZXz)gA{A8nd7kL1UM$*t{REVv6LrWwL(0)qQv78+mn$ob?;u?~K5oJ<>0W8U-w^L2S
XWOS@)q#{?c#4x#f!n=`5eKBA1i7r?3Mc0C1R5#KsmG|Y9GvZqs1~POp%NU1=|k(99UrX4lDv8oZj(Yw-Ifpy4e+{e3d>$;%gVL6
ikRpZTEB*h+g41x472*36RmSyAL8zTLZ2nuJwgWVd_#;-YieB=faa@z>Z6Z#N0H|oV*PYZ?O~tMt`#7+=@+eOObQH7EA(pVR(E>B
w+~slIOz2m?zmdXS_oZnrMpyr76<*@6}{^Xg&~=E!ex5M*rz3ffaN**D@Mko%A@{w$&zLXD3SZ7gosOFSoFoZwlcd8d!;MO<m9wV
Sm`*4f|F?&@{FC=L71QN=?jtctdN9$@&~n`9q?*jyd-4OO_$7JD>Wc5<L9ppeac#`&rM6uXEOK9fBe)!B8{};FZ##34;@&pT^Ul)
ZOBGhMDL&eN=-vBHLFTCE_K<FtuD@*@V7y&dZ>l>Q!*HEW|F_L!Pf)FJBaE)mUM1!(hzi6=;8?3MaI{u{RwqA6(44E-;^a?v`HbQ
iTi1u_|wCl{?QdhAjjmvJ0M+5>`pFu6Dp-856{JLur?eQ7-_6|A(<`s$|}Jmeo%vuM%Y5od8u;XYAIjg!eQrve8dHaAI5|Y*Bp8H
w@0pV(UF!y%tvb+z))k#2<9vh%#~Ylb_m<8>V}IF`K+J*qKL&ZmnjU;azGl9ei|Vw=Gv$F(i`Jri!NVqUr27<GqN_DdO-edpi@V=
H)-=LjDU!i*(inYRK<nNhRO&`BJ=-ggJxaQ310cw496(?>CSA5f|+ImoM^?g!Y4JD)*xcQM~vChy$9FVuP?6$(lGHNB!8%sEu2*5
`VwLBryH=f1{Gg^_7lZ4ujq*jj-f&m?eY^y9pGye%+kU%iXNvdh^cK$6r@AC5i5KA`0krDm~A^JYfp8mn0P3PBDm+`er(t-1b!-r
(bzeJd}9x&*)+nG8JvQBd<i^6a+|X_k!}EY=&9+^rM|pIzvcksN!Ratxz7w%kq{c!dtX`8Us@f(RB#uV+r3K*XA`Me9@p?hA*cVP
sbFw1DfE-hfJzuO@=M!D>Y(u_8P*y2qH!rRIZF+)xDX?=Fy;*A?%P@;9PE5D07Jm)a|-h@%u=K>YZpa^N<hb23n}@c;TAc_o&yO9
`WxV~Ni0X1FdAKi;k$Kkk64j}57DL?GLADMYvUkwY_^ZO2G(opV?*W*vTFe|9Kp(-uIv*qT@2%7W3_r<E()m>e)ZsF-oIhj0!sNF
vcFxLO!pqK`5I<bKEt1=Nk2%M)q}Dhf{U?O=n{x?nUc5T0wjlH3o@^*E9LPl(R*p~(-a&Rm2+wq1_68A%#ygCRPC}lJ%s=Fp8RY$
u#oYdS@+8n*9*bEdA8qINKVF5o?)nV+{xLTsG9#(P)_QD6C^|YIm+C3WWbuo#`P4@qc>X40~o_-j78H6*TBMX9v~N}@b;b&^E^7)
7sWa4x%GDH19t$0-#Oi^6_2fsnBk1!L7&+~6{R5C0umUW@ic?>=@BM?Z=|)1t(cODx}EX1cPJhKR9&?}PdJ|{uHe+TQ6N4F33vd-
F|QKo|LWQsymNK%Zg?U>fwDdkvC;jNU-{)*Meo}1WFh+O&d|9!qx;{x(nO$<3v~;}Ir6Ilup%H%F}hSTPfcFMD_gjU1#2_W03igo
J#GQeB*2YhMTeI#iW*OP1np_>eGsLYm?~#Kdl0?KHD4)W(B~9_)hUy!al_-I)hpvL(Tw|S0Xgs)Ph{6c`&50WviEV5&jy04Y)*<j
-#>v)(g${|i_d5--sauM5Mfb92@fO0vFRSXO^vrv!aWyafB^4*`%b;36=pJ<U%VjKi`YfRMBJD|?I1=`5zTHl!vrT>EENCFAdodm
;X`!wNfirUAht#W*Y8Y5K;eLeN-SLns60C`pq@_z&JxB_+O?s48zs2{Y8ng{QkXM|hw6gSkx{A#q|y3l`rR!nk|bC-5&RA}!Ea{a
?LIoOVt#7tk(>Wky*5J`tkW0Gh3cL*WX(B7TV7AY?C}(V>`iI0&!(NgW|Q?g^bO(|2q=~M+NPahc)?whwxj9(gSU(th-b`ll<_#k
9m-{IFctvN4x?c>p08lTItlB#A45D)p0NooxtK7S^PIwfHAs1-9hmQ7gfGsaIQixhLhtO&t@)901yTjy_uM^2U2d29bGcWzaFr|6
D&)vH0J$<eci%v+gzvEJrzF3Q@^f+YVi&{RNdL?MqHx#_ielLMAprK{(2|P9fF0_V<*pn<Ic4c(Rydkee>YzV`Rar?3Q7{ZPz@;H
qwt%_NG>r0D!A(QZ+Xb=M$j-J0DCnsDR0E3BkvN%S?mQSMkk?Ao>r+F?S#(2(7)}X>gK+f%syo-3l!e^`e<Cra<V((;g{iDVQ>$A
(>bR&k`5C`n5el%h#y~Cf~yDlJM@9khSe}ykRZhY;t;NDD?^d3LNWN}GsXs7R|M?s3sMzX;nEWliO7|h%8JP>4g43qjIw?BPKGyU
-VbGZO0qqqp5d166|u{F7VNq?IK5hhx>f!<%vN-rkQ*&lcd@|&Cm-#)=`LS-U1w2;@i2vBUIQ6F{zTCE;;Svd%nnwtXn4Derp$7Q
+OalVd{?n>r<<9FoM=lmn0*x_cdpZ%n?Tq~V--?CZEkkM4~^RTcjZKQ8p@oo__qlSN1)@YJ4t-`y5eX`n2o35hu@T9-{Jqn;$?(5
0wsb3rc)gG<d_IBhT)i~merEDsW@C3OeBq|=30$d$S*c#z)3+f1f-VoRmscJ+n-fp&pv6KA<lC4;2j{mkGX?<N$WV9scI~vxW!XT
Xb>e^5~EphRV<qVM;&FzVT^|fi$Ml0Wu6d2<MdnF#h^fK1=;??QXbX^Y8!rgM8q2#`LPdSO4hJK2vHi*gQWXl1PZM^Z~n#Xye*Ar
(ta*iVb(aSTPq~vQ1f(nqn(oyiPhi4Q<qo$q;oVtsuK)zhZw(3>aaR-M#`+X_|KTF6S>w`qGHb1w=zjDw?BAJT~Dh4yR>_{fo0-(
bDqzw7U*<qW*zz2hSVTXh^RyId=9{(wS)c2)KlM%>^=u`%ZT;32jfgRCa(bpUXtVlO$DzVaracH2fcC|;IC;<71<BsYn|m2N6lE1
94N={soKy|Ev)MHI9}4#=2M)e2nrq*(6%B7MB+m>J|Wu*mm}-1BpYx(A}{sJ`aX-wtHj2I_CMGbEj@eXepe_T7!1tb!up~Q;=j}B
_}nph1{sqcqmAQe>K3UBiehJ)K+)Rhw4!?Dofq6j?pi}K0w1b0uEk@0hX^>(7TLFB+6nHF9nE94G%5|ED_?FvD|xAofRG2_mQZXi
YnTsD)yMz2*atHjMqu;lSB{j_1=0zg-|Ju>Ny~+0QprMOgG%0P2iY8gAK;g)rP7*2Kh|n3VNVQlc|Z$WQvAqi;IaR%%2=%HaN>)z
d+s*{>~4tHMp_*!s=V-o;2bRPVO=lOSKtFy4xE-U6}rWkV2}f|eg8c7j5`#djE3vB<Y^7bRw6QB#2_^5jK9v7rqPHl{Nbv83qPzA
RIW`r#_M`h0cy|~d%rO!m|*mbiqjv*8?F0>|D!tj<qAx37Tflg(u^ew;lb|f-e<YzyWa(@<*}sb4ozgN6nB1)F@bRGknmyj7C+0H
wxjgz9U+2)Q4RU5kVNNYFTxx}0u5J(t6DthBg?L^w+6hrT8Z#X*gJ{Bu^bbwrFXnFT|f-NhM^)6)ENF5iS=2%yh9`NTu5zy(sJY0
bBG9(J9t~Z&Y|gMPuo-%g9n&eQ=D$vHl9_qw8?m3ZOECz_s?1?DRN*A=}&hBipDg(EAcrqSC_I{2XNq7?ZicQ@9_q*Ak)KG5(E>l
zv1I)k^eiE<5jVNxHI`x^OjgdZLE~Wtz_}}QHZUY&%QkW5s)sv0J6hN=$|uHdi!T3O`Un>VWb-;{J;<Jk~P6R_0mu7>>UUrKJ?1!
V&Ie4cFNTSItU8pf;fK^++2+Z0B54f-}p7sBZ2ji!5Ya@I)KJzB9;%`lV1$5MEZ9ZnC?5qgH>|QX-N~;_;i)Y^vb6mbhAa^XZ-Yo
(q<9Ld)=e__pOCAsH`xR3_JwTQ)?qHzCWLm1X;Ca_w~?S_iCQ5d#co6eb?%Y+-U*r*kq%TuUAOUBZj7@Y@T$@L0Wctk?DCO0}Ozv
OSxIAdDW2$Hlk26|I&!iuR>4m&H~Em$3cNBp8QVY>vkR*!%)!}HVF5!L%I&Qr)*RAx~{ppI}pPEZpy!88gS%k;aCGy`nPrpZB1aE
+y{olZsW;5u@bpbV~iyPuVuJ7Sro`5<W(FR9FSTxKVabhq8gcjl!N&XkQ?gmO)Oa&J}N|->G>vP)qu*^>QG`i;MFJm%I8)0BkF%*
lqb(EP$dm7{wsoq`e>;3gNxko7q0?-8FJbX(THZlhvGtm@FO@m65LXgXh{x`I?6^w=IOoGUBD+VdX7E`D$G5v=JLG<0^*On?RS6>
tkH7Kj0CSDQsQAQQ3E;kmz=3r)%2|GbcgEZ2z{#Pd5$GU-pOLT1l<XzgT(XKOK|)`g+bAzL@r@;dyXf0&5O7m@XjUGy8HO$`{e6k
o!M}iLM&i9rmG0g7-CfIVJ+*6h3}WD>EfuV>of^z66})X9XwflHt6O{6pQMu_)9|tC~mQ?FmP_qn)UrvVJ!pasTt?)68z`&n*dL|
Lm>iI+=#&5GFB$v#+?^v8Yh)YDo!yKmJ-eiSiiU}s74L#s3P)s`>=BI@N|}Dm*9dqagfum!OTFi_H~r@$Z`0t`yN|ih|kbFcE-_m
B^TN=G|l+pLqJIg=!%b3EXf<21I5@QZpCL5&*fC1qb~L^Mb8!pk8ZG;Tdt7e|6i#+k=8fLb2mwjG^ynfbEQlz(lz>ZEP2Kq&YKT1
N+^jEUJ76KjdoXO&(lYUjiX+A!a&_YzYnlGPTgz%G)R0NrarO)Etzf|UrOTmF9i52?UP6WGFS`T1n5lM+iZ09j#@O^hnQ*;JTrZU
jgag<gl=?W0CpaIVPF>sFXLlp(fO~Hf%)KQ>dO=nVLEz2iJTGkkX%n^b{6mIK7H9`I1H68@LZ5*%}z%ycoPr08kW2sOM5dEQI9dg
P7Bu{%NI|cOlmvpFqOa)U-_iF)6L=|qu+3*?|}If%!T1I0A^O>w1gb{2;I~1an(u?HnWtmNLtCUNj2iisPT7*uC{vEc|Zmz=r+Y$
b|EBgtSx3tQMB5`Le%>E3xvM!b0G40d$g}8CdUQ&h)tM^&3JFtUW=pv00000+y4?UM+#T;00GKOm}39{b>KkUvBYQl0ssI200dcD
"""


def decode_mps():
    raw = lzma.decompress(base64.b85decode("".join(MPS_B85.split())))
    pos = 0
    vals = [0] * NA
    for idx in range(NA):
        zz = 0
        shift = 0
        while True:
            b = raw[pos]
            pos += 1
            zz |= (b & 0x7F) << shift
            if not (b & 0x80):
                break
            shift += 7
        vals[idx] = -(zz >> 1) - 1 if (zz & 1) else (zz >> 1)
    _require(pos == len(raw))
    return np.array(vals, dtype=np.int64).reshape(64, 12, 12)


def exact_matmul_int(A_int, B_int):
    """
    Bit-exact integer matrix product A_int @ B_int for signed integers with |entry| < 2^23
    and inner dim <= 1024, using 2-limb 12-bit Ozaki splitting in IEEE-754 float64.
    Each partial product has max magnitude <= 1024 * 2^24 = 2^34 << 2^53 (zero rounding!).
    """
    _require(int(np.abs(A_int).max()) < (1 << 23))
    _require(int(np.abs(B_int).max()) < (1 << 23))
    _require(A_int.shape[1] <= 1024)
    B = 1 << 12
    Ah = (A_int // B).astype(np.float64)
    Al = (A_int - (A_int // B) * B).astype(np.float64)
    Bh = (B_int // B).astype(np.float64)
    Bl = (B_int - (B_int // B) * B).astype(np.float64)
    # Each float64 matmul is exact integer!
    P_hh = np.rint(Ah @ Bh).astype(np.int64)
    P_hl = np.rint(Ah @ Bl).astype(np.int64)
    P_lh = np.rint(Al @ Bh).astype(np.int64)
    P_ll = np.rint(Al @ Bl).astype(np.int64)
    # Verify exactness of float64 integers (no fractional part!)
    _require(np.array_equal(Ah @ Bh, P_hh.astype(np.float64)))
    _require(np.array_equal(Ah @ Bl, P_hl.astype(np.float64)))
    _require(np.array_equal(Al @ Bh, P_lh.astype(np.float64)))
    _require(np.array_equal(Al @ Bl, P_ll.astype(np.float64)))
    return P_hh * (B * B) + (P_hl + P_lh) * B + P_ll




def certify_lower_bound_exact():
    def d2_tri(p1, p2):
        dx, dy = p1[0] - p2[0], p1[1] - p2[1]
        return dx * dx + dx * dy + dy * dy

    D6_MATS = []
    R0 = np.eye(2, dtype=np.int64)
    R60 = np.array([[0, -1], [1, 1]], dtype=np.int64)
    REF = np.array([[0, 1], [1, 0]], dtype=np.int64)
    cur = R0.copy()
    for _ in range(6):
        D6_MATS.append(cur.copy())
        D6_MATS.append((REF @ cur).copy())
        cur = R60 @ cur

    canon_cache = {}

    def canon_k(edges):
        key = tuple(sorted((e[0], e[1]) if e[0] < e[1] else (e[1], e[0]) for e in edges))
        if key in canon_cache:
            return canon_cache[key]
        k = len(key)
        pts = np.array([p for e in key for p in e], dtype=np.int64)
        best = None
        for M in D6_MATS:
            rp = pts @ M.T
            lst = [(int(rp[i, 0]), int(rp[i, 1])) for i in range(2 * k)]
            m = min(lst)
            sp = [(x[0] - m[0], x[1] - m[1]) for x in lst]
            qs = tuple(sorted((min(sp[2 * t], sp[2 * t + 1]), max(sp[2 * t], sp[2 * t + 1])) for t in range(k)))
            if best is None or qs < best:
                best = qs
        canon_cache[key] = best
        return best

    # 1. Construct C16_hex16 (19-site hexagon minus 3 alternating corners) and its 6 D_3 automorphisms
    H19 = sorted([(x, y) for x in range(-3, 4) for y in range(-3, 4) if d2_tri((x, y), (0, 0)) <= 4])
    C16 = sorted([p for p in H19 if p not in {(2, 0), (-2, 2), (0, -2)}])
    n = 16
    _require(len(C16) == 16)
    P = np.array(C16, dtype=np.int64)
    pset = {p: i for i, p in enumerate(C16)}

    autos, seen = [], set()
    for M in D6_MATS:
        rp = P @ M.T
        for j in range(n):
            sh = P[j] - rp[0]
            perm = [pset.get((int(rp[i, 0] + sh[0]), int(rp[i, 1] + sh[1])), -1) for i in range(n)]
            if -1 not in perm and tuple(perm) not in seen:
                seen.add(tuple(perm))
                autos.append(tuple(perm))
    _require(len(autos) == 6)

    # 2. Verify EXACT infinite-lattice space-group orbit sums for 2-body and 4-body weights
    cls2 = {}
    for i in range(n):
        for j in range(i + 1, n):
            ck = min((min(a[i], a[j]), max(a[i], a[j])) for a in autos)
            cls2.setdefault(ck, set()).add((i, j))
    keys2 = sorted(cls2.keys())
    _require(len(keys2) == len(LB_W2_INT))

    orb2_sums = {}
    for ci, ck in enumerate(keys2):
        w = LB_W2_INT[ci]
        for (i, j) in cls2[ck]:
            o = (d2_tri(C16[i], C16[j]), canon_k(((C16[i], C16[j]),)))
            orb2_sums[o] = orb2_sums.get(o, 0) + w
    nn_orbs = [o for o in orb2_sums if o[0] == 1]
    _require(len(nn_orbs) == 1 and orb2_sums[nn_orbs[0]] == 3 * LB_Q_TOT)
    for o, s in orb2_sums.items():
        if o[0] != 1:
            _require(s == 0, f"Non-NN 2-body orbit {o} has nonzero sum {s}")

    sp4 = [(i, j) for i in range(n) for j in range(i + 1, n) if d2_tri(C16[i], C16[j]) <= 4]
    n_sp4 = len(sp4)
    cls4 = {}
    for a1 in range(n_sp4):
        i, j = sp4[a1]
        for a2 in range(a1 + 1, n_sp4):
            k, l = sp4[a2]
            if i in (k, l) or j in (k, l):
                continue
            ck = min(tuple(sorted((min(a[u], a[v]), max(a[u], a[v])) for (u, v) in ((i, j), (k, l)))) for a in autos)
            cls4.setdefault(ck, set()).add((a1, a2))
    keys4 = sorted(cls4.keys())
    _require(len(keys4) == len(LB_W4_INT))

    orb4_sums = {}
    W4_by_p = {}
    for ci, ck in enumerate(keys4):
        w = LB_W4_INT[ci]
        for (a1, a2) in cls4[ck]:
            (i, j), (k, l) = sp4[a1], sp4[a2]
            _require(len({i, j, k, l}) == 4)
            o = canon_k(((C16[i], C16[j]), (C16[k], C16[l])))
            orb4_sums[o] = orb4_sums.get(o, 0) + w
            if w != 0:
                W4_by_p.setdefault(a1, []).append((a2, w))
    for o, s in orb4_sums.items():
        _require(s == 0, f"4-body orbit {o} has nonzero sum {s}")

    # 3. Exact integer D_3 x Z_2 irreps on S_z = 0 (dim = C(16, 8) = 12,870)
    def compose(p, q):
        return tuple(p[q[i]] for i in range(n))

    def order(p):
        cur_p = p
        k_o = 1
        while cur_p != tuple(range(n)):
            cur_p = compose(cur_p, p)
            k_o += 1
        return k_o

    def inv(p):
        out = [0] * n
        for i, v in enumerate(p):
            out[v] = i
        return tuple(out)

    g_rot = [a for a in autos if order(a) == 3][0]
    g_ref = [a for a in autos if order(a) == 2 and compose(a, compose(g_rot, a)) == inv(g_rot)][0]
    D3 = [tuple(range(n)), g_rot, compose(g_rot, g_rot)]
    D3 = D3 + [compose(g_ref, rp) for rp in D3]

    st = np.array([s for s in range(1 << n) if s.bit_count() == 8], dtype=np.int32)
    idx = np.full(1 << n, -1, dtype=np.int32)
    idx[st] = np.arange(len(st), dtype=np.int32)
    dim = len(st)
    _require(dim == 12870)
    mask16 = (1 << 16) - 1

    def perm_states(perm):
        out = np.zeros(dim, dtype=np.int32)
        for i, dst in enumerate(perm):
            out |= ((st >> i) & 1) << dst
        return idx[out]

    act_D3 = np.array([perm_states(g) for g in D3], dtype=np.int32)
    act_R, act_Rinv, act_sig = act_D3[1], act_D3[2], act_D3[3]
    act_F = idx[st ^ mask16]

    visited = np.zeros(dim, dtype=bool)
    orbits = []
    for s in range(dim):
        if visited[s]:
            continue
        imgs_p = act_D3[:, s]
        imgs_m = act_D3[:, act_F[s]]
        visited[imgs_p] = True
        visited[imgs_m] = True
        orbits.append((imgs_p, imgs_m))

    COS2_D3 = {0: [1, 1, 1], 1: [2, -1, -1]}
    irrep_specs = [
        ("A1_f+", 0, +1, +1, 1),
        ("A2_f+", 0, -1, +1, 1),
        ("E_f+", 1, 0, +1, 2),
        ("A1_f-", 0, +1, -1, 1),
        ("A2_f-", 0, -1, -1, 1),
        ("E_f-", 1, 0, -1, 2),
    ]

    def reduce_int_vec(d):
        vals = [v for v in d.values() if v != 0]
        if not vals:
            return None
        g = 0
        for v in vals:
            g = math.gcd(g, abs(v))
        return {k: v // g for k, v in d.items() if v != 0}

    def build_pair_flip(i, j):
        bi, bj = 1 << i, 1 << j
        si = np.where((st & bi) != 0, 1, -1).astype(np.int64)
        sj = np.where((st & bj) != 0, 1, -1).astype(np.int64)
        diag = si * sj
        diff = np.where(si != sj)[0].astype(np.int32)
        return diag, diff, idx[st[diff] ^ bi ^ bj]

    all_2b_pairs = []
    for ci, ck in enumerate(keys2):
        w = LB_W2_INT[ci]
        if w != 0:
            for (i, j) in cls2[ck]:
                all_2b_pairs.append((4 * w, build_pair_flip(i, j)))

    sp_needed = sorted(set(W4_by_p.keys()) | {q for ql in W4_by_p.values() for q, _ in ql})
    sp_flips = {p: build_pair_flip(*sp4[p]) for p in sp_needed}

    def exact_llt_int64(L_int):
        B1 = 2048
        B2 = B1 * B1
        _require(int(np.max(np.abs(L_int))) < (1 << 32), "L_int exceeds 2^32 limb range")
        L0 = np.remainder(L_int, B1)
        L0[L0 >= B1 // 2] -= B1
        rem1 = (L_int - L0) // B1
        L1 = np.remainder(rem1, B1)
        L1[L1 >= B1 // 2] -= B1
        L2 = (rem1 - L1) // B1
        _require(
            bool(np.all(np.abs(L0) <= B1 // 2) and np.all(np.abs(L1) <= B1 // 2) and np.all(np.abs(L2) <= B1)),
            "Ozaki limb bounds violated",
        )
        _require(bool(np.array_equal(L0 + B1 * L1 + B2 * L2, L_int)), "Ozaki limb decomposition mismatch")
        # Exact IEEE-754 float64 partial-product exactness (< 2^53) and int64 accumulation overflow guard
        _require(L_int.shape[1] * (B1 * B1) < (1 << 53), "Partial product exceeds float64 exact integer range")
        T = np.abs(L0) + B1 * np.abs(L1) + B2 * np.abs(L2)
        tmax = int(np.max(T))
        _require(T.shape[1] * tmax * tmax < (1 << 63), "Gram product int64 overflow bound exceeded")
        llt_bound = int(np.max(np.sum(T * T, axis=1)))
        F0, F1, F2 = L0.astype(np.float64), L1.astype(np.float64), L2.astype(np.float64)
        P00 = np.rint(F0 @ F0.T).astype(np.int64)
        P01 = np.rint(F0 @ F1.T).astype(np.int64)
        P11 = np.rint(F1 @ F1.T).astype(np.int64)
        P02 = np.rint(F0 @ F2.T).astype(np.int64)
        P12 = np.rint(F1 @ F2.T).astype(np.int64)
        P22 = np.rint(F2 @ F2.T).astype(np.int64)
        LLT = P00 + B1 * (P01 + P01.T) + B2 * (P11 + P02 + P02.T) + (B1 * B2) * (P12 + P12.T) + (B2 * B2) * P22
        return LLT, llt_bound

    D_H = 16 * LB_Q_TOT
    tot_dim = 0
    worst_lb_frac = None

    for (name, k, sig, f, mult) in irrep_specs:
        nslot = 1 if mult == 1 else 2
        u_col = np.full((nslot, dim), -1, dtype=np.int32)
        u_val = np.zeros((nslot, dim), dtype=np.int64)
        col_cnt = 0
        G_blocks = []
        ck = COS2_D3[k]

        for (imgs_p, imgs_m) in orbits:
            if mult == 1:
                vec = {}
                for m in range(3):
                    c = ck[m]
                    vec[int(imgs_p[m])] = vec.get(int(imgs_p[m]), 0) + c
                    vec[int(imgs_p[3 + m])] = vec.get(int(imgs_p[3 + m]), 0) + sig * c
                    vec[int(imgs_m[m])] = vec.get(int(imgs_m[m]), 0) + f * c
                    vec[int(imgs_m[3 + m])] = vec.get(int(imgs_m[3 + m]), 0) + f * sig * c
                v = reduce_int_vec(vec)
                if v is not None:
                    n2 = sum(val * val for val in v.values())
                    u_col[0, imgs_p] = col_cnt
                    u_col[0, imgs_m] = col_cnt
                    for r, val in v.items():
                        u_val[0, r] = val
                    G_blocks.append(([col_cnt], np.array([[n2]], dtype=np.int64)))
                    col_cnt += 1
            else:
                v1, v2 = {}, {}
                for m in range(3):
                    c = ck[m]
                    mi = (-m) % 3
                    v1[int(imgs_p[m])] = v1.get(int(imgs_p[m]), 0) + c
                    v1[int(imgs_p[3 + mi])] = v1.get(int(imgs_p[3 + mi]), 0) + c
                    v1[int(imgs_m[m])] = v1.get(int(imgs_m[m]), 0) + f * c
                    v1[int(imgs_m[3 + mi])] = v1.get(int(imgs_m[3 + mi]), 0) + f * c
                    mp1 = (m + 1) % 3
                    mm1 = (1 - m) % 3
                    v2[int(imgs_p[mp1])] = v2.get(int(imgs_p[mp1]), 0) + c
                    v2[int(imgs_p[3 + mm1])] = v2.get(int(imgs_p[3 + mm1]), 0) + c
                    v2[int(imgs_m[mp1])] = v2.get(int(imgs_m[mp1]), 0) + f * c
                    v2[int(imgs_m[3 + mm1])] = v2.get(int(imgs_m[3 + mm1]), 0) + f * c
                v1 = reduce_int_vec(v1)
                v2 = reduce_int_vec(v2)
                vecs = []
                if v1 is not None:
                    vecs.append(v1)
                    if v2 is not None:
                        g11 = sum(a * a for a in v1.values())
                        g22 = sum(a * a for a in v2.values())
                        g12 = sum(v1[r] * v2[r] for r in v1 if r in v2)
                        if g11 * g22 - g12 * g12 > 0:
                            vecs.append(v2)
                elif v2 is not None:
                    vecs.append(v2)
                if len(vecs) == 1:
                    v = vecs[0]
                    n2 = sum(a * a for a in v.values())
                    u_col[0, imgs_p] = col_cnt
                    u_col[0, imgs_m] = col_cnt
                    for r, val in v.items():
                        u_val[0, r] = val
                    G_blocks.append(([col_cnt], np.array([[n2]], dtype=np.int64)))
                    col_cnt += 1
                elif len(vecs) == 2:
                    va, vb = vecs[0], vecs[1]
                    g11 = sum(a * a for a in va.values())
                    g22 = sum(a * a for a in vb.values())
                    g12 = sum(va[r] * vb[r] for r in va if r in vb)
                    _require(g11 > 0 and g11 * g22 - g12 * g12 > 0)
                    u_col[0, imgs_p] = col_cnt
                    u_col[0, imgs_m] = col_cnt
                    u_col[1, imgs_p] = col_cnt + 1
                    u_col[1, imgs_m] = col_cnt + 1
                    for r, val in va.items():
                        u_val[0, r] = val
                    for r, val in vb.items():
                        u_val[1, r] = val
                    G_blocks.append(([col_cnt, col_cnt + 1], np.array([[g11, g12], [g12, g22]], dtype=np.int64)))
                    col_cnt += 2

        db = col_cnt
        tot_dim += mult * db
        sig_target = sig if mult == 1 else +1
        for s_i in range(nslot):
            _require(np.array_equal(u_col[s_i, act_F], u_col[s_i]) and np.array_equal(u_val[s_i, act_F], f * u_val[s_i]))
            _require(np.array_equal(u_col[s_i, act_sig], u_col[s_i]) and np.array_equal(u_val[s_i, act_sig], sig_target * u_val[s_i]))
            if mult == 1:
                _require(np.array_equal(u_col[s_i, act_R], u_col[s_i]) and np.array_equal(u_val[s_i, act_R], u_val[s_i]))
            else:
                _require(np.array_equal(u_col[s_i, act_R], u_col[s_i]) and np.array_equal(u_col[s_i, act_Rinv], u_col[s_i]))
                _require(np.array_equal(u_val[s_i, act_R] + u_val[s_i, act_Rinv], -u_val[s_i]))

        G_d = np.zeros((db, db), dtype=np.int64)
        g_min_frac = None
        for (cidx, gm) in G_blocks:
            if len(cidx) == 1:
                c0 = cidx[0]
                v0 = int(gm[0, 0])
                G_d[c0, c0] = v0
                lb = Fraction(v0, 1)
            else:
                c0, c1 = cidx[0], cidx[1]
                a, b, c = int(gm[0, 0]), int(gm[0, 1]), int(gm[1, 1])
                G_d[c0, c0] = a
                G_d[c0, c1] = b
                G_d[c1, c0] = b
                G_d[c1, c1] = c
                lb = Fraction(a * c - b * b, a + c)
            if g_min_frac is None or lb < g_min_frac:
                g_min_frac = lb

        H_b = np.zeros((db, db), dtype=np.int64)

        def apply_4P_to_U(dg, df, fl):
            mc = np.full((2 * nslot, dim), -1, dtype=np.int32)
            mv = np.zeros((2 * nslot, dim), dtype=np.int64)
            for s_i in range(nslot):
                mc[s_i] = u_col[s_i]
                mv[s_i] = dg * u_val[s_i]
                mc[nslot + s_i, df] = u_col[s_i, fl]
                mv[nslot + s_i, df] = 2 * u_val[s_i, fl]
            return mc, mv

        for (w4, (dg, df, fl)) in all_2b_pairs:
            for s1 in range(nslot):
                c1 = u_col[s1]
                v1 = u_val[s1]
                m1 = c1 >= 0
                for s2 in range(nslot):
                    c2 = u_col[s2]
                    v2 = u_val[s2]
                    m = m1 & (c2 >= 0)
                    np.add.at(H_b, (c1[m], c2[m]), w4 * dg[m] * v1[m] * v2[m])
                    c1f = c1[df]
                    c2f = c2[fl]
                    mf = (c1f >= 0) & (c2f >= 0)
                    np.add.at(H_b, (c1f[mf], c2f[mf]), (2 * w4) * v1[df][mf] * v2[fl][mf])

        PU = {p: apply_4P_to_U(*sp_flips[p]) for p in sp_needed}
        ns2 = 2 * nslot
        for p, ql in W4_by_p.items():
            cp_arr, vp_arr = PU[p]
            for (q, w) in ql:
                cq_arr, vq_arr = PU[q]
                for a in range(ns2):
                    ca = cp_arr[a]
                    va = vp_arr[a]
                    ma = (ca >= 0) & (va != 0)
                    for b in range(ns2):
                        cb = cq_arr[b]
                        vb = vq_arr[b]
                        m = ma & (cb >= 0) & (vb != 0)
                        if np.any(m):
                            np.add.at(H_b, (ca[m], cb[m]), w * va[m] * vb[m])

        _require(np.array_equal(H_b, H_b.T))
        A_b = H_b - LB_MU_INT * G_d
        max_A = int(np.max(np.abs(A_b)))
        _require(max_A * (LB_C1_SCALE * LB_C1_SCALE) < (1 << 62))

        L_f = np.linalg.cholesky(A_b.astype(np.float64))
        _require(bool(np.all(np.isfinite(L_f))), "Non-finite Cholesky proposal")
        _require(float(np.max(np.abs(L_f))) * LB_C1_SCALE < float(1 << 32), "Cholesky proposal exceeds int32 bound")
        L_int = np.rint(LB_C1_SCALE * L_f).astype(np.int64)
        LLT, llt_bound = exact_llt_int64(L_int)
        _require(max_A * (LB_C1_SCALE * LB_C1_SCALE) + llt_bound < (1 << 63), "Residual subtraction int64 overflow")
        R_b = (LB_C1_SCALE * LB_C1_SCALE) * A_b - LLT
        _require(A_b.shape[0] * int(np.max(np.abs(R_b))) < (1 << 63), "Residual row-sum int64 overflow")
        norm_inf = int(np.max(np.sum(np.abs(R_b), axis=1)))
        lb_frac = (Fraction(LB_MU_INT, 1) - Fraction(norm_inf, LB_C1_SCALE * LB_C1_SCALE) / g_min_frac) / Fraction(D_H, 1)
        if worst_lb_frac is None or lb_frac < worst_lb_frac:
            worst_lb_frac = lb_frac

    _require(tot_dim == dim)
    return worst_lb_frac


def certify_upper_bound(A_int):
    """
    Certifies e_0 <= b_cert by evaluating the exact rational energy per site of the explicit
    6x60 (360-site) open-parallelogram finite MPS (bond dim chi=12) in 100% exact integer /
    rational (fractions.Fraction) arithmetic (zero floating-point rounding error).
    Note: the common scalar denominator Q_MPS = 10^4 cancels identically between numerator
    and denominator of <psi|H_open|psi> / (360 <psi|psi>).
    """
    W = 6
    L = 60
    d = 1 << W  # 64
    chi = 12
    n2 = chi * chi  # 144

    # Guard against int64 overflow in exact einsum transfer-matrix construction:
    # |A_int| < 2^15 => d * (2^15)^2 = 2^36 << 2^63; |Hcol4| <= 15 => < 2^40 << 2^63.
    _require(int(np.abs(A_int).max()) < (1 << 15))

    E_int = np.einsum("sab,scd->acbd", A_int, A_int).reshape(n2, n2)
    _require(int(np.abs(E_int).max()) < (1 << 50))

    Hcol4 = np.zeros((d, d), dtype=np.int64)
    for y in range(W - 1):
        b1, b2 = 1 << y, 1 << (y + 1)
        for s in range(d):
            s1 = 1 if (s & b1) else -1
            s2 = 1 if (s & b2) else -1
            Hcol4[s, s] += s1 * s2
            if s1 != s2:
                Hcol4[s, s ^ b1 ^ b2] += 2

    def make_EO_int(O_int):
        OA = np.tensordot(O_int, A_int, axes=([1], [0]))
        M = np.einsum("sab,scd->acbd", A_int, OA).reshape(n2, n2)
        _require(int(np.abs(M).max()) < (1 << 50))
        return M

    EH1_4_int = make_EO_int(Hcol4)

    Sz2, Sp1, Sm1 = [], [], []
    for y in range(W):
        b = 1 << y
        z = np.zeros((d, d), dtype=np.int64)
        p = np.zeros((d, d), dtype=np.int64)
        m = np.zeros((d, d), dtype=np.int64)
        for s in range(d):
            if s & b:
                z[s, s] = 1
                m[s ^ b, s] = 1
            else:
                z[s, s] = -1
                p[s ^ b, s] = 1
        Sz2.append(z)
        Sp1.append(p)
        Sm1.append(m)

    EZ2 = [make_EO_int(z) for z in Sz2]
    EP1 = [make_EO_int(p) for p in Sp1]
    EM1 = [make_EO_int(m) for m in Sm1]
    inter_bonds = [(y, y) for y in range(W)] + [(y, y - 1) for y in range(1, W)]

    # Build exact arbitrary-precision integer inter-column transfer matrix E_inter_4:
    # each product uses bit-exact 2-limb Ozaki-split exact_matmul_int (|entry| < 2^23, n2 = 144 <= 1024),
    # then accumulated in exact Python int (zero overflow, zero rounding error).
    E_inter_obj = np.zeros((n2, n2), dtype=object)
    for yl, yr in inter_bonds:
        E_inter_obj += exact_matmul_int(EZ2[yl], EZ2[yr]).astype(object)
        E_inter_obj += 2 * exact_matmul_int(EP1[yl], EM1[yr]).astype(object)
        E_inter_obj += 2 * exact_matmul_int(EM1[yl], EP1[yr]).astype(object)

    # Exact arbitrary-precision Python integer contraction across all L = 60 columns
    E_obj = E_int.astype(object)
    ET_obj = E_obj.T
    EH1_obj = EH1_4_int.astype(object)

    v0 = np.zeros(n2, dtype=object)
    v0[0] = 1

    Rv = [v0]
    for _ in range(L):
        Rv.append(E_obj @ Rv[-1])
    Lv = [v0]
    for _ in range(L):
        Lv.append(ET_obj @ Lv[-1])

    Z_exact = int(Lv[L][0])
    _require(Z_exact > 0, f"Non-positive norm: {Z_exact}")

    num_exact = 0
    for k in range(L):
        num_exact += int(Lv[k] @ (EH1_obj @ Rv[L - 1 - k]))
    for k in range(L - 1):
        num_exact += int(Lv[k] @ (E_inter_obj @ Rv[L - 2 - k]))

    return Fraction(num_exact, 4 * W * L * Z_exact)


def fmt_6dec(n_scaled):
    sign = "-" if n_scaled < 0 else ""
    m = abs(n_scaled)
    return f"{sign}{m // 10**6}.{m % 10**6:06d}"




def main():
    A_int = decode_mps()
    a_cert = certify_lower_bound_exact()
    b_cert = certify_upper_bound(A_int)
    _require(a_cert < b_cert)
    a_dec = math.floor(a_cert * 10**6)
    b_dec = math.ceil(b_cert * 10**6)
    _require(Fraction(a_dec, 10**6) <= a_cert)
    _require(b_cert <= Fraction(b_dec, 10**6))
    lo_str = fmt_6dec(a_dec)
    hi_str = fmt_6dec(b_dec)
    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""
Rigorous certified enclosure of the ground-state energy per site e_0 of the
spin-1/2 nearest-neighbour Heisenberg antiferromagnet on the triangular lattice.

1. Lower bound (e_0 >= a > -0.594):
   Uses an exact rational dual decomposition H_eff = H_0 + Delta_x + Delta_y + Delta_d + Delta_h
   on the 12-site (3x4) cluster C, where:
     - H_0 is the 12-site Heisenberg Hamiltonian with uniform bond weights (1/9, 1/8, 1/6)
       along the three nearest-neighbour bond directions, so sum_r T_r(H_0) = H_L;
     - Delta_x = O_x(L) - O_x(R) is a 9-site (3x3) translation difference by (1, 0);
     - Delta_y = O_y(B) - O_y(T) is an 8-site (4x2) translation difference by (0, 1);
     - Delta_d = O_d(D1) - O_d(D2) is a 6-site (3x2) translation difference by (1, -1);
     - Delta_h = O_h(hex_0) - O_h(rot_60(hex_0)) is a 7-site 60-degree rotation difference.
   Averaging over all lattice translations and D_6 point-group symmetries cancels all
   four difference operators identically, yielding H_L = (1/12) sum_{g,r} g(T_r(H_eff))
   and hence e_0 >= lambda_min(H_eff).
   Because H_eff is real symmetric, Sz-conserving, and spin-flip invariant, its spectrum
   is determined by the 7 Sz-blocks n_up in {6, 7, 8, 9, 10, 11, 12}. For each block,
   H_eff - mu*I >= -||R||_F is certified in exact integer arithmetic (via bit-exact
   Ozaki-split Cholesky residual verification, zero floating-point trust).

2. Upper bound (e_0 <= b < -0.490):
   Evaluates the exact rational energy per site of an explicit finite 6x60 (360-site) open
   parallelogram matrix product state (bond dimension chi = 12, exact integer tensor entries
   scaled by 10^-4) in 100% exact integer / rational (fractions.Fraction) arithmetic with
   zero floating-point rounding error. Tiling the triangular lattice with independently
   SU(2)-averaged copies of this 6x60 cluster yields zero inter-cluster bond energy and
   hence e_0 <= E_open(6x60) / 360.
"""
import base64
import json
import lzma
import math
from fractions import Fraction
import numpy as np

Q_DUAL = 1000000
Q_MPS = 10000
NX, NY, ND, NH, NA = 20284, 4524, 352, 1520, 9216

CERT_B85 = """
{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;Rfp8eq8`r4%mU!UN?h&x#bI`*`~rK%&lV1EVIDot9?&TY3?d&UFF4U?V*Ra*vBjn22S_b
g_V}9tM$;g-2%T`JAVGgFCN=4-Uw5tCDSO;4n%vXR4y?(%TL6iDJ(E_*v+58sL;4bg&>H}P?N<@AAcf%Jp;n^-oNlkV6u=wy!baA
cFDOEY^KX()es?#B-pPNa29v*F@LE*<cU^OI?Pe(;V_tB{}Yyp!g2<Lb5Ahc^RbFAZb{WzE>2WI<J|uc2|{Kn(E$=z5%z!u7m3>p
TZh6|-%yx}KdWR&!(B*xTx9Cmxx-$R#s^<VK$D%8shqt8A<yI%JpIHC64q3rYC`9SE4>)uMNfiGwSjP~9L5;HHAT2@XOcetB#Gx)
>h45Em(8cJB6%s~6u3r6rWt_}sq%kI@f42x2%3_X6iq*oO)JpG)h%J<(2Ne>uHeB`I06tah9k0mv~Bl*HAjj>1Bt8vZ}CY_Ckic%
sXZ1{YFTovU|Gm=8-;cSL?2lpr^i${jW`-nF$imH&0ARLU|olxqqBQ5*rG`DE^ytC;3aQ~?vTJb6)drR(h3OzC9I0D_SUD;q$0TF
BpIDw0JeQ)#;^OV7PmB%O^IL_rv2I6rsYIywWYGtjTbHqMscOKxq?l%V#@t)E62T@P*|ze@qIT@M;J8_w@{HcG34+N*=&q-b_^9r
x(L``srFlY_IQ|rQKEvK*@BFIi8v^=OH2bD#}5WciPgcx*6Y+m6(8Dsjb2GZKU^F7^_SK^@h^F52S>m7NE{cz<<448X*t`qj;uNN
<kc(V$FR4o=_o&Wp=*nA8M=|ENh`jZfs26>l5#Z6IN5L~1aaElKXLU9f6YF?$<?PXa&de7FH2G=UxUSW*E5rfbKkTR-LYJKhes(4
IE?nwupy4}p=r{5@fF*TGnK1H=cK_o`eYB{oJzPWBy5=MAA0}5)(6FHnSimhp=XQ61u0Dj4#67I?mrhXBGtm7^tFe$ZGBbnH1akX
)#Z<NJzUqk_@1K4Tuz$Q_(2kxM?&|`ErFRa>E#>?bFlJd*fepnTt$1JRmhKNwI?pzooXsgSSoow%W@3}`^AT2acEPBYM6;266@V2
1%B2WcuST2wMi;gd5Y9R9_~$_L{AMF4^wr)(U7VE+}rEKuMSixFWC!6C1gCzNSue0IJ&fefnlzyMGJLHcJ@xYB2s+Gc$(lURf#QT
+#-^FuU0!yxsnTIN`Lb|CF!8N<`9-PJv#!{!YPI2=;5hD;FK@>`}>L5c>H)fbHHYOf#TawS=T)1BWD#AJ`+>a1yf0eF_j^KP(9(f
dAfg=e07UqF7dbRZjx_;!Ebk==S?VNN>q_Q^4EWozTrE0ylKu3Pc`rOcLMZCO0aH$T@Mu|ZF>dQjR{^Dl=Ilh^R%qNEy`Ft-1kQP
<;zR*`k6Ft!kBez>5@~$n~Xb?mllSBm$7M7F2&%-+*joO*Ueh$HZf{J#;bJDOwZ@Sfn$f=h?}wUBAyMkSIi%Au)+jh&VFDE7b;DN
bSQsS4S`iNPU}P`oaKl#W8et@jx8HSWkNqBic6{ZX(GSN7FLA#?^PYPev*0>9N3|iK5RNqLeyxo+h?3APFgy`cf}MDN0cF5vTJlT
##OoQKLUPuA`Ig-66X%h$qbs}@W(KNveiasL9L~ebwMD9>OaY5cwmUOH~8Clwqq|a*Y34e4-fSi0-e+hz+B>JvU$tqWWbl-gk_>p
8Z<C_`d1)&GdHbUgL)jKV+&P@k4*pSHe&9-Y%{_m2iPQyCVgrVo!VMold9qP?Q{f}YpWBkMTF6<a0|4vanU%9qfl>ND<i&C5_;A~
F67}RQhexU1W(00xJp}&ocJLnnBGwV`#<h^=5%9!O(;#|+|<Pf7Gn8OA-9bY_!eMHSzFC8rt~<xDk>=L_y8D#-<^1jiJxcM?}zC4
9!(y8aehR1He`2!#I><m*TywT8b5lINN`#`hz#cp4aRYqTTVQ?{qfAw3RFW7gjM7}d^9TFx@gVs7ic(9t#2wl_P#nNT<=ae)8quy
{A89A1>LBbRpf1HlYu*7XIh@92u{5(PyCxF)tzh+fO^1Y^yAyDA~fh=wN*)sp`S*;=5driocps64+*vmLebNT8ZF4`Wppi!eG<Z&
CD?xWDQXXjQV1s$@{BWyxmIVNG3`+4P{9YBf?=!v80gmTFLWgu_ON7|`LdV3#<R0pw4jTD(U|1HPfrXIoverT_2bNWiwH`Umz$$2
WJC+S|5qfEo}G2So;r4OO4$q6wgxEeo^(GI<CbtE81>xa|BHWPuu|0ER@AiGzN^g$EY+7RRj?FPsdh96Hi<G!#idx7J3Ssn6FH*|
V>F{T=9!4-htAd7Y-iCHFRkqHJ2tw?!TRBXylzK@1KlM5eU=@E9j8#53j<v*p!fu{sD$!KtLK)411_kr4*F+=^^d{-1!l@O1~UWK
8**lk+(tG@B||6%(FEg{2B7$Z1Wlkg&UEubV6ED%diyUfIcHufhCovbBw+IDi~;D3@Ly{pec094Cwu0gnu@J|2VQnLSKehvW*Esv
6&D6dEog94W)NBLOaN})*JJForgE!AK>-{MMEcdX=c3R<02f?97Z<&pC}A>+lJO?gRRXSk`J{I@NbZHHwQdQ<ioujs5GU|sG7AoO
K3<ny=oc6o_XX|Ufa4<pt!CDP`}=X{)WPaEQ+f96lX|x3;zhhvT`TK-Gh*$q<>PYXp&Z;t@O&!Ieeh>#cHQ>s%)fK&=?-L=0HkNs
0sC8tkDXf@a!ub+`T!+dxrHw;j-mP@%n;qC2lgSI7m-7)8LEVqX%-<fxF4;?t%~pu@N9+P@oB{iOjg<9H%Mgy0w|<r&yQ+#-mRjJ
>pyZP^xzBpll9p8^oM^<pY!oYAnToVJf0O2dE85kr#H@kTH(eQsFHkK&1Q(=#F2cttZ~V|z%o9DX^poPIOW-zLy|s3)V&QgVCk>u
kHxEDZJYtR+CKz2N~EYT#%_$LGZ!tHSTfqKfjFb&me|DaS_#83*&!iflp9IFr}`i+aIt>~%k%EFHlY!nbnTHQ30F_E!H?U>c==e=
$K4*YRg}#o(-jfs9U)-4rS0)}4CIMmLhRpKta>PwtNV1FZSH8LBN}#@DQhf_@)jc!E!L|Ix?(X%Lht0sSBG_K4!j$&)*>=Bw3!8J
D>oG>tM6IC^R#HY`FTT-fwCz6m=)dBtl_!j)s?<+)~m6&1*>VTh7$Yuc{Z5lNuiMa?MOmT7%X?33o424?<x9;J`8KMnTqE9rv!zC
(M}^$Uq3Oy`EHoLH4!-bV&^8U8z#8|xBH@a7^nO1GnTu1CbR^!vM~!N>i%gX^hB<1iE7~x;C&hSQH=LFiof_yme1$obuGD=Fg7g3
SvrGGkP#AL$O9q+P$!8Xk-2T#Gp8BZj2=?6P&SHRy0WOQ9Xwasf7eHTjy8KMm^g$Ceybj%&kdhE6e~PBq5}@D<G>5#mlVIC*_gyo
?yermvN|SV!|@v><-=E)<C*acgDyKWv-JiczXltXEF7GkQ+a(bzx*`ikXg(I7;U%??d8i(Fc-cYc+C1AI%mY)@U@xeMBY}M!#vlQ
+;F5@pme&s>BBj^=A~?KQ%;I2mx|Da$f66C2;eu&NG+OUmNj(GKH(uYx%xs7Eyr`0_}pOa&_*x5dBHT*D5|&EDLosKF1d8LD)&rm
%6TfQ)!jzZCGs$nbz5UWCQKZn>hgTBKl93k0TXR3(QQmm%s=pI52ttQ>Mn+^thW^mvn!mldOqu<Xc?D`-w!he%!4GB&@CjKZYUe!
$D9R=cy${WM9pgtKnjAT-J6`(<~y829!<xr!J8c25wZb+#t)3rFtng`r`!yTgGJ<Y3h{2sl+UV<fldV9AqTc-NZLV#@UoQxo|O#G
7(=)Ahu0&#E2g&E=^14YEe{et^<<iX9*j7F-?4c+F8#sNJ22QHlWq4&bG;8Vp#F1Jfxdeb#h;RMqQXKH%Xg7CQ-WjZ{K9N(ET*gT
NZPP|tvUyzQ0fk)9=b!D!(q!`lDBWsmE;|BVOFCd8=tGD_%}{(;FCl@ICZxPwO1XzWkjBENF$LSZ+K@ePqCQ!CPSQiSUOzktPC6!
*v3??gL{iR_=t#r7C>XJMP9MKA?GoI#+q-){w<dPLV5cQh5Zi;eu(&{ucPnn&~QF0w~}K{6R=RiZM3RrxC)4V6R`7{)3{*?ae%At
(!?Ms*QFBjj9uf$P~{|1eF|tVnc1-b_ep0UWlnO|6LUaNVmphew0sd+V7l&?Kq;v=cu~>XjDZ)e%dN&knSj%s&-J{7h^ueCTqH}x
=cM>*9HjP*R*-nZ5Dk&zl7B=om)YYs(QayoqF<xr{*xroroZn&74cvh&Tv%d<p8kM+;w=Te5ZIhJ6<`Gvip5vZUO0+xHqHDN9@pa
w)N;`OMd0V^85dhhkiRh*UMgrFF@T&QZD&njz~1nFF!xGD%LTmI^Fl8>q2n9d8WP5%*J?jWD#W)Cv`)K&8jz}avtfxGz-K2R}-Gb
^8%oV%>^MVpIKF)cwXy3kt=sQ#*0Y#5!gHXMtKviT-urSfLZe@s<89wK{EJg9`1{I9T~~=&WcEyP$VGZJr9QH-`IQKmj$b6be&ml
XxTu?VD>~dj35digeMBNP`i&4R}UEHFB>p5Bq4!jZ04L>&-LO^Tfv`MD_=`)dxdQwDFuc`^}58yJ)r!GrF^2^uO^>?&LTfd+=GGK
`a{^ohK(dP7G@^cPVa}2$0ssod1KRi=DjF%j$WIFU{^ZWvrwbQCmAZ|&LhH+xEf)r_*ILIeGpoL>@+mdG4#=N-RyI=e83#+id_YY
ld11+aKv<%Zry7XO@|pGj4=RR4}nqeI&%^y%XEe*z)F3iCg|daW#3V$pc6w}%I=K^*2;?i?5|>G^CT{~@~cbxt0|gt{6s!h?K7qv
%$BzV%Ic-(HULV+oQ3G%>|@CzQ86S1pzQfp<`xAx{c_&`zX@PR(m}@aTuBd3l)AaX+E2#&D(ugr4w*pw#-$fc)|UZ8m56my!zL+r
t8Q(F2aq4Y*%;S(F0Y-oUIxMvqI<EF{Ai^NKeG$9rL)Q<Ln}qx1Wt}UHJ&^3OaF&gG-QZ8D!+C62gjtBp*_<Pu@U3=Ffu=!Mgd_E
-N%P$Q~HyAZx9(Nm0}<ev*66bn(Zk$AVW*B&d2M?eFquhx>qNbVdQ3BG;=Hp)_>8nQtNXRymNTA?SF|hadFM~BPM;xrfFp20OwKw
Nxph4Rx|Nwl>`~2D7K#3cGD%+AolgOu3x3oxv~Pg>xt?drQ7H$-l|$3f7eGIQ7C$3W&tn76EW85w*O4=!)O0bpsgFC5pThJ5LP4f
X&Ol%LN=NI(n`)zLA8#p@p|%{Nt5$5gM~(e+oQxc=?)-7G_02%epf>{+{yt-nc_?)N}0I`mWO?a(acbIg<Lclyz8JL^1N9s2cfAo
rmkunaF~zNZ2GS%<E`AI`0cW07$JByidK6mdq?+hg`(bS=Gr#wd3z=H=fRS+L}KfQH_+j71hMHuu|ip(x|&k%5_KFr-!;fEzqR<{
j9q#Ze6w6rP}^_$=GrotMhY%|ss_@W+Qg;d%I#BFj)8g@h*_}As9oP|&acL|?xofzUPvg9^U$hbDA71Gh=VuQHiK|>m!+qauCU0M
2Z7iephL?>TandF&iZ_G43##I-F{qroyV>pzw#7R1RDkKt;=PYy#h!b1WMuZ*nE^2hB?h(%mo_q(_B}P02^QF$f8ocA06j21;42Y
3I~OaGhwKn3EyhxgDszUIU`C`ej3pA0TqSIWq?~}lGs@BcoAND85Z*KOgPuRC3;P$#}b>lI>GpH?W(v%KO_X$YW6JYM(sgg!sS3`
nH;|yW(;AW2j_f@`$lI1+qX-S77)dSQra^Zd{LObgD05k?vw90!}^?E*FoUuPrm3p{<ub|X&hWiy5PI+4UHL4?Z#Z`yRh2y`CD&u
4^vklnd3V^O%nzVoKE^UsU?4Ok8apRs(frFp8}MYF`9C1THQNE*%N)dLRWQQjmMi30sh$UGa1+<egU1|YNU8z6PZ6--~25P#v<g2
I!_pH{K!no^{bz%m9#Y^?_8zAh9Eq{?>^L)O$lVJPh}K*D0d1~q`s>_*~wdxYbDbOuyopJq1oqo#u`<KRze<EnNFn#*n4)HI&*eC
oTcUtUY_$kb<}2%J_UPk72oVTotl$Ms1^_haD)W8)PHaW?SHIR8$4z}Cn+$dpQdg{q4wSt_12V-0}dgM8M9>Kid)`oL`C?E&K2Wn
g1u=;?$Ofao!3qfFQ8oep;OWjnzQLQQ>(r4jA%Z*ZlA1?ni#w+?crD8is_*TBF;k@Pz^MR?;l#HW<O|9HsXAXE%3*H*#K-JlhXos
BCdoYo<(e$ERQ$-^8Hf<eLC1XRT`go{AqvF*35#ig6L;6GTMGyMQD19E6JWO_GI@+*YaEf#v5?t5bF<-tZj;+q<x?gi{_7zwbUTE
&)ArnoCZn*1XhM<?Tie%|BIN_s1DO6W(VJzcDVvR--XivIx>KAx8T&6pG`BsW$viL5k&LgKnhItRU>0hCvIMUJ7Khos|GQXjYg|S
>!EHz+r^k_42ZI(LYL^-qh0`1YQqGc9UBl@_5FWW0WJp1d<cuBmHg#hXN0v^ywt_N9D7!^K(AR|k{Ln2x>$-`jfsf*8DCQ-oSQ*o
KjMX>GTumZj1?qCntLeH;an`C=Avn?#SrT6zkPD>fd_GlWvqan+SWI)$T0c5&pN}@t@vINSkgX`9oGURX(du=eWH!!G3-bYDNgk>
$(jOTv6#6b{xaaJ(Q^h2E1z3ye{Bn04Nc&#$C?*F8=Y>I$1M>jfZIKrr`fMh2jz?VV<spECqL(nyq(_=(j=?ew9+qg9m^e8hu8FP
kXB{|)Le~wlL@c79zLpZn&l8Iqc1WH5=O`9Z9uj|(dwTtd(fbOXPxh00%pYuj5)xcoBhjK)0`*JV!t&(J-`B>4a<J)WUMYlJTQ)E
kRUU6d@hhZ;2VNMOPz+|aqi$<>@OB!)s3<rmq<tzVZ0w6gA4hnA&2`qEaFkc)tn>dz3e*&<<)(6B3b3-cvASs5!xe$nJX{EImBIt
t+55V-sKCa%TPOg4c;c(c1s<aDK9<%1wB0?KyGzb+_j~h@#!p3U9G`?psDJb>X*wIHAdoiYh{(P5ITy6X~C)wVly{K5T|dn<23OW
`ueD3rgxVU3kVz+dBc3-H0<wu>>p~iwYnjZQHIl(6#GIWrspf}UgTp@x<*4Z!<cqBlV3gIKKUsFUg`ra>b|0~<Qv=$5mj^_&Uz@`
iM?*&;13SH9<-h|9gw|NkMt^*iVny#D%Kn|EWKbpI}L`QU!Jk<sJ(?kgVSKCa#j}}Hhmqsh(4S~W$POC2NPxIYkW58(tqOG{h6)4
(K-@7@p>~=!wpX5La~g_FQN?z^L>dc>CivF-CF&{m=bb7^lQi$Wb8jb)Kx@yMN4#5R3kPkdyGSH<7eAgWJjn|5N<O9=v~T#BNm-T
pk#A<3DGZp3bvPGGy4FEno5Jw4|<}|Z2$vr$%N_^(;3v>>Ps#_3dPHl-QXD&GS8Sq9+2lhk&u7mSH*vzEnG`S^9O_TU8*9-XS$Wr
Ctq2N-Un^WD&e@nr-qO8-XVGWOejB_O8->=q-eqLD87iIW+`sfr@Q=ev9TXP62n9}>ylM=WS~RQ*+FZ^_r0XwCSQifC+cBqLl!;}
dtL5ko2Mh4#<Q_^m%c5Vuoj@Hy%FTMO%M`h4Qr=pwm<&fLXyh|4I{m9_X?&3vV{qf|Kh!9+(O8e8-fsX5x6B}M=kh|U8?flv8Odd
JlQMDPi^IQ<q1-75)P<h^_DAa@p{kt-0M&v?svEFE8e!q-EZP;zi~t<sSZ!JcHnJ?UVynoGlE@=bA~;pVMoyKP7&YU$a-Q%lt9FK
p)qj5(hW_Z6k7)f=~^#a(DtJwBk!>)jfx*2|Cb!VC~2sGmJ<~LRU752QZEkJ<<z58tHe%4Z;Ip!j<5qxV*ifJ&12oADk8itnUZKY
4t!+C4(JE0pxEbQcQBm1-UH)0n*5NrM<luG*zg&B7#W+*EKB8reLXd@K+BwO)6m<MUN8o29Y1O<XO0;`xC;y`io#@A2kYRlPI){5
+|IO^UhrXaA7sTpWRV%ZkOn}o;z-Wgk^?k{>vJBl(`gnXN|Y#aRug>YvjeZU83D(O?DzXkwP<Cz4~<=ch7g_NrSj>j(FRTOe6%<m
F_R`cY}7jN|L)nJ)Qhzg>X?R>!99+%l5o-Cc;-_lC5W+eov`U1Q}J?B@814N$=a{8&e=Vw?p70ArlUg>1;7Vg@XfzMLS-vuEMc7V
ErRoqYAYum@IyQ(SOE?UJDkmBrU9oXG@ymbBj2e84Uaw8it&R@NMo$w=(T+7@8(-wHUjySD9+T>l$^)sCh{}e0yl%j+6oquI^ew+
J}2VFybk;O07bvUDQ@!no`AsKVmwP-3Yjdpe{I@#wZ6MRXhYE5P*BQ+lg$i&>s~!Cj_!gTtc@@j4?CaGGE}$<X~-AJb0A=rO=&;I
&>A>Pj+bJRke~Irj=~(lR1KzKPQ)8c_jDS-!X3w8G~n<jSQd-ztl1E?>=Q;U;vTHYM%a%a6>wW|D*j%W=UXHB=w*j4`DYQW1;82h
$+P@_(U!mVi=CXHv*kom&$if|J24HnveeA#D|@}=8mKZtb~!ZwYxL^!pU!<978`rB|JK>zZxN2`X|FeC+l5TPg`pXe>-RNv{{1pn
T#Q(qGf?q<=eH%<c@o1<h#|>ZY7K69bJ5>4c!lF}24O^c^z%|uSBI7O_bed#ESp8|X=F1VOgPIKL+-(=m>5S+vXU|7B@RnxYFNn+
3ue}ztTUt+mx3(9xGrpt$6yo5eq3nn?hLO4GVd(Vv?w};CQG)!c6BT5>tq)vR>q9h74QJD#xS_e-8Ove+CuJG;M^_Qv<z4C*m{-2
vFM(lwb7Me`|2>q^Y4gwVnuZ0v=`KEvT$aFL|&+INJvsj_+;}kd-jLA5&F-p&uudBiSQ8pdn}4hBhSId3L|6ED*MF>V}EATZ`V0C
;!Dp*sl=EFB`b`U>hth?3Cn47m85j0SR-gN5(tTx_%kL!J(>pj>%_P0IYx?ui~|I!NOBzz4Ud?6*|TK|&Ia#!GVAiP@4p4urKCOU
`A_=2>fN|a_im<MW}eDGa^Nmcu5a3Dajo|im0%oeQ6BQ2jL25mbGbLDa`tX9li-om9#5bcy=x@sB1M9*N|&$RD!0F$Uwxt6{qcp<
XoS4{I}JB;E)Q!R8e?|^@`UM~WS{(){}C((pMTT54+cNP1_x4ww}ihaYs=zQP!Vn#SKZ~)Sk+pmOnF|8YIODZGG`CI(o6Vf2d-QI
qzJ(8g4rM5b!~G_$C;)7-0~JJJZn{jQWzKRVZRg{uQzp*5SeL(6gS=SXP|P917HI^4OzB&4<GffR4eDnEkEs%?r*{whfdcEE!sae
8AbItq&AJ6;}SQx)l_TU*wHzS%#u++>;i=Avy2Iv3KvA1dX_<+Vqpta;sepQcj&H`8#9H4wX+vO+d>rMhqJd38f;(YTL7K@PbuY?
Xg&y{<$8Kem)M!aV0o78;uZlVFecvmyo^f^r^snb_eslPd3C8E7+00L{XL%Dz$0B*+&ft$JUn%7N6OF?A7ch*o(kd@PJ*{|EB{3J
r0sK+ro6>7NY!*gu#hsYPU;wO#JBdTtc!mYce*+Vwt8`8ean&sWF{#rnDYYTkRrg4X=s*mbupVmk^*}qW~=5z>|MEx>Mw2QpC&WQ
iMro|ZI&qN`i}auyI~tokAC7|tjrWX01Clf?V26Rus=Kd6qsI#9YS5aq>4}07Dnt$8J+v5nh(m3CJz_kCekW99E98CDV~T3#J+eL
U6H4-bK(9+PR(@C4o|$FVE{u@|L5vT2^<|?F?5vci1l(sO*S8zU+#e~2n@wC<P7SscrUw&w80ge0gw&M?r7)HV>M0$SR|n8OVhKW
ucZRY>*sR(_+Z32rRB<WU_u?!q1v#XE|Fd^n7RIPQO^rl?ZKHn8@-Q0vhX_;uqhyC(c3_;$%?Tv454qRj-r)WDvI3Cfr45hloWQw
2lp}R$-W}-m`fg55lpeda<rUfdMaZ*GNlrs!U*U#z_-Qn(W0eHpk4qBZaD*9Yrn&jQTa)ItJJlr@@Xq&cH&_v=?gvaD_8^r^{+~;
k!p=CoO#RdC(w<SKBDcX;>}vCD--{}FyNeOIyrhQ@$%a$H&X=^)LwBwP$&Mwy?^j@vYSfY%xdk`bQ<VTLpD0fq#ymU5Ih1H<`*2T
3cd0Zm_v*Vq4bDRhK!JeyF5sZm#qZ*KGi3w&<{AB>(Uq7(DNu?SkoCmf1r*J^7mjVd8yst2cS{>)j=Sv!{@pC*{!fbVgW!px+799
@g07`9;vF!kcYj@ku8a2-3Tw?045{SKx`p5&kXI6QTSmT)}e1ECm!-VVsB@6NU&Mb-w|QgBT1=TqD-=uvt<sWO|MFD%N^@LeqCn3
aVLjcwG5TXX&}y)CH3R54nXsnAMw!x|3b4ua#NQ6z|opXt&THUJeh9@moL9@Cs1{%e`Ui0`Qsp~hKygOZ`55LcOftU<h-4$;FK{3
V!EhidJ`uBKR>rgPobX;B^=I+OqpdynBBw`GrMwH(+oj+Uo~aPI0HJ>X9DFR9Or?HbAK{m957vhO9}g=-^#ZbR$S-vT%<i2V9&e@
aZa?<aqoxL4r9{5Ljk;ijZ#WD`r;ewx9>_HUzXt#N`IBUqKztsFmM^<6`pBimbsF7U_5xVGJ1|?t;8w9f&-Uxl3=4Zbglw<-9)nG
#q!kL*~LE<QHUm7_;)v}Vz`z>z=uJMFF9n=&6j;iYXs<#Uhd*%xR|;NL1mjxfRT!3;b%$k+bCLfKHI<sL-2Im>*10m0u;F8LP0#}
(?%M!%`nbgC_u0r)L63y0ZH7VvEZ*Y)X-9Hjy~azorOXK#k%#mcQ`EYyphDs|LNbP^p3JglPe$)`8`XX-Y-S`rbk+FZ^*6&HpG5-
&4(v$A5yV&9+T$G<HM?UNx$aF16n(G#Z3~d?{u!PK~idRgKesnz1HMHCDYKvUZU?9_uqWl*n)N1Svy~sc!|<g3gk_;m9>3*_82mV
g&NU0lxQ^&mu>JrePyyn6naynn0S^~i|IqSiJSnO$KrqN@fE~2`ukpcRrElb9zs=FGjd5utTQKK649PzkryV(XGibA-Kk)V!(Rcp
Y$t9Yje;$mVSLO}D?M=H<lwicZuFQ^)L?UWx8_sRqHWVj?bk_GU38j|klc?^A++NA;yYhUi>X`bA8L3IJYzS^1Vg-~8v_8-+ZM{t
lEiYY;c+wXGwLKY3G*cq>!-du`)-N6=2bM{maG%0iF=knaS}#p6<*fJVJ^9?Ma<Y}ML9D)EU;`iJ*DgU@;->EG#53)+ylSt>DEx_
ZfYJOm2}L%gVcXcLj6;vvHhq7EfC^<<(X|5tQsE%C-qR?QJ9NCQBi#Y9`#>>lN7U1$Z007?uYH8<HDxtVKLtYlhEsU7dfkIs?{2}
AUq*kKxGclt!9mm`wJTt$UVLFXM2w2rKDi#TM0otK!Bb%0Cd*Cm~Ro>3@#hO9>CeAsjj?2+0ubX=<+tdgJ6Mj8O9NjxwE9dQTH*G
bF%YmtilbMnlsz&K9R*U`NB^GD`UP~fn5X<8G-8Yt&>=Mz?w}4P*}z083Pe%AGoG)R5EA9%Ii&FQ#!;VgybqGD+mTQ6kP8=Ja|GR
#;8$ll+Hk#y=I2kicX^p-I4U%l7!CcPuE>?+tjG`ggy7Kkiaz#N`KJ%^!l#wSaoA8npJ#|K9H59Y-h`Y02@0$9a9Viss-ZR-~5bO
>OjE#$)3++4l>*x`)X@ll^)Is|Em?OZrm^8o#1y_T5vV2b5nA$yN+ayucpoj6z8@xNa7i2G&ho>ufUUt*$)~8H7muKV~jGNLSKfn
$YENOxM@{C?9(OG)H!Z34*TY81yJJq2l@R*#l#*x52wHQld29j{`IR!Nq;tfdz{Mp_b%7{b;|~k#<C220N>8)IZrcpqy6Z$FySaL
+*Oyb3lV5q(~Nr^UOA0pO8<WK+U0{F`5IS^`V?a{+^yl)mapXtbsx1dNg|3}{928o<?rZ;St6@ECWEq+1pl?hr16YA%_r0Ao%AE4
!T-8ISN|_o0-DsYQ#dXin{sy-#2VQ<4b&L!I{+p4lfdcKggxBuom2@<cf${9EBiiHy`VF$AFXs@$$4%x?GT`0UvxToT{s|CHa{-W
ki_z2fY{aKL3e}swh&m;hyw)To=21c8Z``|oA2#(_3vwq=;8La@3Hw>^MrL>TZf>e_4A;ifQKa?ma=WGg(qL-=?Y-)UQ17V0sRmP
NY)Mb4+P$`^Tlt*H}qD4!VCCGdtWET(y@=@S(9%?=cK`p#4IlJ%IYWJ(8v_eQHumI1(Q3O(nE_L06=N>o@?z0ZaL1W7TUfdFkPHd
{^>zW$eX6iX!EBpD0(J59V@K|3iRkcPI%hYCUwHIJ6Qemd4#dm#}Zi-a6Ia~9TOqjEtsuBR?ks$0@{lTa!xI|D*aU|ZKy~-i(EX?
lk|`m*Z^Ox|9l<&OU!ktR_ogVh8+=Ucw%qwu(ngZu%Zu=I@30DR_ya-F2NvJ=l+SIo9G?f&spRqb0WU64OW8^M_>9O7x}(%8(93+
a(6A!T&8Jr#^7xh0v6}C%6+-+#cB)xshPZ{vM!D=k!$!Mwn<6*K2#TzZuY6@+{V=ntNB)JM(dhz9HJ?FO20NCMF2<`h7%cG(NhOt
M|>{A3M3=QjhxjLJ(k=~&~1NhWj=**(}(C_D3!@A)TEx&Db}&E6k6O6<lRp)FiEkveZraI!`9vpV&0KjOPGNqvwZb&lkjMRes#a+
m=5D0Sc_r0aN$H68a5_QvAm3f*5lar_@tQ@-nrO?0vh;SJevKK{;N&~8{jk4g~>V@#ZBKR-JNf_oS-QI*g<MpFQKA&%*W18q5fLl
05drEVZ!}R1dni)%%62F^wCx{Pezc9R5H!Cq=xKjQ()%3_mfP`2ddTkQx2I@eHakZn69h_HY@0vV~ny+5|kM8E+&I#N8Day={H*)
SA*inzok`bT#FSExCX2yTn}DqI>X||JmYGWB5unHHfayVEc&5c#6G|AfZ;aCn}6d#sLw^;i;#jh&;MoEvf7=A23!Yul4dDM#o$ge
yYMWsrrTqVrj{hf41ymJuYLx&*W=1q03}cLn+Ed!nj19&o2Lg;O)k5*vr!I=WXT}@yc?)YI}$Vy)IBl>(GKnLR;lwZPp?s4HMN!f
fGA)yV2(*vV8yWrJ!@w-Wpu5xtp`Hj;A0{ynNoA&HC#~>lvI98CV%1)1%XIs9p`XkKPBwXee68hTULQu1<lYS@Fb$ot^9f~s#5A%
0_wYyiuaUhd{X+(TBwIbZqCdC0zO?6>JBV=!CYi<@shYYXO3p+Z#Au`wr{S7tEMh_!(vJ!V#`rg@mh2mUdVk3xUPpN;3Nnh&us^Y
DM~MI72SP#RVL-4SY&fAJRa1p)teRb2|!Q!?!s4c7h1b)3dgH?N_Mi^uiW-G5Xb-Th)S>9yzMnH1lF5%p<>W~CdsTb_k47f!e(4~
KFM$QKKC?s7@bYaYSR&8_60iSl?zc<Kt{Z4#)vbG;YKF9J0L`mQOrlgNnpUC1T0Jb%t_`kj@~R$Qs;#*LxzELvY6gkd`%7?w>JPP
`(MpDDPcJe{Lngu8_Z`~vJ|oJ+}*w)YhAGz{8<=1rbH2802D8u!xj+RCf~O!xzK+m!QrBhag<~sZ<odiNi?Tb!Bd*&<!V<#&>Zsp
Jpn9nfS`i!GE=evv-rmerkzkm-I2nJh668n0zUF#OvNixr{Ycb#m6~bEf^qs5@!;yl;Q%V7@ROZ$ub-?Vct@Oj8bwDB8&pP8E3~#
EOXK&`8gGjb5@5FMRWcT5BK26urWgP@(9Eyo?0)s1PGHl5z#o=$e0orl5kTo;RE345$C$c-c*rG%QIng%x?%U0w*>MBYymU3>zS&
{qV%ErcOoR?+Bl@cZ*n&(MWqoKV!y(0&(C3ro@-@-SjU$>7G51mj2w`(JI0LValf<M4+~|Dg7w^^hp`&sEm-1n0Cn*f~$~AnjH5(
Rog~Xu_wkCpcRk7`h}W&VWZ=iVBY)kaeR3i*q-$H1s(GnDhsK$HR{s=CcSSRvMa4TYe8|#`P2-b>#2o5L?(LEnWF!R5*ylEVj@R!
+7qKr-Ao=eJT4l<V_~9)yrf2<x+DJ*h4VmQbKHj8jKcwtAel@^f*T5uAO)2)eN_7SaG=%o1lgrZ>`|&1giutb<iBf=(x@L%sA^_(
X^XL|RL1dgufe0V$Nc(<T+|~>nwaX~mwwQET1im_ckVQX`7}4YSAm3Y#%O^1RcZDi_l7~TVoOvBu;jdZwnue=QJC>=CFh=s{H+nL
%?iG{byfB1hC#9?_(UwKq2^q*Q?4-e=YWY?H}ek5VFp^A$ivT{i?kHs5o2|Fc%+)YZduI>D9Z}-qSB2#4Jsi2@!ndnXF5_CUjm#3
1NMh$8Lq4ls<+=n(>a3aCNrCE@fs!PAfy}=B}tV}<M-u%LJJR7^zIPLw!>aYV?6^F*tb4-Pd=at<U_nHFodfdWmXVA+6!J3NAk8G
cVtaz+zZ+VY+BHk#}-x8fKwxgG)YE|Q7b8yTb03TJ2>CThmn%|I07S`k^lfppOFu4rp3J*Nt~J9%I!FPTd0>$wNHEZ1pI^_ToW#W
;f|@D)_!=zVtUTYdRJ*lOas8-vPZ^~+Vs<2aSCC7>C_`@bkaQT&GYMV%6Uw*NE*UT<=pvE&jOh({m~enLP6F$6*o3!TI3SrvFJ5m
*vVKV)Jp}FRI2H^^$Q^i`G5T;rFx;OKLjfWC2$mqs=!xk)#`T*n!gPQpcf};6pyT{XY_td(}ulE+V*R$a+LecBjhooR#!Z2WxIs3
4_Vu8>Tg*gDJywi`wzm=?^b0)&iDYj{=HY+!eWi;x|@Mq@ei~z#(_gp_@NfLqe=Mffv+%5uP3x7^#mz@WraVZ%Z>TLD8@+f38bqy
^oJ}e2kMoY$0O!l$V*D#SR#}yYxPAUV#$4C?P2E2i6u&?Hck!GXWRN1T4uhfJ4-{E?{sT^Ke)>E6PgaJQmsj=up=z)fAY0XGge5(
MTYqF^Y(6MvI^hHUSaW}gP1zuc#C4I+ltoLjTQy)vLOjn<6TrJ6k{5n3*{DXj?4O=-tHi&kR@c;i*#3N>cS=JM{>7gJeM;0G#rMX
?Er{-k^(0hDx-a+yc~m2<^KiPZ}oygD?`cE1caIv(^%TB>uWHh6vLq6q=n&5CcN*TAkfA(`nIT}hXn+o9SZf(z`z%i_yQMddz){9
XcT$pn514JN*!VuF4EeM2qSQ{t<FN<1XwUbH!kc^5W9fY#c(c37sC>PwTFabM`0(|#O&-S(D3qUj4!v1NA%$TSBpFGFy65?aKjL<
OSSlKcjI@*!F$8#+wWeh@PgHjfaDM<mgmkFOmc+K#0ZDsS#hsAM-g2fB7?l}8~b?q2#~*tI6c^`a$ZdhjD$z7lc%D|dl$nXNX3F@
VpTLBX=uH9&{Uz-ZUNn6T&yYkRlg5z%y0|-(?|bW-`gL7T<9>DKWGfAmQMDy7$363&<?iE)6B6OXqxHkeajTXY6-tAxltgG$}6w>
cac<pk~%XAznnc(jYSfAJnYmFGrwZg(<jvaWljNnS6vTRJ`CMh<K4j9V!$D(KTao0w!eY*HDYE&Jug)ML#_T|%N-qtOMm(!o;~Kb
OrC~}1$tW4mm8l|T)?c%Dz>v+F^fsC4@OBk8R}zl7}!~tj38ubqe_RAeS=G4w&_m-sM=c<!>!$>e062c3hXfvW5cVOYW3;<gB>qD
=v#v3pemRpiU+N-@-C;}*pBgsQBCdTH5jd$Dv8ZXIfpDq<r~4P4zuiR`JhX5%sr;cJeJ^LzzVarK4c-__NW?EtiW*p5(2Yn`E_K0
{CgRQ8Y8OYxYdlppi*M20dMYZYy;y@1}yPRS!RKgpqj4~fH6SpX~D`yBVm^TbKdgtC4fW-e05DO^9&uM1p|jXq`p>hId;RrA=s-~
1v%aNj_TSDnOh=8h404{V)X)f&J^T@3g0XY$$~Q)Z_MMkpuRjqzH{0rNL`)3@-_650~YG@rcg%xQ<Sh-v^j`7lthZTsCiKb0rX1E
eaLmuotTlq)L6u*f+wT#?#1-vPQPj>ljDZ2zyr$9y10fBK1T|_dF$bFTQV)OL6;%O_q0$PRA*abSux3-$OY`2a4r9EG`&C=S(5nl
P9kj5$j-y{2+~xITp(~svxO#)cs5e!{_>!GXkn6tc~2jT!Z)?{hy>Ck4m+*61DWwmI^pk!>oD7Bd$8!ttt)f5e(xDvJC8Njw@lKT
Z4BJXYo1U_K`+9Pj3iQ#aLAu}+!w!-;tW;3+lMInbH0|d9_QnVo-L4=>Dq84&aW+|na81?dY&rYu2kEbbFRzyHrYnT_&c~^pDn0H
MYNYTaq%7Fo^|b34~>K(ju=oWWTuQ^FCN&Xt*Wn~t{2W{D}RD!Du6%D!-$Ivw@7PE=py?L_iN&w+sp$4^K~;{1>J!HM%Jd?X#llu
l-*;8(i_De_No)G7I7G7B8>sR)TChJo<5Y<&&$sd2%ays-8&n!$2q)B4q(@wI|By!Ji6oub<QNSx{t~;z+5<IaS=4G0-Msivyf&t
yZHR#J9FK1E50sxrE&@kt^36z#Qw4Jv}8#$;3F0XfX#!+vMtp8|2cK32m6GxeEgCK#U#guwX`VX=Ocn-OG^($B|6ysLKBL&qdET*
hg>K2z1?+K(Pz@Wu1Hkb&~GV#K{Ip`rOIYYz+C=|oe9?PTs$*!9l4qw01BX=Zheye;6_v3)5PU-J=HlC?eJ6lDwfG?QOZw85peP+
N`P65xI~>U{*r^2dY`kd>{g40L$NNLk1No{KcInxlSqKC8aa9GAODK;DICfS>qCx#PN1<%_{_9Kt2KM*lemN1x0i-ELupK8Y=k(@
n`f7`H9hJ!m;QS_9h~oU7$eN&BN|jzBt3GnN8}>=y1)Tpu(`iQ8GzGq69q#beYJ&&bSQXt%W$Yl)}+le6;q6|ISQ%IbEz>G8NhW>
mj%MYJ`Grn^t=*1ELkxCUkMRwEe<;v+LDk3Nj}Oe^<K+lS8@RQMtCy=C8y9`zQ^q)^T(XKk^|fvlUGZF+P$r3VGrFG_id%!%Y1|?
!nR@89yZuB5+1wSpq;PfLYyB-Hnq|^e`!{d|FG~Tgq>ngRWD_RS+oWD=9miIf56>zsGAK!kNP|}<vkaI*EIwv+X!tSx*1v@{;NHi
WoCa~(@rxZ0PTY3!M>X-c$0Biy0YK+#?N6O*u(2$?NZe-4JQJ&Dp*o33I2eO>9i7rd^L?$6#U(`?d6|q{L}bCLOsChn0uHXP&HcN
J5t!`ht0u9y;`N903BZvpRgs+QH@pE4)9@b$9xiV=-Wx@Plz_Sy?G_DRnIr~LxfpPy;ZC)Kn&iAG}{a^KL_|4K`Np=RLnyuCX8@{
2#MT~&CP8yO?VByl}oc5T%!)%{gF5CX49HeYgUEe2@&rZRX&=!=<}`ZELsN7CU2@ew8U!;EwwpeCUEBbLerehUFGKMa}m3OPC}?1
_;sobfSaH#)f$diSmV{lE7En7DGJp5?eQ-`8)gBc(IbfU)4XPBoE8sQ6*O}Fjwoc=;n`N@f>b+3rsk{BeHB?zv3At|7vno0xE7&-
rt$@&SEK6;;~E?3c&D;yOCgVd%?uN1S(WuQsY~<Ol2`ONGTdbU7M(sNpfw8hYODd48~YKg5b<JG5HfZ?6@js8SwFnj$L7TjUOAQd
insxWyu%qW4hydbLo!JYe*GtvhTga^mf|laRY~k<ReHt5-lo+|0TBubjoIzs_V6HXimYJ&z|I;5;Y!y#@(1824ki_~;FQdi`@N#G
6l`~7K}Z+kmJCQ?d?*eviZwBdU+;T8G7yx}l2!P+zjQWsfp?_eahfyIXbOtQ8iO^iPODSv(FaqI{{~VL{c~<_6RqCDc{IAzdlJk1
MH<57{$po%!*lp+S)8FZMHk-FY|_cCt=838ZxFDBR#cTcYZ5mUFLl{|>hS4|RJx}CQShBP3zxh9W5;0tk@;!K&api+9dqKal!cK1
r>#Kod$?99$9Q?zaw}tnK;%-i><<|}3Gx;$m30Y;FG9cv_Cv<Zg^^rdsQ>%7h1x5zSn)<F(g^J8_u58Pqbxse*{G|HW3G<&edEFa
?yNGxN_c8*!y)iwb85}3q}Ru`ViNZaXwp0Vd>$(Pn^@W=^Y*i;V=Dib46aa|uVl-e+RvE_X9x5ra7kJ5dY+LHpx~8%Y<cIS!N%K-
W}cR+NZF-crf`O+iB>|DWcG@oQpllvscrvPO9e|@(YY}mCFJK?nG^qrRQigo{p5se8;GP67^a{)UQ;|rNe428=Bix{p4y!_C0GHi
6w0e`GbYPph#v__dzY1j6Zz30<=+4r?hKzMt!zo)>lw|~A}NzsE-#wf{{p{-Qr0BVD;`H+op#XFR8~&+h<e0JT91oDoBeT?oWo${
0#lj}zvnIyzlwB_4YGD=Es@sx=*PHDVXTjCBiYVChWpO^F5}B4djF-Km6IEhkmf0ME*)i_ceMv#{J1r7|J8`kVjl+Nm|ch$bTldv
^;va1Y+?4q*pg)XA7ECXkT7J>Tal8-o~m8>>;Sk4?$urb8?g}i;if~IX7h#S!9M4gkJDCXx*bWaDHc@dQgzXARijSqF_<x_uG3PZ
elyu@AKK0V_C$QKw%~MKWHwV34tLINTiVNW!-A0mK4H@wQ{C1D0ogBqRDi2rtMSkS_(Sm0_RG`1;<ZHoAex#T5-;Yo#_Qi*c_8v3
;l+mPQa{C%_!x111_ZF?RXj8FM<qzMMqOB94%6l~RUnQP%W4l;4y?>bu~>xA^oD)&TChJV_fj-P@(Q2%`^aW`0w^wN%|j2|Db$gK
?C|+X&nj2(4cHOY$N?!eGK+Vn^EocZ>y5Q5YkMo1So3Jx4R9Wwg9~Boe5>Pk;$Rm}b0`lIDsTjYVE1{q(dAQ|UFm^7MxZ7uA*}<}
_ZXFFub}57EWuUHECIJz!}~L>M&gnWY(AE(x9804#=aA}DgC?2KqRo&T9r_oNcL30-C4rQQ)EAeFA+!Y@}I+5c0JZFl+t+cK%$l@
i9EE~C`eD`0q%}g1A6>wyE6JGw<lMk@0u^R@H%2lo&cK9wp`TE0?s}oij=9<No2(O*xCvfHECgetg7E##6(7Isyy{7d_xVjPfB}$
f{eA<LUj3UWwO<vB8vl*XRi*d3<E=D4Pi=s`lwy1j|epcYOb?c5g8N4;9k?+<-ZP<eg0`UW|o;Lhlv<Ai^2GUDFp#bn%Ir$zI)0Y
7n@TZE#;UG0t;GG!b>L53m#fs63Yc&%Rsxg)ce#J)jUT^ae?Ml+#bVku!syBd2lRHlOhOzCZF;yrRU>+xR*>9b8|Ha87NHQt~18>
0w|0l{&cqgD>#45JC!j{B~lUh0Z^rzgm|iTY<EKV+9<7xO2j_GN~^euF*fQ~ZC|ikoTGtE5GR7tfHfht1F4phc*Yx?(-904YNH=y
`^oIoY#QR{$Y~hy=MT{`4bRBh#C13vZm2?|LnjVJ@#RFvg<LAkb*I-oV>cEKpLH-Y8%Op6Wn@v{xLq6rN`jf$ZytXWaWDg<)gQ@*
{{Lf!aHjNw@-u^QsMFXr$+?o|UwKTYKzh$l;gM;u=$<O!!?W)Gh*i$*p0_v1(jz?e6}6Sn+h_97t4PJz72Z&dfV`Z-auWU^LZs01
VpSIf9(&RoKL`1B<kjn_eKHh2D=5FONBj*C@5^adqymiqbV=A)*hKU8!xedtCgBbrnHukk>^r_*vW22~U?zg8JQ-jC+yUmIN7^2p
1Xc4WOh@r0k0qgzPZAt3>{-R3kE9&>;B2ZL4XGdK#xt=l6=9PZBU#r$eQP`-I1ummUPAoL^)1fHVOIFq2uU}xks>~G{_*<OuAXg>
fS7>B=zc&t(w6QCgulAsY7fPm&ru$Jo^eaeX!qQ;Vfj(}Q`5MADOLR1XlN@mx4>>r+c`NP?PArg$OpoP2bFsYAdklHSI;m;;<G5N
=rk8|FgyaCUJ0&qI?KjX^NsOS^J)6LNL)7LstIAoQLD6fp;5SRb*YB^9Vl(4lySMcR%VzdccW8sPt9P1;s>M)b`TmAL>qju_-SF`
ZLNVKWEdFM&Wx|P>}<aYYR+CFE;+{O>`92`D=b=5Lk5g`^r>gP_tWwqy&a_d(4L4(A;Eui`QG24?F4!|3_>9p&M!ieM^ReWUV$)3
lLnxD8m|c*M0qvVezX0szmWN)HJ1#h)3+OVo$=1bwr)f2kR65?=p<g0Hg2Qxk7|t;;ey8EL%u9Vm@mc5Kj~v_@!KU$mweI1#WYx7
J@S+pNm0ftFoD(>Y8Xc*M?Fv|!dnx4_>v?<ENS4l)Fv}DD+|vy*4t8XRQs%ZvWYzn(nMm2X;2#DjBlz2n=XQQ>?x^7$(~_%jiNzZ
_NOn;giGMshW7c8KC@{cK+g~3#tUyt|C9HL;)8anwQ6QE7R*-Sm|i5djm6B3k446{>O~6@t|&!oSQ@K{|G4&l&`Gd_r?Ei;(bx|P
H!7H*Gy^N}%4A8s28o{BgJC~Ulh}__GJ??=#e~)~$pS8Z+y3BR`XF@9rO*SM-7|(~864~kryKkA6x3AM4Ip06p8<?1%zfbI3rB1-
#z7^-u-!r)3q4?4)37wi^c%KZs~v@#C$~9lZZ~(|6gjdzxmZcE7amw1qUBPO-o2<IUo7Yl$h(y6l*uq>>ulso{Uj@qvcMfXkv@04
+J{avln?wVx}r*9ML9L>Bw1CTB_8dOX`UQRjKus##RjxEs%zN5RC*9*OmjxOcf3@35ii6(Y%3+VlQJRylpJ!aE;E!zX1+ZIqU|+6
mLx1>cgWg_(FDLf795;|#e%U-7SCd^cUcRNEo%QDnBFlMNY`C?jUG(9?`uB7N7F;a&@uK59w6w+=b@==6e)|95M_MRTq9xR;zN^5
3Fa*kt;trlr0#O$qN;_793ARQi@zw(PtAb=Wt{613(AmUCW>vA&oxo3VmR2gz5g5?i5wsqZi|=TnNRge5vsnYX(E|028ve41Lh{C
O4E4cGRrUolfkP5Q^^*fA<&tL5&pW--mK`83ZN`Y@?W;imQc*xyHQUzqU1e+3;6b(abCV&=0;F1sL|VNov6>*JY-IqK6VURual>J
n~lb)^3aY`ewa_foJW!}wB9xB>kmW<4NC<?dYCjcD1?(gqudHw<==rBu15+kIZzF_>>uN~ChmyBfs)D!>qJ+H<B$W`Ok*5AESW4Y
6h7}iFCjOX=*OQO-6Gs$!@$?=?jdv$h6%?VknQrHq7#M>o5H?XmM}>j^Nkm&EukB(`$7BAnIrx^XS~qCc9|4}=2<U_S<RO%R_n+v
H#9kPj(nvn&cT-psb(kPpN-W44Cr%$oXyZepTCb}tfyycHI#@K*6P;XWn5+STLg2p;B15xIO|hx4i|()v&SL)9AAIk+CT<7z7U9r
$*IQ!?C3s=Or~}5uoUWftZ?Ynl7|Zo1xD)VWNS}C9dfevRmpbJHO6!r#>Ubgc70?YOT=}MD?FCFHbQE}SWFr+_%i#f5QRMwSY)RF
1m3spdkZq<VBB?$_`~N>S9+!$ZL^|ikf!%8<Ye-+CRaO|O9M!6Sskii*3}YFbLjTj&DN*nt_KTG-3nmH+?`<WT^~50Z1XO3Re$nx
?9{oNZ-j!Upjh-Vc9{nz+^_-77fCM$J7(l^Jr%g9aeGvcPw2mKsQ{qmAZzgD50YUn&=**hVPZG!N&i~+{unbf$>T;GKuY1*|B!#(
pAR1U6+(}qPfUPvrf~edHxzi{rZ<PP=wNrD7*zvPUPKKc3W9~JSW8U8K}^S1HoivG(!!OV&z7)=cFAAN7R?G0qO+;`O;*+f|H{&<
>NlrL$htLTIs04ob=0fFx^AkhZ0IOg{Kd0BOp>wnJF-h{)EC&jb7$lLU+Lms0w!-`g^RRlQ>Q10=YsSbR}8r}?EgQX5mC<(h2IEm
X2+gX2g}OkvG{jcJ$5?FD4MFwFYyQZ??{o-PCaA9mZ7>&e7oUIEYKs5C%+WNggN0_l{K`gRxNS!*LhQ3xobM9U19Xa7nKFFjtn<~
O0CI4|2^jF_dMtT1Pj<8jMqm<_m5vzY&a~;t2U&`KJcio?lq`^|3{Y5AD@o9;MFs`OP8RI!vg+1aqk`wI6M*<gPaS!Am3jU^SDhF
&Av05J=TIU<B}yk#7n57a8h)?u4r>i+JgEyixYewW3z5#2o%w0T!AW>)7+T~xOY4ND~1LdJz$V(ySJ(kEWDEMzml?>_r+ZUVXV?J
5^>9-KAw6yu60YZv&xPQaPZK4$_(mtOTqw~<wd-K-BbEM>>-S36VIxdunge$kpk;7ibJCmdj2<4liLqfBc+PAxF%5^JwNP}H7hj6
V<c@XlFX&rs!=*elsKQ00TMIh8QeX#JPVE^TCz(kKf+hOkIeKsvCAgL2fQN>lK69f(E(@32Y-OKMskRVyvL#ctxnzf$uxwjU7X88
s{(}$_MBs2M5g7CaT{VAsRic<=YLNZ71O4sU^@VYO{{xYSYX3bWO!(IlyOSK;YTbsKt`f-KwQ3Q7#u~ckA-BwdAaDn%2HJUlPds_
!-r&UrwTV4K8K>>IX@P<h29&BpAV2gvDRdNG<H<`xt}SZiQW!FiB8*!&{_QFNG*mQ1ds^CE`jA6F_OoT6u}Uxxo*(KIf;RX$92(B
8LK0sr!5}9wP`&T-pK12QaM+Q>HL$Tn!no_L5l$%el2588c;r;$uJo)?)}YCn!}T;lcwI#=nQ8B9;e=iTcsi#jQw-lbz!NCZX|c?
RVWc}-dAqV`jo~sXE3*8Z~#<UTKy_c`YGrbjj{zCE^cgB^sT6`wse$4*>FH3{&k2Cb4nK&hhR;qX)rsI`o8<CtL$6!=vh1#fCB*N
m;Hfd;u0U}mJ?+#Kum*n#}N};wI<>~@mTvtm&sIHboy^gboBet%t#OL0$3ElBZFn8J-`_ylv9e^xg?LRsg`%8K4+Q=>EED}6p4RS
|1gZ_^H`;kT**6^V2%@Flfh0d*Rw<04erFG3l~8wFY55LWG#DGEv>5p4{ZlgH*<02s9R*rlfleC7P0kl98g`<KQK!_0_AJFOE5ie
p1K@0R%!9hS!Z*8YRob4Ceh75T#mN#@vUqx&j>nU;w91#{4Y{6Xf50WVY4AxG3Z?&@hEv(Jum<2CS!&g>WjS&PaQq-9fcTeZI#?X
NeBB}aj?BcNMh=n^dnNiD?&X$zF{Y+3cwU!MXM^hx#vN=I60A0h5UiL&)f<7F1__Ald;84X5LWJ(4>0%>gaCel#8FHy;c?i*HO<(
+)f}|E5pf&ACavzDy`oCz;uS6-=qVHz0pcB=L@Nf2?PFXr!{?b^1p0tL`IvxjL>r4z-wXu6*9(w$nDL$tlOyd3khW)`@!_Vat)q9
r9s8t&kSoC3tupXxlTO2>DaHJfyv!`tCPXOcM6HXPW0n`<?Hw*k{AlFOCOd{YTf@H8mD=PAF)`-hiQK~Ay(`7iyyC$6fcq63*m4h
TFnwXXO1ACxI0zNGK{7@YtAGQjc*Lr_#K8&5qrHKPL#VW2BE8CXija2#MHbPuU13=rCH5b#rpNqp&4*qncJr*o(qtMS^V_bUzYD{
ObnNb|EH{=^Mn1DRqb`_RFPX<m}|s+)Sm2`X#IQxCU|yGjyG#`NAWQ0QT{zM*p|Rz?X3~V0v*1Wu(^<hKhJw){mt3!=>tmDRk?IJ
yJPF>!JG5+%`<*-^6u8yIOzc>F^KS(_Fctc4UDNU*)XyEch)|aV~(F|agv;8YCl;^IwgcjEjc7oU-ALpy++tQ%P{K2Yi5x!m~;VR
a25A*c<Ss3@HPmumx~*iNF<9!JhR;ye{w-z-b(IaF)AM}u0N3J+9e`JR5;1!784V4e{=C>L^DOlB_LPFDU5raadf&C<$W*g#|U3Z
N<O#wlAgrHju{)IApu$CQ6~&<DEn}BxF|F_D|%pi*c)!g0b^2=4D7B7cv)Y=2W6q$#91sth$Cj|EKQ)$S7Iw9RL8e1n#n2y{|d}U
bfMeEz{=wZ@~X>{>MTt>hnK_31{5EGH^)rgVK&(i59uf6fg-(}T?$s+&+)nkA6!~4N1w?~-xxItAZ#Mi7N$RmzS^&F{k{z2M$!&V
r%hb~O})TA$6hlga4Kz4Q&s|r;+GoKPLL2!Fi-}zJqM+0rhybLLLhaxuU~U2elx*}7~rKm45q`Oqt-4dFi^UJw|x|tT4I0hk&V1E
Eu8Mg&A4c9=}GDM+R&Q&+KVBkZHlv57m^oiCPCb>Kt%OiC$3N^_(ZCyQ`569ZgpSgr#pp;r`MXvy#|!R?E=~<-=)IYusDL(+$Ea3
y~L8AVPE76MX`Fo9sKTY?KdX1eZ3Ldt20ZD)o)}Q+f{q3AamZ54Ln;N(E^U*GfRyrB>IkB%sD05dthrLQ&a+mWD+-yqPmt$`P|!t
to^Fv5<<9&$=~G|r)K7p3is$7|12RHbVmnuT0F)6q6IM0-+EZ2NAbBX8<7xCJHO}mGuV}oNXqKWu;@!?H-LOz`~h>{m-G#7p-j`S
p`wm78(kFA)pcqkX>@mGTZ>eB52CUN1U3lWFBN*gdW@#8<=c3PXDvQT5+WeD@LgN->qZpv-<SB+8U!`;^OTVZqbulMKH*xYkcx1}
7M>SX*DMG1eNU^Hsd`@~9$@@1o&HL{aD990)R^A;+8hyLG&58enyzqh{uss}cbeUA2HfL@7^i)l+{UO?bfP!QNPE{jhl8N}lN$Y)
mcz?h!jQOsZS4jdk#25uRit5@pJES=JcOp+egm5AWumq_PrY5j6_DGP=CQ@t-?gZ<lq<@q2m|S5Uj>bb$q!*&KX8?j1^iMvcaywL
<@(qeWO+n4ZM<a#bN{z4GOG!zN0w?<xqp|w&g6H@7Jr?Ma+srM#&BR%X&RG{+!+nFtR(`rMKN#(STBxbS0lSYesy0a*Wb6gY*Ps_
a(nHnr)=hdjks*8oP0VcqQe{WS+hkzlvmF5VjC==dW}CHi0|}WNOieV(TMtb1xiYC5I5mbyA)iJjzIn`k-?e5iM0I{wAzwc$Qmxk
ime#zM`y|%@ex8Pv=QO%-(7d%NGZfz$7A<ac?8JEI>KG}-^pclY%eq&WS5c<RS-KtGn0T%>FQDz+P8=CrSyag;x60F3-=Abe{QbX
p2}d7Ys{>y{rD>U9l7e&4}P}UDVnd+vzRONi&h2xamoy=&B%p)IvcYU<S1wLx{erq%j{q}eD2!2V~1p--Zru21|TefBC0a)imUQW
9H}qh8>1NKcs6@16YX?V2(7@XTXo?)n9g0;B2#nX!CoeHFR0i%v*#cVDMOI+$67Xe7&0xIAqnbur`#7}K3Mk8DgkcN%(T`t9%Cd)
q^b=fL{{V8Hw{%^H1k_OOYEdd;v`<KO!`vBe;n%2Cj7Bz?Pqx<H5d~t!`8)<Zu}X8sNX5{ce+^*&=fM0e_1g7@Ou32E-xMB{iN3j
qHX$^>o5<SPkfEGBsiJ8;zo{|g^27I*O19;W?Y%OHMGMJ!xP<^;J1cyR9vvA!mI`skw8}Zofwo^mJ=)JI8q1f>W@yApU~S9gv@aH
{0bLC;H9llDm%+GTHsi~{USUKbZ<X($N0@@XQTo=-RU<?rQ^Y+x9C~&`9D!KS=;U-GcH$YmG>cz&R&c1`HHKdjTV#)o>yvM=Sh9l
a1;6GB?Eliv2XHg(OqeVRHezgVf)?T1xaNwW1+?raG}A;E1T%EWtfAT8vFYfdhQ1l1_b^CG$yv7hfSZ$!VG`&2W^@hPj~?2q>>j4
Bo*eS8DEM-nq>;69%w8`7?0Mc%mb`y)l~hH0CUfVC!Rpf6|1G*sxBx!KG3M`HgB<ln*Pj0;LN;+kItf1smE%);^?yq4BC<5QFVe@
g+(6_N37jX9d@Ry)oafi==A!Oz=Vcc)-A7U$#%i#>H{#mRCI6-N0g%)2H;R8+Q2ft$_*98F%%^?>(ry4?9zhSflf@N_gKDN=JC9~
PaJkPYkPH~W?Do+6S|boCYZ*c78KX)e846D^}sVmOEGZ?*r%w@Ou1ne!n$*9os^~)+iA`(JO;2p82QWcpy>6=inEBv2eH3Sa936u
<<xT_*^Os;A|U1~1OVQ8%aIfu_pu>Hy)XiYjwo18(vm`d>iP(4LngFYbK+_2H{xaN#=!2|U<db2m>oJSH$4&rL#PB??S8@{Igaf*
wIN<R5s0b+NBB9l=i@nGo0UzLMJjO3cO(X-Q#RtF5~ogm?(&m|_g|$eK)rD}Rp~G4t*%;5^B|pSuVyx}!CKKYtBx~u1Xs+v>(&dm
5{W5h0FQVw)$&A{L?Z8Trj=r~_;fNWW<z4IQ8O~ngbZf@w9W7O4LVW0!>VpZ9Di0Jgcb4cF6S(FAiLlTt7TN<U%S6B<x|m{y66=?
2ZV|1Jnep>82`KGFY-S8b3=xFV1g{8MxH-8oUt5xf(Id(-B~$3|7WkI&YG&H+baX(s|DhJC9>_p)*+o*3=hiEe~Tdxx-Dc^-s-$-
8e&e;qp)7)JT;d5MuGQ3a?NuQz%M{fvKqZ;2pCeY9DCVr%&6*M^Ke1}%un}x7{zVET6w9pQm}uDu{$svV7f3Tb}cQcBaWFTeZiBF
t3?s`VlFk6?Gt{5eJEyTNjGZag@)MQIX{}_o13Yn1>?0f9NT%c9v=>?A%GREE=ADeZS7iPMtLsZ_5@?CV^2S(j7=9b0!M#-;2(&Y
hwIcmQLgQ~<Qry>{p9+(ak?TK12p~Mqn+N*=lIj;iM%vL0|@iCb}No0Y54f#eA-VW{K%lTpcZh5BW173L-10VA-r^PU6@*rC|s0w
?W(+*59&_Oj#7Z?a)=3*Py0F~;sxfmY{6z<phvsCE3P#A%Mr%n4q*>Bd@W2ap)y21k3MD17!7cd5~;I^#H@z>obwXxL316(dfJOv
y5B_}NrLY*>UQH`4jAZL<<&v$O<+y5AmY6RP(W=5MQ#Q^4`#+WU|_fYpjKAenp#j;5u%l9`g%Ll4a{-R`t5#|eLUG|=A>|8bJX6O
c7pfBn5;sS?_cOZ+^GLh4Yjn9SsKO}>6^o39Hl9ni0_hx)llp+l#IQyO;1r&e3bQuKZp*=_jbKg8>C@zwlMbc9CCa*SVQaygP)n(
sw-x)*yu^5wOxo)a<ZbNdE}b&4-5_RX$pO?Ih{WMcRW=8wp@74g*wW0I5rbD8+~(-d|wn=I7mb%n~zb5vv~8t6USe{D-fq|;)t&c
K_&;}YA$3PH=YTF2=istwN`n$ES+!d+c?|3Hc$W3vBrsL6Cb?MHW9}I{D4_?rA&D!IlBKpD5*kWv+^x1(TZ<R!yWN60x6|^KJy}m
PvdeQpjyo?ZrNe{dEn0ryRCLJH-_5JJA(mkLZllgLpV=K`JrWeo<(ma|M-<oi(FtO;34b-8-m-)$Xh~J{x=GYFnSH`;@)I$@m#i_
r4?R3jkDGea-@Yb%o5`|ll-J%V?PD!#<!A8+-@VU*Csv29G*B>x-rF&R#?_t$eNx3?@xa5vsHPh!Zt73hH5qwhTyU6QWo}+P>D$T
>_JasTC5b4o8Td>muKiUIhLV+H7y5$smZLo`Zbg(%&juWUmCCfM}SKf3$a0vn6SU*uF<G0$s-Sr3thFLb_HZ)7S9aOU_Kgx5T<N?
F(mzHGGvdf00$iX<<>8{oHQrTqus`Z9-9zVZxkG|jdA<Wt9qFA32&5ho{PN3e-X{`s(#j{eurJExSGdHJxUofPc$uTMtY&rp9Dr^
ojm~U@sal@!geUsEYIEd5^ra8n*kGTKOXcppgHe_@DC<C3A=XKgkHD@z~x@CvQ+GF(3KaW@e*;0PFOuzC03?Lvn_qoL$2q41sK@R
7!P`wX)kAb?Z)Iz4up&r<C~~Ai-ziiasGq~UXnnts?Mp6&e_S7G8mz4r0uHHUQ|Pc<q0RO<QsgT<wr6`Oc%U{jG8Yjjh-m<wvMe(
EX77VtA8E;ou(y5;U)Y6C(PPNzb${Xzj#O4<h&@W{SOTD5|eYbGyk8``l9P|PAqrf=j!C7)Be2X>ucp<SWmgPKnwT|Vd@jOkgTuc
>sh^}cMcw-C%wl5)HeN%#H4RLeCY^(<QE5t3R;|VDs`YBYNFm!cjYQ#MTB*FX19t$D!a#&kp|AEDxA?rIq1;6Mzf~&fAkza`6M=I
wc~li=?0{cI$vnCawKFbMNy;ILn2QGH|q%H_03CNobohce4V+7t+oz2cNh8VN$pB9^4df?o{7B`XUlIPDma7j2$!i`yz^(%jt1jr
70}M>LpF$;T_aHH)oiU#18p^jA!7H)QZb*&Vx#Gq3JVAtJ$o!TWL&0V2_-QjRZxc8;ST~7XvSL8P(^T-zOf<6I5x}(w_!ZiDNXf{
7o9*+JS@=v+cB?<{!)+>fHE1$^yWu14&3Zjw+Gu$Q~v`@FB9*UBr^YoX5y`q?ySOk%4yAh^xqqf34=MAn<gShC9DOvEdkX7N%`NC
Wi~2{<a#`+<^p7vU?c6I<b%g@7L{gmQI@$Jtn-}a;njSh;>^bK89maAdL-dj`8j6e^5J>93W=SAlc{{AK+J1LC&9PNDHdu4S~hmq
wL-cXR}zqh+_=jrt+A|j4s=|Np?MJUmD2{V*yQ(&&qe9Q6aFfuV>kp=v9jgzi-*%@n;Ay7B2Oc-Tbc=_Fq53o`XAlP3Aq8!IFQHy
v|sd-|8;l-zor&)9xX@@nu`-nsMnwUD%SwauuA~$`bNdP-w{q<19pa*`<2zXHe0?ofneF@F!f>{-PIr??#C0-Ec8jiv8yTU2Fiie
#u>lDhv)f!!Bm>eMIe=HS=CnarfzRDzXteKWo_3u3!c6BmMJpZZ$K;2QiWf3dCt_Av-F_=K|9hI&K92*nwARgb=T-pR)OffLuNXo
S%PK(q20Z?YAJ>~2aSR1oDNvsFLC!cS7j=tKjFDv;wWP_@GuEZ*!t1_i`Dl{>w-_-DCWjkkj9*iS;hH*O<_vOa1?YAuii<y$7S!5
y~z<dSv3!}r-Km_MK6J$oY)F$ax%8T)x`r$8FHo`&xJwOo>WH4208jK=1D3Tqhm@f20<C924C9}Wk$PoosUJk$%uJ0%6*hnoAox-
Oy@!IY9O>3VMLbpLShfZtU!gbU>o-LJRIqthpLm@8t9k+we}}HoqVkrGK)B~Qk9$Y%LTNvw&O1x%0hK!Kwd$aX+zj6Z=2?(2`*n_
qf<$RBrey%QF_Fv!dV{spxHk(m;BVkb?A^O5E>}JEz?L9BA$YlSA1;@4^rGqrP+&uY}6vJxO15rk5QWm?yy6ksD8k}Ui^msPzi(L
oM)$zbtsRWjsa_>L=&de9#kkCZk_-6LGyMfc52O46$}qJiw6N=hlSaYmguxXYp>HAXhEIL`nLxdjtE|}tSkk7`%L?a{+=JY;y3Wi
U*1%@^M55%#XBj><zRdu6Pyccn-`-G%=J2Y%S)<jC^EC5n?%)B7SpfpF+g%oJiMTbqv=p9&s+*7%j>rJe?7J}DF1ZU5In~Cv%)MH
7b}a3$N#S5o81G(Wj{br(WxLWa8jk|g*8wbiUE3K?aNxDTNsXqZP!-+(E@HYguc6Bq_$7kJSBxe^a)(BOiD|~n#v{6KcI#$2KS;Y
Y%sOVOKzyz^~50=1Jou;O_oGOP7uRNp2Ue5y!&g|#B+teP|s}oJohc!;8lzWK)8bfrp8L7PM_+pi0Kv!W~TLWV048oD-8y-gBRPw
>}EyUkZMkIjFQ<Z)+%Xl3+^R^bD!9KpB&E3G-a1rczB2bNgsVAQ4Q;4*FC(k{E(++=d|xO6PtrZ=wfLHE{XAKGz_^EcFGtm=~s;r
7RiOu=jqzB_u<31<V_+bfnc;N6~b<`!;TmAJE`|YyoYyl;iJEGdUZ}J%j68iLXr`QY3D~f9lB^Bc7#nE+Q|8oatjgBIwetJ^dI%!
Jn|eHGp-tMMO*r%e=8nS-6_d^4_GZtCi^-#oD{Qf#D6*Hku%^9B_#ipr|nN>{GG1IKp5S+Gg4bf0^y(Av0Zvj+L~@22M9}ztoI41
#2bY3u0S)gCw7TPzOP6gq+e4=<H8gqxwrPy1<oB#DBpHpudK94=Jv~^GZrb0E_{$!b;Hu3j)0-1V(Y%vh{(M*aM-<jjZhpk&kG%f
-^CB7S%{d6l-6R_Ip&_X6rh7Vh;Udf<?PimK`Tjschl*)4eM@L0vO1+C_6cR9+mZ)qwhLuj<U$YM%g|`Q1X|Je~0o=2tg+BC?$cl
#$*n~ytw$cxOcBOQ%%e~g;yz;u8v^0c2c0u2fNCt;GZruB_v*XPl0Aj{Fv1Xt&%BAYi!-(**%h$3_F<VT|nYLcN}$GlZu3wqM|59
Py9$c5ApD~{3{0Bj(@OWQ@__;3#&p&PMEN$azgn&rIoVPNR$EBLR+H2mF1<vUArw?*b5}8Wsn_U+gQ1<fHn99h7DD7CmLKm?GPw>
AQ;26DY0UP*sp=gLn>)PE;QD$=kJa$mf7cG2OX|jl|di60XiCzlPQ?`C@%|scbmhst<@MI%Qmf_pVwwv8GJdsjh1JG=CtoVrQHO<
?7!H#_1#blKwomNn_b*tskO$yDG;$1qQy<PcT5VZN`hgUPT*)s+n-J*YaAgwXm)fv&!QmEh$SQi?Ce+<#<~Z_GPaf!bVceT(m>@&
tnyZX(}iSH{9x`};lNZrUHg1qGjPyZz`P=+r6jV&W%9EvqwcJZ^EFsn6?ow|fPLtVu_z*`k;jws`mXLGmDgr+*i>68gLQx6l|sSP
``lo*cQa|cS{03dVabfSGs>c6YFk#@l&SC9Vj_CyZ);NS=!AmZ8jV*-*ZA1z+rfHTN81CcD66Sg4~+uAVm?*Fdzx*A&yXs)YQa|S
c+ZU|CKl=Xjwia>2rRe;mMzoRG93QKca^9kZ)lL-IiSm(!>i&@1;B<N$3!xoJx6KLg2@<Q;b{ZG%ck0OJLF1LKUnc<Vv@{2Ms!dt
$m&VZMK6l1|Np>6HjR;mvw3%X@%~V4L?i$+W>=mNIB&qg<lIIf_@;7iV4i1mo05%zs1X4olsZ(j+)rj!9be?W5qK6&YjB_~D~62~
c*fM>nz`{eSkFj!4JWOGG@<_3H4KB6lD05EnudlBW+^J|1yKok`A<s;HUI@m;CH4UYJV*n?ZxL`kYr0y=p@h-HA&g99#-q90&MFY
#xY}ve^t_FEF&{q1{}9Iq#jIt!I!HYx$4Rl8YNYuMg<2oH<zu`iH&G)VmI^ZC}LrG;2Se%5BS^zP@&&|TD(7lBo_nAE5Ryj7=O_D
?aoUV;def@_z*9`Tx8uCwXU(lmo&k6t3U`QAYB?wr&oII8j>rFLM$Y;HV6jfG`3;Cl=(Nu1BLHP(DawDS0R$8NqWk8EF0dTu;C0S
LP5v_h(!wuQFlII`Kl_B2YVSJi=VxCxjXeUnU<e0s8GW=J|3$1fzm8+3y%1|RX5QDnHstb1-Z}}W1n$WmbA^yAU}Y4|HHp3R)Lt*
zio1TaF39na#%FngcCBl3o<}&=wDe3vK>etM<}=ZI*fe+XI#kX%Jj~blDDv=kE1O}pQG16*%>fTAkfa&46$Ma<&d%zL2UIngKqr`
z1oE}P#<(z-b0rc4)}_(&{enK@_V+EKVTDyiRo|vV`fV9#OiS3I)cY94_#AwH)UY&)xGEmYte$h)oVW1mPiOjN_!;Mke{9A0xHYN
#;kP+i_G{RnH~@FECbN6*=-PHxRC!YJ(BDKpNdMWKn@UKIXnGdY%31VQ~)gxlJmr}bc$jCocOK=B?!BT5zfPAo|5=CQX?r!hpo;~
rP^*K9_CBUn|TPX<JxYmK)s31??1V4*6La{-k-YMMv}2Q*-|Q3bGB2#9{)yd@avC`7qT(m={`i1Vx#~xG}k0%sm=kW<%Ct>wf@y6
*(D56BcXazbPDgCGe=940(wnI+VOp*&j+(|Dfx$TE(32l-W|%aq*DGNIK!$d=={<_Cy`kU-t3Yk53T!~R(g%BF|gX&A8Q><Wf1+@
<Pk*PZnBHnVkoqULyQTiGJ%r?hg$%+*Ux>=_>N%~TPF}t%$}+&ew*7(B^l&0#)ct|f@J~mP&D>153bQZbjh$r?CHy5>$<KiG9)ee
V-~rh+AIPVg4*LO%R90>(rM-4;$(*7?YsdiqLQv0DRPa}@PtFde@5DKX_W4h^>2t&E|^|a97{;Y-WOS~#<8fUbbuEHbe=mB6r;~R
*zlUC%{l0h9xgnWwdWUc8?Xe1BozCdNvi!RAd99{5l)S(a1TC)DCP`0jbwAnU2#y{lwCIoKNm^F^(<(%j=N->p;?g8xua3Ku@mZL
oc>pylus7FIw@>ITPJ-JTnEHYAEp)O7{{XIcwmZQYtA=*5j*Tt?MyuTb3sOjni@rVU)5Yd9ve3XGw6-WH?KhaVoLa*r|$g=<NC;T
3y}ZruIgZOP0bP1Sj}@LHMd&{3Z*6RLc^#9)7ONrSS5ISIL=*R&|r3*=H4mwCnuP8ifOHPw!%a$Rh!zG@!6%BL_7MkPA@9|8@%OK
G`Pa?w2z3$#@RR^`!r2EiH#?>c5%h$I;=qc`0*<c2_1ZFlY5UqFyQ?BET)tJU_5}V7cO_W4jIW-Lv`bzoS7opjTn^71Q<C+(n`&w
Y7T=iQ*GTz=pqd28svkt4@|vtzrg8c7ZLVG;Y#5=6MfJ^LZtj2Zg)yR<b$iKz8)e?x&HoqHorq1E#Sj52wL+NSU(7u`1B_AEy52y
^!6G@%bSUiTmuPWiAz`G9xQ`J_Nx3R4En;hTP^rS@JC%>$RlpAR|0>Y*+!?w9Rcm`ioeu?hBR=td1V(N?^vz?ZYIw6!HxJIH4K3%
0qE;%JsIIs)-4cdNc?pDr8>?#DA-q8N%OXu_&DO%Y#N%%Z|&ZFz6d7+s}lfKE9it{sN<;JU*Q~H&|*Ev%G8`yBC^&i{%a$r{UMfJ
LGpsTXwcA17a-Qu-}h886>}{*bynL~V46{8Bu!y}-=Ew1RqC~#$?=fX-?~J=@o~zP?*ip8lYz(WEpypQzT)gVhZJV<XZ;KfS35g-
h2m~x&pxBJvADQ9YI6hJ4cpTSKTm6=y@wZsT)?xCuF^?J`|R%3wH>)IIB*&LBfSm&H37U^Rcm@Q<p;lU0FV<?iGeZJxV+C!4(r24
<N?I7WPEo@nH=B7-YqkV&&9pqs<A>Yp^{R<KCL?E2=3#t*$#NVm<xpaX8?iTE`5=I0+`z%bz$zgr%yWkX*c=bvRY_N?K}mZsT83<
BBm%dULn_yRvkzp1xUBYrf14=jRS;{xO}Mt1Ybf4=Z98;0OCy<HW_)1%Iix&Y*r8HEVdO>RUGL?c$9a|@uMh&<J~rT2mAm}96tm3
7$|g138^e9iD$s!ap%|~wQ4o0fRwF)_?N{4lFChF9*j&9NM5>x!yLe{r6csrFoo9Mw10|q1I*HlSPsigs>|r~`Br(Z`Euk(KFj$C
bCBqx?@S-LibpojV6HPavW>He_<k6p@wGj&3XwBz`>FVY_Pu|Sq$VU*+)l+<t+Rc2lX&yE`@LcA4)D0lwxXW4zYuN|X@)H5OXXy5
dR{T2d-BWykI)hEKL$t*<1f**uM{wH=x#uXB9UIhGcXD74CHxbVw*>RF_p41e`ty#cNkVNi@-eTqslUv2A764w!YWKM^EA5&(~V-
Qce7qY1&M<2Wbk|$OUuSp19~VgJrLMUS%)%b}6k0WP19PWSlneL<l>$VLo)3GGvD~q1hD39bb*FE*f`KIe`kM*VD)=gWaxx6c%@g
wy<hdJfwHhza{mW3Er#T<~_s8P0iN=n-)lHy)b6;(&5gnF;1KMJs=h~vDLI)6PkAY*t*#V6&mM5zOZ0;b@`!mldDK~PoC)@uwX6v
;yq4b24d=zF$g-!VCK%o^<Mp2XMmd<@_dJ9Xl{@yxYJt7q$QE-PS7C>6(ww-VIXx*&dpIb((C2TIK_GBDkqgR!-=1e<W-dyZSqBy
59lV4p8yq=X?@j}Tsnow2CT!r4Ufco3eWkDgC}`E!?n-9L}K>;Sw_=w)QGj=(W0%HePW$4o8y?ShZH@dg;n@Q>u#GW{`2IAur7U%
;`L91<Zrf8*PTyL35l00nn*jB5J6CW+?Kr1L~Vmht144~JL5;{w3E=l4_(Ly_B^=s7eBxNlrKu!-?7xk0i+*tG$)V%M>Sy>1s=Nx
5gqkZ*wDR_Ul4`RZOv;L!HMw>Yf#>&2mOBu0mW0+kCOW#Q0*ghC-C9E5MZb3Y(Hv`G?3Uj+kx6W$6vM2NG~o({dLyPUxhbehCv5%
39CDESfF#C6wgUP{-?JhZp;NLUDU#S-Msn?b&Crf+~OgANn5=f@!a6v7QNItS|Wr1<HRze5@pJ*d9DGIy#x5@GCLCdc{>NNfZKFv
@QQY60&30##Fc0W5Dfv-wzqag2bxsl-!=v^j9AG&ui>(?7-o9uKgLVw;>pr4bc4aa9M>B#SlD~OwcK@1<T|&}^>-1fx5uf;7Se5F
c2L_KI7b!Nnq`AIhJNJ4PtfXeKnm|K(*raksD8p4q9wi8Gx_((u_pOR^clCG-)W)^{i3M*4g%Fseq*Fnk_Dnt!t%DllXXg{uS@6>
zYWTjR!!F;O)qZaEll;tg_e@&LWPL)L89%@-@Cq<{s;KaS+IgSY+R@OSGzP^BguB2a`=S5jyld=5A{dErK=F6h*J52b2s58z(xX&
D^<UQh+vp!TxH*8)1whaq>s}YDfQz?iOiVq^}3M@MI;{3z#ciC;D~*npLa!Q+r&PofcYDD%9{$;pLcl!2+U*kVt}@*3ugsHY?Cx)
i>+6zz!B}f=<c)oIheL?Pb1>KI|IF={LK>D9zU;^DT}=?GH`o^5FjEC5=I~{r)O2|Yg|kjOv5}_{D>!oBw}2Azo|hyn14%b&#Jqp
Vsl^<mtppaijeNSIaV>Zp3E|jkHfI6ZBH#1=hc^5yka~G{qEn~ukD$!!4@j)tgBOTY6O}a0n$!R-^(yBT@%jZm}$+9FyH~rLzT7o
jsBS&sgF?vl<;nwNG$Vp<!)M1ups#wrQ7Dsv6nh$NxUExa}STUIaC)rf3BG@9}m;YWTKK1TU4NJmFDkOsdm=odnadxexGDB2p~%=
g{F4MMbY3Ym>%_H^V+EKLVs#rmW0E{P7h!(ye=0-;m&r8(ld<1YBZGyA|38>$@jX!7*z9@yHpIwSqsKVm3z{U_mh`pvE%dj4eQGZ
Xu2=oG^njFx!zn?DE-Lx#A3!13>N6Ze&IZX@tywPUA+$tu<3+9>K|p0R*0K#I(AGP%?=3cY}5zJc|u9q*zV6sUkpE!?Rw<Zfj<ka
Hv3}l9lAs2eP64;M0>1CGeooRbtfmTezZIADE}Q*VJj#{>GXh;rrkPq^dwxHn0p7aXjlWv{?`R13qs=)j(V-7FGMNyi8|b>1|9;$
tc9WS(tgo06lU_2KC9RBp+4i`zRMotFdGsm$>!g6{&t(d7OR!q0aZSBbWOmp%zW|<$3d*G(Sm=8JZCuqG(qC<;!uz`=6wTa6Dh-@
;{1IkL9Bt!cn{ui=3fp1y>P|>BEg431WwIct7;!_7?kAkTpl?|zG3w{NrVQ!@NWHHC1e{qoYX2}+W=~J-~5%Fn-xqxKI(=qY&Zkw
0x8t})1t%+n9=ZKAU}~7WD6oL;h$1g5-O8j=7E7Y|INu0Nq)v26)_tMg&w~qs120S<;y-aWMz!w7JSyvkGu&H30-T+6m|=Mb9r$v
A#YIx)DA%RQz#V7IE<|j_XQ3IA+gJd62SM2M@a+0RpA{bS7h7J+sI)!Oab(691J&rB*XK@z+=vT(kX=fgY?JjZ+R7^5O9Y-=q8IL
BA#V(=P@6UaMmLc<uYs&qobNy1oFmo7tPXixxF@>f`hP68P~A0a_A0HuW6FYK{;LJK%8}dCBW%1-cQdAlRPw#p33Z(Qy18Yc+7Bp
+%0xf(-fZYy$9Ay>xzaJD)F)I=#!Uj?aiHekNIrLT5hoj`>vn`5_orQjg%2vY)=g8^&2R75kocs5IS3x2VstAJ<QuCg4}-<&FJvm
H{*AMvqLV<nxnZ-rx4vu9LY?bG65<isX0to0<WT1tCo~@wE~UwGe((iiD3iV9bD*;`D)_GG5q0dv1quq&*q`{ngfg4nHk?pmyHO$
8)F|zP=P3A!4s>Ux3pdO>9fA0u72iMRP_A`-(a$(FvtXG(6b{+Kqkcm8%Knf^l9wFxiw9OHYWbtlu#SlMUk`d`G<XpSk{Yu+cG3g
Q3?Wz143b(IL0Ub#bCmby;S6Yb08rS4iw~n68)xrDv0(^#kaTUrd<p{?EBY_@sB@YK@09&30x|)=i<_(#0D*bvT;(7=Lwqb`#cQi
aD5+}5Y7+i3(I7JLilS?R5$){uQxKdr;*PKDt3IS*ql3tUapZG&!>t-7Z*D=>z`r<<-#AfZc^E4qtYU~7V&TsrGX{5b1~%>7x4Ex
3-reL3|SM<U#m3_59>zJQ!f1FeNVbXRC>|^SEOo){t&*`7$w(?rnom--z>wz6k=E$d(qd~nGfk^cA6Y&QrBmtz#fK|9*OQ2oj~ZE
SQ^JsAI#+k4!XkgFc;$4atu?=g&dkq!Z{b3A?EE%{>3-{aQS0?vDVq6&EE8yI<}1gU<F7q8rEm%Dh|5^BI=Pn&_p4%*#0IUJ};b7
lmcc5#6_G1-&umWQG8*MyKDY4GaAMFJc}p?(~l<?tU@=}t>zd;MP~?b+AA9?XSxPhBV9O%8&2HRvP;-~Ub|G{T`FztQp2=D`3LN!
&^4}*e<6A?VB_Q=`&kKC1|Ci3KIWc-8mZ6F5ItOC78?WpXxDmiiBTYO%c-QHg=+E8ldoD4KP!#R^dm;W1r9G0rWmfkZDxh^Npoap
zrgj{LSW(<-FUm4o9c(EIj6=naw#^rcGyI=Z~Uquve^@0JbF8V=Qo&)d#El`r4nrPXu_$<I$SWFAFDUZWK6SvI?0^R7(4)PcJXo}
e^sl|S*#NTOooaf1Ks>psP6wi6^;2(gIrgGd;VKAVh=k17fV!krV@N+6>KG+m+SpYsn-l{^wS}4ycwWIl!-?G>WkkMZ3T1uE-ptO
wUhv(#p*L)VdJG@lLuiBZLwB_QU{O0z{uyhuux}6dPU|Yps+q*ZWd4zy5h<IydabrEVKGVm&s=;1`h^AYI*Cekvk{DNdtU<7pO?*
`#o;yS=u0i?os)7-CGxfZ_^^2U~8N_XB>oWxh`>DdT11XTTix8aJ8|_pCH%YlVFH_xM<uG>#E#52pmO<sP@NfA-e6YDe5sS?dR>4
*km8@w9?N+fyU3c35T@e3>ek$J7s4i;S7~PRxJ6%Y@Qptt(1q7e#_GAg$b8TsI8nY>ECo*x7buo8U0kfm4fA)D9eef+Ci_=o8>57
<p8lBhlQCV&#%!Z1P3Xeikwx@1p60(5*Jm)#fQAe6`e;QYdp+c%BN3RfBB=ujXNig3;GP0K$@@4)*n4=9}J}`jBZBODRvz4Qv_|D
E)03+{0NnuQo;x8^W_enN8hoRNTblTlIJe*+5j^gTAeV-#iFRLwuj@KCo)6u^urERc-Op3tYxJqp@B6%Yy64|lk<h9+jISbm<7El
GM0`^zD0cc_`x~jh(iR`<Sn$;%xGoJiiK9+1J<(tnQ3IUb;m#|I=SA6TRegY%^Mg_oXXx|<T2QJ_e?Z5t>jsJfOY)_Q*B4O<dYIl
c(H*5C^Kr^UNEZ!3y4hk{D=Eorwy!m!of2y-Z-3e1F}M|0?!?U+($2gaYHU(l4)=4?CWc>DNjML`J0P+X~uG`$WZKt3gGTNg5OIc
|AD9N0+e?jq9x#I6AZ(Pf<t1Xxr+7pHG;lHLIXnaXz}$oLyjF^{1^_Cl~3LP5%m}}Ejlrh_lm-K#>^)eR@_OHphXzm+TOl@;rsib
V1Y)&_$=Ju9uxW*#0OZs2iYCZ|E}E{t_j%JSJ>9Xa6$<pB+4KElY30MF)&L8>+ufO%I`!ws>Kya*+w%zb2rD=IR=h<^HE)L(hOrK
(=(F<2~V;izs8%!ZVgn#{y5K=pe$7u{7gMXCKleX!>FiKaOsn~1Agqo@c=i9ngVBh(mzgldwPT=$<2-RR0kz7<W4UO#*~0$XN0|t
U6|NzQo?cPXiP%pfg9GRmeeQfjzm*jA#S`S;h~jxD#r;Cn~#5m;W*&br9VJg%th^k*zN3)fk3p}otj&ThS}B2Kj`+(V6UL7HQ{hK
19F1+jyfi6Go3pmJsWJk$ISMj=!l{ITcQAB3@Pnq)RX1}H*DIY<`5d_kCbO!X7LKz1b)KEns-Y8cZjz3b49vPapF+lJ4l{%Z*w(F
2MpU}$2anK(KP4Usyha>3icp^lUPy20~SgqB&4v$a4&Q6RXB&W=ynlf4^g>fp>Mn>8d;FRwW@9k<Uu~Q!XnBcp2f{1*EnQ`cE0Dj
6;7TXy)1x2`z6stvBsu!yrg`NQT#b%BAGB;h+EZP?xXd*Y<6}=h~C{8!GsHSO>|bEF9kMNS0l!_CO)?ezy^)&ttW5-Z8$G(H`sC<
n6@CBpvFephCFHwEh_^4hMCCYeBOZDDr<qGFy##%7N0OK*pm;56AAd)Qu7LJ@iRm-IoNS@7A!XIeKC`aLB2TT_46(}!llgQ8eRNq
t6A+^Xbl9kcvmokrO3hvy*MuD#K1#Q!)@mF(=M7wfO7v7FD9W>atmp@)t@2fHYqjls$nuwOgZ|yDm*a;q=$U!?e7%+tFQ8_A5hb(
S|4^Q*B&ROzQik)0XH3DN%=W9|B#~}+sTj+L|V!?1TT&r^`j86aY11R{=cM8=w*FR=52u@AgA)C#wsVN$}5i_&Ehf^6UCg`RyscH
azCcZ+;_q7iOW`tIW9*xN+YgFZwdWDssQiIrT_!u9mF=+_?(WUtX~wYJqzsY-(5j$-IPeLDZIF{-YIzAfoxRBS)#@HBycA&#<Ps-
(RyhN3@l+JptzIvHpi$B8dEI9^{Xg)WqjlG$cg6Fs^Iu`>HA?jNR~^aGc;X6F)F~nUr_KzUN7|1Z~a1h*gR<6+m3yCXsMzETec)q
4V4DKY5A;+@}NF#7Lc4@Wyt$k|1VpD(jhfYp*R&@ztB<7y%-ME_jY}8(>CD59uFvyj@Cqa*~5<3QWuS->30_Cxl$xBMYR#vtX}?y
$-ea~sS$A}i7t}xRQ1l?;3YP*F*gSRliK{ojV-usC`80-6e&_{;;;gh@mGYDRAxOJpK8L~Z}xHnKyDP6Vc`8$QpfskiH*1d@db$J
A(lkvHX@(o6$#iB)viY+p|99vY7=OhzjXbwkQ9}^C}D`(45^}z`ML!SIX9!*PDj#5#A{w!Z+2X4Y&|P8vd4e{0THD@4+~I;FurLF
Zo!<aV;YO6tPUCIRWUzY?_y2q$l1k3Xs6+!3bO)+>p)JySdAF?xGNqx!2MnDl!cB37S>Y*%2z<(7=c}{P%qTN|3lRiDa=LUG@txp
s%|%`cy`az%Xem}MEu2}LKBLpV<j3upz-4I>WN0dp#&S$t5HB;C1>X78Q`W+RV|A>R2j$rDm5>z8@*C%jZFh<*mL#|_>fm&fOt0x
!$<F|^~|BmG%>cLBURA7{=T}#(2ttbCg=P0dul2jF2<inJc0}z4s41P_3{6+ywn~J=8pKDtcNH|X02L>^NijZ1ugRITr}Xo8oE^%
Ir^NiNdV0i*@S(A(yToXy5VDDd?BsReg9coPk4-4$wE<|dJZ%7S?-GByj+XQ6ArUp1llpv76<-D>_VZUn_2ky<yIDu2=dQo7)}u5
J6k$c<b#R<A^1;}uBPra40)I`yv1e{`Z#K-Z%+O0sS0y%hDiylr#h4n6&JDPk8(Dl(Ki@+scLmb9bM9&o*=i$TKcpDxpil16Pdg3
Dhk3o`@Ck3JcvTDdG~&i7Y~g!oDHt_dwXe5$Z4p&gvHDQ#+Yze!{$VDlNYmcd|T*%rCS2N8GOp%OXBUB^k*D*o9F74dG*Sp1;txl
oAvq@x5N}0p>sK-*SP_6?TiuM%aJaJrI=+_oT?H)v0K*tApZmo#dr(#jwMQs9e4;{*u1aOsP))-1bnl76X^59a0y5a5maQ!>bD<T
i0PZ0q~unZg&}LO;~Qbb$W0vjeD;XYZ-=R4ME}*RFR)|u!ybo+Q7t?|C*!6*21eZ=XPt8ER*Hl1bp<<Fyv713$2+LPD#!uUytqU(
bdI235NR`UvjN3uHXz}D-`W&XTuqm2C8_Z3_SdCe(;u5j<AA?h_;8f==mpCB<<)vz6o*B=qwcT1SWJ=Y;NMe1#q$~n01@%a4%o+O
zHah?Am-~%(ki9Xmckf{<*-yQ+s#<xPB}2U(M!gmpfE-+P}MqMr*vmAggsWe57Ono3bf=(u3y~qlUCF7nyivGbyiLEOb6!+qC*A0
;Gc(N)_pCN<ctQI*M0mcY0bdqf|5O6L0fiX!Q}3qF|D=Y0wxHMFBtHKhn<zYodk_rS#nz?Vi=phF+fu*u^){H;`%i~eyUHL0(Ej4
MW8Ax$*m*4x=)J$nI#U#JU)k}X#}Gf%XAz5QW>Z0N>B!P$Rew&$jn-7vR!F6tX(TAi2RnZ5`jAUi{Bi!Hvj+U+9ed1I8cZ57ziqh
&foC8)7+6HQ@?8k&V6Q`(5T2tFq-%<OwXU?Xq1qA0#|I9f9-Zy7d#YV(i(K+LXbaE>7ox~a$$6bqs`Ns?%l|$n$$-j(~7n|1&^?O
NN8B=3YoBt5@uPGI5;1VoxbQbWb{c$d+2Nz7SL<ekxyC}NB?Bqfc@t@cFyNscx!pnD^&~9#;nUvp{SeP!m2gh6BL-#@hr*p^hi98
lRSZvFBK{ntlPVk4s<LTtfs>%NZeIRvKfx9P<Gsiyj5f6Z?fdsi;YWej(g&9FG~p98GLy+UwwZ|ZKZ|Te%)OP7meYD!dXED0-1L8
yZk2_qO!$SXv21l6BA!B7J_xk$Vks6yy)@t0vw3d+}fAe$HF7K=})H{#c%1>mPUgI3u#)5C2OT8!n^U+k1BNc_SNaD!}m!J5Xvx0
zxH#^;~lcdzMhLnxKJHwRU;S;hcC1Ee{{(o-PYL!Pkt<cv)l{f`GrbM6Z03{=!b3X3AF3v5wnlMt?J^o&{QIeap>v19FbwNWI2_#
pU_`L+YHQ)wsf%r@ulKq`yR2LF~G&b5;~M>Zu=iY>rIy@5|d7cau+?EZoj**y|QKa*!$Y@__SCbMlGM^xv}~|VE8lPg^D7Vd&TW%
^&lR{SMB62?NN1Zz9N(`&(L!Q)2yNb_2f%6A&Ret!9?>ZSSUsVlba=_aUscq9_0m;Mrc7c9T=>e@Mc<a55^GrHPzd}zh#eO4iZ<V
#w!2TaUjK4(uE}aIqNV-*c2VFNg*Q7ZiLYj91tz~J}1_n2`GaxnbPTx><)Vm8GML#7mgz?!U}IB<fY6N%GA7=z>rKW@6*kxsK9El
Bkdt+2dUPh+gDA1m?z{cv+lQ>wOSM8+$GPRS{>_7qVnY=_&XDNiQ~Qj(FaCM-RgjREH0BIi46{)W~kTtmvN4tUF@UceJs}<AwHxh
-n?ob95u_qbmVaCX?JXGWT@iqQn4@L1}~2Z2MBFk+QEA^aAv({C!jVvV~W*CdQ$_pw?G;NWEU<dSIb*q_W=48OYj7vE63uNY~i`p
Wj5d<o{zug(?%pgQ{Z@>g6W?zm#Y#K0Wf$C6vL|)QhX6odHO)=6mUmkguQ|9q|`?gI1h_z;(G5m109mjoun!qq4GX^x&##53D6)-
$TbW19mm`CGa7f<hjx3VukEHdWnOb+FIG%2bHcEEYY$F%cFgVfT?DE((e@k#f79~Z?z7IU8tZ#|_z@htVG_Z2+FamDcw-51R!vNU
uG6y14DX{`o;1<%bK(J1s?S$CRW_wr(COf77K2(Wc3s0D@kqSOvbRFtoeT7aJ=oM%6*NZjBRSd@fuUe~ZumXC!{$lgxUGEm8Ln?R
mbIX=IQJt}#hb+#yw9c!76cv0kYRK9|8Howg>F(Z8E7giggrZtv&CFIv@hiN$&N2z9w~sIZbSGW9m{B{%(`Sq-6p*QM>6<CQ{X=P
zdtp~Nr6=sLs3}PB6tX6l(hqMNiNj=xsTDLA+u2^Ilbs211R`=s`6p^5ry%Cyxky_o~-$Q3-E!mzDdXncOGO1_pPRJqLG)stdX4e
+K$s)QdH|FBDX^hn+P^Xw-6eU&Xah>SwZkn{~Pw==G&Aa@Bw|HY$~+B`&Kgq-`xOEYd%w?dt$k$7#7gs=t`kIbY?fE)s#_~d_a*a
Dl3LYc$B9JS?(8H@)41PsRS~$iNHF2IZ(yY<Tj=#qG;`jE5ONIaDxgVDV0dg@S=HpXjuge*S5h^Wq4Nxy}noVtP*fY*ku`)h@5l`
QC?zY_1c<r?40*oJsJ0%2G)^kKPdN~oY_WWH58iW1(m<}YuVKMJnR)oAn^abKQvFWu~s0BRIA><crlpN&|FrL{Nr3m3k#XhZDCg^
0npSx?*IbdVgp_1<;FqcKhnmciB1l=U84jl$w_}#OTB!JIhT_mk*`#{*Q_tA3sAFf2;%(rdZ3T^1cWfu=SzC{->iEw1wo=8T6hEH
yz%x3wTpP#`lSZ<{gWct5)OfDlmvRcAA*I?%lRzPgc<$1!E!wAkW>8($zoakQ2I@y)-Dg7qesW~+87V!PGetQkT<?zit#0UCfXpf
^if#$FmJMrlS0?X%ec92ND>k=PjAwAl$$oX(=Ipsc_Bn+q4azKeAi^tf9l5NnaF3DaJ=Gd73qjE5!A72OjrN5rp5*#;7PBDdH9oX
c9LrKDs6pib2!^_lg^vqzEwsu8PDPUm8Cb92M#Ij(NnS<MPCtj&vXx)0S|G3&o~aiM>+nJg?(0Nw=D%@OdGn5SgO!kCufi7LBm<>
$CF<xViH4^x?8*?P*W84Tn)E)@hTvndgocr0VS-kz_;DxDW`*HZeoljYtR3w=~)C!RL=r<vSwf^xj0UaxF)ugf=}N}9imkvesvbf
ocy>c7;R|4vi-4ZV|Ep{7k{!OC#I@3XVyidW(7x+rY6g5(nYk}BT*RA@n$&t%fZtr6dk^CdrM8G{mFD&jc#Zeh!Gp$1ru}!!>3RO
a%QyJ_plid87$6=J=$Q-|J_Kg4S;s{v<Y6qBBI^FQDSGwfRE;&%c=ddHT*IJ6uQ92HGqPbsT5&ur69yT`Ja6d$EeL~$P!wN{aNo{
AmcIFU1`XOS@ylGz64&eLPoudY}})IXAx~E_YooK*ML~r(LWvbnrTf?WI?da=z01VH1fD}dSJIm1JPY=;ddMZy{gpDPt&5pcp8`%
O3ISNaUJqwtpp<OEm(>pk?Sk^_lMGG?;MP%7QLHF#9-^Gsgn5lhOHGxkK!4(PA)KD(|*n2;Hz+=QMhTO6t=>Q5c4O!)y3Mc$+imy
+(wb*H=gBYMyQapnZHA3h=z*mSR5GEBizQ97hoPBNTVKo4>=bOGQTe1&RyH-v;!ks)NHcQ2}IQ-&sB@&b-fz_`tG6E7-<teT3*Tc
(^rgBcZQhC!T_QQ;FW(00z`>)5pUaszl(?SiS)bBWBQT5Pxv2Zw14(rh<|B5pe~GjJz2WwKgQmf2k{sf)seIDaTBE$dbU(?k`u=2
USp*_^MJdqp`_Z$7*!=ne1_nviQgtDCoIxRiU4*vzIm$DzX!0Uj)Vq2>xSZ`1`IF&tR2<F5%=?rMYl}r_}d9OztpiW4|oVt%3qLR
t~w{#e>c)<g16OOFtB!!$A8qc4BZYBl>t=4oa?0T?qc=Aeoc}Xepl=sX93rLmg*cihZW5*JH!vl!;$)CZd6n>eMankFyXQf3|wuP
vy4|0#^TYAzWiZ3pYEWOto%$Q8<2f>63}O7w}#7G*!XpPv3Fz=gew_DHdb~?${f@nEyzj*#hOP>DIrGIX!Pbj|Nqs%B328m#=8_=
*4mF~dV_@iGqIAtlFH1=pJ#+YDJ6A?_`QU~_GTDBHwl1=e-gyNqC>wlEhRuG!s>bVFB>-0#g=fQ+#2PS)Ub_~5R4q3Z}KS99CNB*
8JSRzl}H7>F15OXrONgMzpUubG*7RCifW}}E|C|5dDoc6s0u$88$z|E#K0XU{+=dBDYD=GBrp{FYq1-$4{=nBoXCR~{zg!GX!$7}
)0?-boc8;v+w;)5=3u8~lvGP%0gDfN^(Wh3xPG-!%sD>ZM70?H>z)lHkDCPV6Z(kmoEiAh`44jfDo6K?DGiWfXFuwkDXOaMbLw7s
!YM)<WuogYm5&o1Oyzb#JBH^nz08U0<q`(}zX(-RJFEyQRLWPGZ_KADYFduO3Flz!57%+}AS%ZdsACA3<&fRpu3|flUx<L7Q-C8Y
P8|;^3&fjqWYFR#W$YM8ZykmDb;5mESNiI>NUlRy_j9fi-E;4*=!y4$<)UipgB{?6COW|lAa*@{dckGuk5~igVvK+w%GW4KV0v3m
)WxMI4X3a2(O{oGtzl>Z95yz1$_$uF5u`aBl!=TPYc;36&g!kf)^~nkL=e5hvwHHxU57E8O2*e){kvJY<8xC6^f}E{uHqeFKsEo?
wFET6)bq@<l%&Uhn^w7_a%3$mhu{3WsKA5Y9@l4|^<R#3vqm28^R>+_4ZJ_?o)f%0GTH@W?HVX+vu%85o7lr6oqjwsaCTTB7mTjv
(g0Fw3YDRt_dXj=hM(-LT(D=a)vj0MNoO6gz{FhGqh2@uajkMMsE=%XC|As%jgU}eO8C(Mj_T}zH^ux>ZV0OtQ-ku*z&v6;Ff9&u
wBpm{<)K<;`7?n9LXy4DBrhP52WNf9=!oWf0Fmvbg{gndBGa{i0T|cm5T#13=6J9P%UfJN7|HCW8V4S{Z$d=LjKC~ZxXZ~dqCXHs
c)tLIx2t{GDw*W}PNGgbhCH?gpjbU*LdH;aFyEkpdGP9#N^z_fb=`xg_)45V3y$nyL=s2{wtbWepz0bgy#OImuDbjE=!IATIM0t4
5+|=zu<UNkm9Jzy!)B=kodmhY%c?=WAeZS5&kL`^u?tCV7{sbJUv<jYm$z0-F@@J+bSxBwN6iM?>W3M0#(Ua5UUPa7tm8FgkI(k#
5d!fey2~>vBm@*wFn_7Lse$;!0mckHVPIcK*rh5w_!?gJNN~Gn$nVJ?GFp2=7BM$xwMpg7JIYjCJ40fK>EOr?eh)FUbFihw&28|G
eq&|_gM^y~t6c%BHWJElcGFI3X5r!Q5H=f-9^i$-v7h_cxfOAg7^tAWw(fLAgc8Mb_=lm4%XjAQnn};i2>M7A<MWXw9DC88Se_c!
7>dDAr_@D4I!Tz9`x<F$F|nSkM({`+#HX>;y$;Pqe&Yw$KD=IZr56vj>f2h1k;$DcS|YI^%#*-%A?%yRH(%&p3ZV7_;6TDYy30!B
dg%!TaczG>D06t8s^W_!g^K><gidL{M`3@Yv&(k}uK2^Uo3Ws5$doxucB~{P1@~I80!)KoXVnRQa(H32Aq)?ipkDJ^m!twF2iat`
CfMgg!DEebt04Qws5sktmD&g5>)<(zl$R-YVgO;AXmURHawyRCk=+%3UpR(23+NFS{7_v;_X9jRp$ivREtQJ5EudBF+?y1Cb6rNL
{cEOrugh5h@=-i1AY@%-B1Te=UiP6!4Iv|MUQINwI7N&$80klDPOE!}4<w5SsxhyJC%EEG>By(A-4|6VCf1UY7(P}<;g-kv(^$U$
qJi@v+FYqStWk~M>i_^7YbSWNhu>ou2_tI)?;Yk-2WvaMF8>0+_X3p{`Z=jg_zw3FX(rv476ZP*90@u<g@GfU-z9*Xc6Vt5$<h@P
%hoM!EjdmYDN3OU?jd=^s_5xU^=x(2R+cRl1ug~^oUFQWKDA<JNkM*%lg-q~ri7o64a8_X9(Pok1e%O_A$z-JrMtOqfqY6Za>BMz
a2J%^xN8JxO5Dx0A;qHy)r0nDAJ-T>w!W@3Q3xJ&xFCa@g5Nb$hR=cAgvzzN49#>j@l?`Cnns$frld7Fn(yv?ZD0RXF%t<Wj>#|d
iI%u|mrQP|D|-!f3-qQYy3*>GNrkN6!pZl7;dYUAUs5T`&V6i!IzG6ISo5pP1ikq<!#}I?D{Ib$*^&S{2|AoZf>|!1UEB=(N!16c
?Pe#P7V^O@zg+{i8;pV)9yvkTok=yGdxYH2Syxl)8?kV}jNia$j|b`4E!a%p`A1rKTpII0e&jRmZP-i#XYK(I%PS{n-tX$Va9P9f
sa9ftW=D@1a$8N+%{?tu8(>9}iHt&wO))_@kQJyWBD{O=CjDvxLLEV{i3aOO;kfHGwXrOHsdZG`=T6m>8>QLuWPXJ^A~u4vlZM{#
Q9cEo;+wIRm)wwe;Tml0s5$<)Y`QG;$J;%?Y|KZUhOIoP8TWu_3lpavRf`quZ6-_<b9nUl(nL!uIn-Q72#uu)=|xyLf?3Rn*lk3S
OrQ1mKFh$ZK1SdeEJ`5!s`Y(;bxdw^6q#J;_`)*QP_&XVs(^}5HMRkv630P_TTc6e&d>lGdZ+S^x9c2I5G@q_aiTQ|mM@jDdpT57
VL@9PluBK=v*f@z0ecBcehD9!?DA|==KKE=t<Y<M$cgn1YsG?^{`rApWgrG93D8B&eC?NT*K=`};Z9dj6ZtMDNJI?C<z?N#i@GU-
F>?IqT%FjOCapU8P$bSmZ3{WmpQf4>8IDQyIZ*QGz0qxtR-;!9h@6d<3bk+weqG7qvg7qU0X|%E33KK+2Ja-Gv1za`j`_LWOf0w;
n*s~vrkxtt;TLV6Wy_fjDge6ei*Czdb&3bDOHVm)PEZXXy;)c1)|kY7NyvMz)ib$&<o<Jb9q(z}QvL@Xi{J(9L&iN$+;*47Bc!Rk
a_D|EPn2BrkaY&^kJY_%R2T#}9f|?cmctL?5;|$8CV=gGyp<$Tofl@=1UAT!4p-VQuCRjHA+E;6C8jQt+I%@G#b6coB+zCSw~U4P
<pxoYSO>@diKm&gq5V7)OiLQriC=ML*>W8Try|mHtc{aw>BbERJe|VvJz>Rvw}4lir)-182`XfvV-B+y&>_a{d4eD5==s*M-SW)W
i1|AvUW3J_AVBh&sRyK>61-|4=u?VeX{E^&d<qcQUox<?qxY0TYRLJbzKc;ZcjmEfbuGMPn(ba5Z~TMwa{@>t7lr`2olh)1xOu_Z
x`RhF4O~UR*`RF2v&#;{s+XV-K;N@-u3n``n({}nmEm6F1F^gSTdL!^4rU1=qzq!8?{?zwS;)=X+8hf-M8yZ)mp{IhEw<sd6d?fC
ILn|uPQKX>gWJV;dL?1V(4Tm4e_vPj5sSYVIZ5e_!v3<~-M+b)^Tns{X_^WXtjd(qm5HUB_3F;jqot)Lklaoh()7|!9XpSV-~wQi
4LSUKBu)wawSeAbMc=<0#=dn79YG8;mXc24^|3RijWd^mz2Ara*LSG2PY#cJ{&py#X1xWq4+q=%?~DmF79nrCevPX9(UtOjYLEn<
jW>5Pz^Cw@H@5quKNdThH&6GqlkZ1$nr-{9v(ZK8n1{*)!modf9#lS|KRqK1=y9m1T=fh>f;L5*6%vgVh>0Z*(82ri3@pp^Pf?)~
OddVKn%}jeVnMEZRVj>ja$c7Z2wO(k!ai_h@FMmf%7)Y_clDgg07-Xo(G9Q~zwfUoF)&ibAfPTN1A1xWZloyT*`8h0NGIA~u81G_
yg5l;!-=VzC~>yL;`<kD;-m&d16i9mW_U7XhGRpaadzA>osnno2)H+R)=7Cp)7mJ6nhhfN#Y)Z>in0Jvd6U6HsnWP%2zlF;#q2yN
`*C#?+53QTI_o_(nZk$psGoGlhQDE63nt4jbyZSP-#0Zx$y1KK_Ry-Osf&r;<klwUL23K6zMw&yGWpw;;tcbs*DiVW+r^2RVXFqp
#J*>cooO}s2<-56`Gvqi%C6ZLa88xYoJ}2=zBKyM#Q~MBw?g#uNKm4_|E76aT7eYJQd2BrhvXW~XwIo(%ie#92Y5+Ygg%z)xqK8f
&Cs(kE+6gZ(t~Mq8aTL8xu`K%j46QrG=5r-K@d8`gP|V~hB^fkaD@9L(RTx~MG;Vm!8MTPpLdnsCf3q;+#n%MCc_V?OHKPw*ioEy
Kin^bBv@-T<>wfAL{qar^=gUloN?jv0sMdW`AA8665S{vrA&~s+cm|AUDpork?rG>p9+dP^HxzoR~L&uvcOWr^i&Sd{MzG?8Vt0!
5O$OIoVt!MH&Gwn=(``}8m!|EH2WC<i|6Ef-r`~oJtL%HwJOxh6VdQB2>SZ%goYa%>rgpsVSe!$TNU%hCHCpXq@?iRfct}0kt>fr
qp|VSxDGga7O`CE6vrk{opoHyT-Xz=`^#BOG4)F+Fz)0z{aLUi9Z0Kagkv(#LTOKv)pu%^H`mcvPn$*#4lHv~i#B;S@^O8dS}jqs
m*-y;Z>-K#vXjQqSj%y`Z<dnM-yO&N+082$oe17ex0k+zFq)mZ$~@NE@Pw#c&7%D%=zj5$;D1Z1>i-tNrUddu4Gy2V?;`z@L4W@H
Ywch@q>_=z1yLnHY^e5g10|0GO-JRWk9C_``_w+>A_#&-_GzqqxGL1%Y<?V#kV*hmbxrs~ErHCImD?1`_0?`DzAPMySKgQ^$9{Ck
=?H6<Lk>kr4(ZeEUm4%u{J|{{s#0SFC-#}Z>|A%)dO;pN-RSS**d9Iix#kigLXQBLrH83Nx1i$dp#=$Y{qWc~10T_{f;w>o23=Xm
WcY@SqBJOIPcosHR7q~3F{b4`;Bw)o!yBzeZV)`nH9uIGnH9FhNBrKT0GXIUZeKr|Yl(p4;P+qLT6^CKPyPUvr)n+isxVx>+fvu-
$oz-@0OuQ+X@{>Qh(cAQH*OoPjDbI)C8_hwJK4O*=p5?Sf5~ZOCgLM2Jn4)s&fy^~0S_bEBEy#sqIhm5>WYd2UOjx_KGrMtC5lR9
E)yjUVH$4u`!ADZVhLG1r2nPMMpqc(xQ`SKHaV_oJJvHEJWwvzv^sH;4sUszB@oQRay-e4@J+I#v~-#|@37{PPw{4kySEX<ygX)r
#{r;zNsS$-hK>NFHp?>N?<$o{hYvHOJX1}VoCg6~E^YoDKoB^Zime6HMBYLRZ_~p;8*`snr(HX}#m$lUE9*2*CZXJF`GDb~<U}<R
B0VHn3yA|faP<tg_oP|(3z!lQVsv-*Gw5zOS&pi`XVg?p1%Rgclvl1AC3N*}hVx#_uV<Dm^H1)oTB*28*z?t!mA_C#G94>YkOi@E
WlLY&`U;w<7dZRBZ3uTZ5#_>)Nxn>Yr+b@^^;&L8N9CNkPo=m;{x;Ml&ipy|b+JyWLhvI<bA{WG`+H^`$H!9h^=wm_L<W{Te;o5~
{No!Zck>bL!0Njce>GxM+TSP>u&Pau(t$mk#8JX~xrTIHTkon0<Tzx9F!9hJhzX;QE9U_nP9_68^F;qs*eO2M$f<7^)6{9LL>vJi
3{=2!wcRBbLT4p}Wh7c7x<z9b5`gF+PWMIq*LhI54Cs<X@9&}(FV)l*!<sJdzW%#tGU41X)y;~pYK~W8F(#*ZRbDyo7xa=DY>sQF
4=X_ll_3(oL3VjfN@+5z9dsA6R49WaBM}j^IVgk?eu3LZlrY5%&m!@!S4Cy~mYE~-<3pVxD4N{{uRoXFwjDYR{u)hfswcOLQsB)k
TGV!76Mr^Ja6cZ~;Uo2f%=Ps~G11HG3ZqI8Y|rrX%8H_C5x+;HNfhpGE4vXrgbFS<2I@j`d_CutB$!ycTy{}}J3V7Lkd1zeXY=oF
2@9VM^eb<h_R(8_rVrRy{chn^US_=e`v8^TU)SC(qNq^$YSC%nzO4Gn{Bu4Z_9!=p?xzxDJr`iA(o+--ZV}JBzgc)#z820!U$dL)
1RfK{gv?|2_##sV?L|BIHH7&nI$L}!nTxw7^38%xM$GD2XYNF8UB{p3%RG58IuxQBIBjj~F<g2PcGe2|GFsP;Am>%~gVz$pIjvJL
?ijzr)C)Q6l2;|mpWx1<&&XS<RPx!Y?<)Utd}^mf&wVH=ZZj<%erL@JO1F%yB9Q==cN1MCAPxG?<LSv48B+azf(uUrI|4@)#8=n<
H$;%H`Lt3N*6)wgV~_pck7>}aB9x>*OBbYrBm*@%xwSk>-VG4oa09!Whd@@cbCJW%0aYzEofa?izP%po$E?Yli&wV+2)BA0&Y`id
+s~*b;>WS}D%q$jY3-6z>$`LvoGz3|1*D+rIzPz)VX75{AyY_z;4QHw@@w7RZ;mAC)=50!{);HGQ^w&R28=K&F)JE->Qx_$1Y@(L
LOMU~yqw#3a!f_npt5Vj72xA|L?vZB0gA3bymO5H_yYgpt9x|&C@XS<yoYL23^1__3wt;(Te-CRF2z+?w0BE<MtL&WABB)B1MIig
IayT;bDv_u#v*kS&GhD(;>xn$3IV;s9^ti&@)LZij)Dq~UsUJbDVB=NR&FQgm9A$~yfbn>yH7)JyCBIs9@G{j9S+g-h&tU70RNm9
<^k5qL}ykX-Xg@&HwKzej`R@KVYy2IA2Pd3%aXgoK&}MahH7=5x62o#3%hVUz@sg7+QMvJQ~ceR=`pnS=x^Os3(1X&qg=(%7Si9;
!GfH*>==*Wx`YmIHhSRW_SI`NDu}ghQS8K`#mf?g*Dg$2v+t2ai+BFcn#O+YMtVk?_g-txibwq%&iGyIkCrampK{e&Hmk<Wu1Sdd
Yv&Xi&@_Oqi+sBo89MV^_|~r`=+KQ@T2<&7gsOauBtHT_j-o;VFMs}jo04P_vsON@Ww>4YVyFIXNAQS}Vyn5Zl$inzY7urtRMLO|
5cxylKuTOba{uFUG5EBNqw1g-MKCO&PHZgoao^tD8Y(YNN$eB5`Z=LRyq`e6&_93BlA<Q_|A;R>qh(y8eOn+G7%s}vbVo_5h)j4X
^6n*No6wyKIiN7>kcVA6El{JLZUE@k@IND#@!<x<xO2>uy6#(^=t#Je`ng*kl1`Mkb&*DNL8HVrPdU%!BwBRk>Z9+1)eA>3Hn*oh
Ln>MmVlrO0i8<I(M%WUQPj}VDkI;Ir{lh);b~?;q#WIP22)q(i0L{jIEw~5F=YgpI)F7No?-%7)QeSEKW+}n#QdEh;CRM3G4iORD
fNfC%$Cvf~sxDL(?R=X$B8ZaJ!=Vl;Vpz4t?Ste!865)1Q8T{Y<a;fqZvE&P3(xe~glTPt`UEkSC!?aFD`5mxoD@~u=_N0Qf$g9-
w1zVlSs9;p4mG-yu+Nf8PY=hGzl|4PF3!AxTmhig>0|%~UL=KUzVe`{mDBOW1X$%*``gaRdLG{#opMg-xQU&S1Ff*jVsmp53p?Id
TPk!8<3)YX7IUkxlNSlj_@yyjqTqV%!CA&@uu;13p7%WKoUGU_P><C(7H>JElaOhn{$yx^fi@$cp+LOSA(SQQX_wn5#{hdaukihu
O@$}w)||?hw}~Gc@18AW6kvLkW-*eT!KkxFSluLc2p?C!73+F+yYs3ccuZTJd+IPdfRfVUzvdLAcpV=d;FJ}9@8eX*M4F~DiUGb)
`0eop-pS?Yjy0t2jq_*dJGOY#cKZNS?8nYKm~(-yMJJjo+KuNVq)9qO=F_biYQu2ccC~(j+TiX<>TGp(?Y&f>@w5La%oX=QaBtU2
frV9ER85tr&or@lS8a}^khjNb3+oqN1zEFLNdVPlW^sE-#x?XzrmIUQo|Who;AS(CfnJ3+9d+({lXW{Hef2S*U;ZPIU7mgn?IuFz
p4psv5s6NExUyE9C!=$VCdb?F+3HriKHmbF0ZI3Xo9+KtYrUHu1b_3npT*Jog(gNbNcvVfC91cW!DcWp(Njgm)7|k&6n{drNyT@M
Yb9BCT0v$?pq3fGsO0e)u3!#fz((6-D@*&_IPs|r;Ar#2a~cymbqY^0*JwhbC(;N|jlyEg2NUn=W%ymBx-HGvAQVQAyo3*}agc+;
fI~QZ+}M8jht>iX!tLd=eBXXSS-l`Q7547imIau6vizmO){u)BZdsaWFa{=g{16knHaF!GYFg2JWPE+qT3dNxqs%M13BwJ?Bk3;0
Uaj4%?-GB^*v?vdaz&@`S*<I=Tf7RGKyVR4#ZVd|c>8sT2~6RG#2fx~i^0XGjmHkUPvLqGSZnERXrS0M$QkRx!!3U8$+5v5#fw-_
ZmwkLo9vh^vbZM_*w8cf80|t2zy)oz|BB3EY|{EGJ3}pu$kmmFG1#DxKW2f<jE7u&u3}Uaph$i}qiTS$Y*R{Kqqd=$!S@{ht^8b?
AB*sqhuLqmQl)S@)k{n0)i~<3v^|?LHi<;;wtDoMTwI`Xu;*DOhG_SY)7%P*)JHJPf|5R8%)Fm#;gtU(4Uxe+ryru(5W<U=W4Sd-
!wTd$S@IU|#VJB6Q3?Sl?jHpEOIie#zYqilPzG&TAax%rlN{T9FcF(BNRM%&uaeGLNgpsCF!^T(#NCGaBk+XcyBZ51H8ZLLR~M4V
4JrNH!aGz=*IAIt8gD!?EK^!H4^H5=v8?zHCOs+u0-4>5m#&W1{r^S6?dY0FIo~5SRho`*ekmBz1kMDr@HtE8t(}Eal=MP88UP;B
6mk4k`%|o7IY=d-R1}C^CeNTf7@tZWZ$?TRRqE$AQ)k&q%D<KWL7W@0u-P`Rd2g8Q<7^B*&z*^!(fYOuuX#f{4MsdG{G(17GcmF@
@yI{gm3@gQidmXTcimj?v@CIlL@>(Glt^nE7VHQ<NONw?d+yyo9Y*$4k1lZb((4nUUpRw53#+RHWnRx$`0(k>0?j=YB6nga8KtK|
;&@FCTpRtKHA8(mZ@G}G=0H=+3yLf1HK5;zy*~JB3+9v@5G&8C7|Q3dP>)SY>BMI*@kglf;yecagcygkC$^*x$H?^dH74GZf!O;Y
oWdS4?SGqMQ@0K3e=YV2G$dU{Pavt}Z**He5H2tE{e(<MIN4HyvDxDNrsBp&8AFf9ZJ}+^&M>!co;&$+ivYayJaH4lc2oR8zjv5c
Oui@ySAWgS^^*cH@-^09ntGX64F852T}+?ye>efxI`Ht}=w=DGHubf@*2YQ%dI<J0RoX+CWSy*VIzDkeN6MkD(M)Pa@#Vtv=P7(a
1VOH9`eSKxAyMRKO36GWvo2JRL4>0JhoL_T3?z3cNZa?gSVyl>lN<WK5@=lGR~YDUF|tRBtcZv-denbC#YCB->5b9}iDi$!=+9q+
W>yAkxqlTr+v0&7iU^!?+j95`qAf;;iq-QILTgM|u~Cm$iDAkCUa1oIo!Ji3z5x1$RtWt|mUjFPxY;PMR|jT?0@(5@Fnn;QW_fT`
`87^nLJ`A5BQ|Uu?gkz6R&?-**L978z?T`+BbEus&bcyTaFMPBUZNtv+y`wI%tl}{QU7bLqceN~M~*r!V<1uqN&;Nw6w2IxU{C0_
vq7^lF{Np%jE2*Rb!rgP@$KkwzBybwbb$O62VP^^0j)$>sV@1h6jQht)HMrYCB$GLArq(kjQuh+v1~=@ut}VWEX;2F&>&p$Nm5IU
BbWC|yg7cHVupW&2FvmzT1#NBuwrUG!Cdi-Vwg!rqI`3R=FVdUZ&YXddR6by{l)a`3KD5si@DlRYixXUPj3KEE=kVe8JJ87v;dB8
)ULyNeM!?|>7@PnPW{0&h~$Goxg__a5Hf8*;s%|0ybJ^JJf5SLlQC6KhG<hn7lCl^a}7%5>8}&=r*;)6dp2>?`5O5EYxk?)jxyqv
z=1+%nG{#7vdzQ80QI6(3M=58BHRdpdcr?hFpocJE<D+zAS(AGzSn>Rw1+X2r&#R<bu4|Q%h5%@(lvd@TD)3Q<}(*z8a%l@(2U;&
mRH-7lLYY3s=fxu>4_rd&0~5qNL2vGX*2%{*LwWAmp!Mp<j`Y%bXp%PeBdQ;GZ?CJSij%8;9+;#unn0mamXAS-m%A`!Wc233(PA-
e04@{8;no43*gxLd-wCX7SkyW11(;gFfujxraEa}$i7#duS0KNGY*Uh#)?K{f-kHDPStKO;0XvPv%H5+<JK^srZSZrn#H~1f=~OU
VPNxVSkXFT;W_LwlnKBShEUkMh@hY`K!DmXdVD6DPN=ajd%oz49)ISCB37~M?T4fj^OE4bR>BM@8Z(Wr;)LsX@pb@CSA5X=NJ@s{
K{f3A>wM&Q?<}Ws9F>W7C7_CYL&wEQk;6OGnJtI=oIzIqO4W3OmaHTdf|8BSWJMlEp)vj&&vp9Bqs=l63#>5C<GAkRqVJwL_{>yE
6DKEr@Je)|7P$$lA~pHk&49ZA8ONJlGThaeK+vrqxT=rBSI{9L89QQpE>0BH4i2Z2C|R-MytmKAW*Peb5eF0nQav3i%wS`c!N<IZ
TWw7!cqxHUDQ4yGFq{PQw&neJ@gzY3gU4v3Xk}r{qPZ!h!jG7x_$O|a+6_zrIkcWjV=oFTed49I&kE#)u6!*Y<MK<`ORLjOEPBfV
>@=J2wYubIsuu=Ue7s3NzyK<C*Twq#Xu`@hGcTaJ7^cfcy4u*KNw#MtWS-q1KWVm7W+7n}Iv<7AG!BU8zhH9|hu1=5Yej|pG}LPb
cWp;qae*^q$gKhQha<MjaX{-k>wLQXr3HM&>N1`M-e91W6~qg1CgU6M&#+irv@LCQ0>)kZ7bEs%82KGon_C$C8;D<YPnfF#nRHg&
-FG-1ibK7yjYlLXK}i4FS-7;>Y?_3clYhh6P^!hyxFVXp4${|NjfU;_+#kk+XD1_ePVtBsqwNCuT#PtZd^E|jS$x?+&Ft08-J{6@
_WVqlOm?d@QfeBQD*4w&8ZnUVnyr|==iD$2O)fF&-e<35DBQ_x(N1UYe@pQOtOdyXtti=MNZWidrwNsMFq7+zKaR+u8^prv;o%Ab
&^kEwI+PpQEiE>0f$zd;SrHu;1HU%nC(|49br2`NI6)c$fML0?3qaOsysgh#9d{<>?YJTTf7}gdmweY*4)FA-D?y9S(m>4i9)Sbr
8g_XPb!Pt}HPNq5QYYRjWAeM9)}wx<axLNvLp8BfGJRdql|q{E!e`B73{8DvBB~>~($hR4^CFiEjnkry&cb?5YwH_6$|?6gKn4KA
Hzur+uQt}fMad4$X+NVt5YMl_i-$W|Jmd5QkA<=_9Kz&uF6Chd&V5XsisR|!iQKnnIl1(gVN4x=EEDqayxQ_@V7v^uCzssvR$>{H
xh+XxT_#MrB>u;AxviXo+L^S?)D(!NjT$AV%4-7rnGAdxGnxYCXI+dgoo0lAA{}`k$6P!-FGwww(%M=!P4QqP_5BeLS5*#h`;9?<
J6lxrciqHMk80ceZp!kycfMA`=`Oi#?w(BRgnoXA_N!VwabB!63vt#XBIZNeVGD-n$q9Vq(fj${>)K%%fXF2?X1ooCcouggDX`HW
1IXn|qvq&?E1dihs}_w>n}^bD;pMDjp)16!$h*6{h*Si&aA4ergB6c?&;}uRS2!Nj$t;Pgx7pW3?Q2%}?}Mj@U1+dJ#fLU@)m-B$
UQ?;Fn#3jLl*N2PjJF*IYyWPz2@?HVb5RL5VpZK2_Nd!q>r@XBR^Bd}L#QTUQ%pk$ni@WaQso$VTBklLs+#}4<3@BX{t66zDUhGN
ulsJpQ9z3`Fh)3bWb!mBH=<MNuq4eRm$B7?Sy!w9EXtf|cOlin`>lSLl*Xi>b~M3uIi*;RlVlsDua_$NPe>*zideiaYF6nP6ab2y
<k=e5z?yYgY3_R+txSyhir*5H@AAx0Lg1cbZDSnU%Oj>L78O$9=nuPZy4v%5Np6qfc=1{`5#x6<yX+LS?Jv(68Xkx<DfS)xA=-(S
Y;~UgR`I@*G?SM=ZV$E<x<X%V^$%s~vyT5+ebZ(bZ%K_?JE3cw-!!-<PQnJv@4;MnmTDlDi&7XU4xG{?@OJ=(QO8K>&Mp-XF(|A$
CV3fe99a%D>(AhXc3QPLvUCDGFQ<YWBR2>7chAr)bo^Q!7rg!P7$sAo?|9`#J{`6PR_&){D^-wQTwf1ezk>W!sQZz-=uCWLq@?H+
P_|`!doGO4J+z1SG_dv3q7#-nYYZRzZOVS)85PEg-RI%{{fz{fg1{a6gVm(&YQ=<hGcoAxat-*I0ey!uoSY)Rf;4HLSX?qQzj51J
dmX${lf1D%JklpmLY#b?dB$Rc7P%={2T^Fw^9G`&E?QVeiF~ot)OVV^rLZJtq!iFPhb3Hd)Qq(!J_$h+>QA*$!$!i_uHl{C<9L9z
SsYd&M^jg<^_V$aK*K<G@v<W-Sc8(^k;8$Hp?I~h8hMsODg0WI#W(^Ga*yegg3lKtd3AbXCGYcfs<Aj^C9O$3PQ=F~3-k<5DiVvG
sK(C*_sgPi@zH6_`T0R<U%R#X5-hp23MHunS5v-XCHc|q8=m~;O>N5YroZi5B=X(qD|Ep3NSI&OwjhIa#$zFq%i;|gFkWN6Ah}N;
oZdc}uwflx7$F_`EM*7YS*lxDlN6vDHrwj*+jIDQU~^bhd5W_tHn1l4zfqCRq*EkLx2j#LMEmioxfJ6T&gD%XYFGTj%k$-oLx)w5
KpveupXz1J2sTr+JbWit<GQi$2`K!P@KpL4rv$g;+pi*ixsOJZoITy<NSuh=m>0B#_LmwddHlQ6rHPTjN+M&E8AQLlm2o9VWnDl4
f5VE0!hvlcu`?z(7aJGbx}3mc7V|+d-Ni(&8Bwjj@QaAb+@INxTB6`ZozKe_qDrrgO|IgFh7XO2Z||*X{py+?mPs+3V@(V)1T!XA
gUenbrwy3!E>Z?L4Ta5e=^F+=XbN%m^bjW(T<IGo%n`mT<D?G6HjM)>$pTLss!D+^voh`nMGopOWan(aZYt{I!#ftVT@7Kt%Y<}A
&+q{p)~np-QTPKm-o3xS%){_R(MfxQ4HEoG-o_%J<!x64`FWX5Z?7}Bp}l^yJ&~rKwjx1<y*iYro_tj-9dIIqpUm$-;Mky`OkF=P
U(X2l^f~Vlr0W@M4l%V*74SDo5HA>Wm5g>u`aFcC0+xj<sDh~pIbjQaI3X?%k3|!R{q>ZUvle$)FGQs0?c6@?n9JE`Kvz6u&LTQQ
k5sld>)&8|b<YLYgmrtb^14Pe2}-2QUNVdXn+g;^zsTM%W&n<+5H~%bMPD6I@A2{@#8?EjOvp~Yvewu*AlFjb7)|!yiX!3|$`(Zk
G$jX(HNoG9=+zX@?M4$r0}eseg6^0Davp@!?4Dxcj%~wtyp(q~TB$@|pIfg(uPb*?eerDECl&g`aa)O<wDxAdZ(Gbj-W(U<T;)j?
umGGmhC$f?nSxfvR-P&Kp(wP4Bmzi)IVcC3x((LA%SMAexyWN5hcU1{r2Um2P@tjdfw6T_r8<};oUNE-vE2}ueILWO!xxFMKvAr~
BtwLqpvzmOQbyOHN;h2^j=?231juL;v3n#R*nBb6-M9gxWAJRrR=toH@i#*`6YuqotWl8HS@R4n50$%UQR^L3AdQm)Y~#dZT{>H1
khvciuqypce?B@`-!>mM)Q$1yruB)!rUq`N`z)hSfe%8HUggN_Tnas^z%7B1WC-P%zC_;85~;w#pcW9Pt)-$di&d)9xn1?O7MsKV
E6MvhM3EM5%6e3Ct^SSE@2m*_{Y!O~?)Z&=ZVAP{{mEPpsb$*6n)V9j6oU)nM2Qj2=;uwJy8wNDgG$@{{0$Wdqy=54M5qk6jG7+3
v&SVC%s9d##l%|o9Aqbx{?1VS<ygg##)~}OPyMgl!&A~=Q<O8O@=qOF?fd)Av{y(n?Sd5t-GE;O<77O>t}&FV|6{~=P#_a%EWtSM
KkkT#Dm;atc$fAIMVlIDqo<t?<G3rZGDrP7J}Y4zS(=?(=9T|qX|QM%oWPJCg&E-vJ^Pz)EYs<~GHg+t?{u%-JlVHfEN4Slo-TQw
4g}cggdRbgA5=E1tvV%-I5y6~D&aOT9U%YWG$KKi6@EX6?w8AQE;Fn6Ots)1Q?3~r+E)_`F^GjjslPKbw;H!6HJN8PQlWa2W;!WF
qhE8#{W&mX?Ky<WZy@<YNPHuM9#W5TtV=(<)BA;ZKL}m-S1*~JJkW#j1ikyeu?u%#4>l57rO7l_`o25jY1C~cy@c>A4G8*VdOTt?
-o_cPlfo$ia2R}9LB(|6j;Fk{odV~Vm0=W>>dnr7sB_7B#h{4bSBDw5*$F6?B}jnlkd&x^CC!ju&tvF+3EOb&;7y5Jrq&J;;Z^Wp
d^|*i0cz>qG58Sqj%LB&PHLJa7;C#!Qof}Frd}aMM&OH>c^3We<a4)awww5@0&<yAbe5f-6C*L071t$nz3;qq=iwXgc2JK2ToNw;
IzRG?VN#;p(|<9JrlIQv7ZUr`Z|Y-_lU#hJ@as(0+f5p%^mpRa=iaePVnX!&&bvFiZE53B?8z8iIDQQLDzQ~}QcbVO|EX9+hFe$w
xGE*0m1FGz4{gfVo4aCic{nbnfD&`Lcxog$?$zq8GG;2$S^@kBBa>uhz}Ll?1UxsN)HzWt-jR;I%L;w@um4WMC@HSh`&TN&5;<Ys
x0j9zLjxf*H{__=ulsIIq$FO3ZD~dq5^|xx@Q-cw6?JT%-;g{g0@<Dn<g3x`8TthJP^{)=$oLkDD&313-MkI&j(po}4*uAxmL(Pw
%hqo0w}YQ?uW_(E8n9>JDNO1#9fgsVtE){P-j-8wtd;(sKJi7?(r_35y7KrRP@Cd=Iy-MBSOv`d0n{Qre?VtZg`AaV<=q;kyMeu-
&?RsVhHRYgO(UQ2M8=4y71|QG-MQJLlEio7`4ol`d$Je*l-PB@#HL_}9_I-%w&}BM$F8y8H#T^cd)8Y2RBNylANm`VxNe_H5$QKt
Oq0QEhEQgwN7##|<6#4m0LUO<<^AKlhhBa29iY?{Wc_y(ufPgIWmbf&yHtk1MpJ8EsVS(B$!x3GcBy+e<<{PF`<?>{FgqcV^cw_E
o3>L(`(pL+`(nIa;b2&$$@sM4HPMM>GVYoSIDSJ2Zf@KMGk6AAXy&4?2<C)i!mYL62STWWdc*l1B(VLO3vZvc?w{&Z|37zX?b+xl
BI2d>ncdTklO~sjVT4Xct9sKqHlA)9I~BdQP~jA?GYi(0&<z1jlc*08!}ld_%b_cy3OxGF=5#eMet0J<XI%myCkHnQVZOF+vw)OE
h<!D%VrsoKvjeJ9hCVjV5>B=we8JVA9lHI(2RNHeLY1){>W*6OV?(=OLJ?fl(vNm9&i)p3hd%Om(q^mn$<1`Aq8&e8V`h(4OOQgd
y=;ExzX`0|eW(3A$n_+JNAp77H3C!B#y-w3UW{6a+?wO|Vp%^Bt-ns@&<+{7L$8A+h!m+H!~AvKMQyLQkB@LB<$y7sva5;lse|?P
!8BBGwCC;e&B5?d{H>1n^h!D(Gb2X{qFz(;B9ax_Y>esS1QT!IYHH(@9|M+W_c7PTX?X2I^qhWbv9hjIMBU)N+Qk|hLVb+{2lPIR
{%GF%W=qW&;=ut5@lOkCLS~Bpg5BQjd1#$<W;*1DPf4c(Tt`RC5+c5cHjry@wdM8O>9iaNBf8~u-_Y4;HbFd<_w3@F%+x3e4y&z=
Pf-Uqz{m$S$T#=9A`AM1IZM62`GgmQX5=ULzBm+3MSp!uX?4f_PGWtTaybj{vN#%YN=q;kB!+h=>dN7>U~PL-e6U}T{o=r5Ej;|e
_>jPaN@>uTN3|3^4Rk7tVA$E@3NnHtDcfY+y(w*gBgyk-Txcd*m^^P8j#hsmozO~-lLIA1DraDZEH%>%<Oq!c010*7sDAI2X?*n=
!F&3cKTLXETQj$+h&SViIeR3|{}c{E8CwlWpZ^BSR}L`@v*#Kh`(JQ@uA?UW#Hi;a$F7G;FhyORF;@G&`C1q*EeZf@HU8#KJ2}m?
Ad8BtEaTA0O{j|mF$8uFt=S*~GJx{Raiogy;A*s8CI-OVw*o4F#Js|4{phaO-(bgD-6(g|8=WZtzKU^LUm^L%f>(FQrbQZp%Op?-
MINz>`I+RCVr5@w;fBcHIx1NzOf0mkR0{rKh~yr&QQqB%O8Z4cKg(py()iDs>l%&AJIg0}s==)6vDd6q&}M8bF7?6)C}S8+5LxY*
XgT?AmTF+)$4hg~#rSU<pX`j_;aIcR8`gLt3LM>?*YZLgAsL5sNG!_|1x5G$-JAz|CSM6AR0yn)_W1!Iat=5?!}U6HPm;V8`H@G|
xyJ`SPw#8a$R%^nmV~T3upQ;ja~Rkzj2~Z-p(EylSyK^!(dsK;Ib=KcLB6P9cnmqXslE~W9&zC!x@1uc`*x^LMlEd2N*yC%$vP-!
bMXS@4#9~?%s>H(!J@ui<CMZ8Whe2o4A%q`>8w7_l%tpXyFrja;BrwqIUXr)<#it!^N6xQN#L{?dOiJah?1XU?4X>odIRpT+WYT$
0bx&e0e*6zckLiO@M@?R`ZXyzJ+L9ySGj#zK_WWf=-BPPB)Y&zUPK$;d|vXBG~e%vB9#{>_H?viMmD+vu{jayzmNE`dvleDq3pZ;
P(bp)Wg#cRx`bnU1EJmpmT+|Xr!$cvo293Jm{{^KsmKdY=!Bey8mr(Imqc2A8lH|N*iVxrv|0mApmFe#ngB|o2!PF(k2{b?>Y%FN
VlE>|t@<LkisdMUT<S=@*!6=*K0nz^OiepzOk;f4C+8yF2Vn`%0~g(Qssn`5fMQBoKY0+?Jd7Vv#ELtC$UPd6cFZd=?y8^A*xt@*
)Xj8!H40sL=IXqHnB6@iqFMA9wr1Z3<l8rVkR9+`n@H!Uym8q2pM0E%h~SftP7Qdge+dy6oYMcBR`cCvS97@4;mDCo50NBCG`n+x
8dniz@|kpDgXh<VYbxG~>lfp6@$=#5x|Z(~bJQf0VmNW<ZKDhE{>--pifsL6c5jnjj&+gUYbKy6;#AsbOWIOC=7VeLF;q|MhQBq1
<>wE+yrtxp!)&w?DUXB!?n2Dkxm=$5KNIzNZ#35FPHg*i{%iwMN@Bu(%7<Lq(cPVh%x-DCTji|S;PT@H$H2g3{6Q-1-E8}kwqLbB
F%XN-Hz*EcYgQ%gJHGVuWKz1zP1KB(xBmG*g$N=+XX2Ox#n+XX4*e9NWx2UiyG5Vi^Y%e3ot^@G%M9R5_8dRNoVshku39UkBwpoj
V#%mD2B!E~NdaTVtbS*5iBEphQWa!`_UDohY5*-{!?;SptbYuWRqKSpw|?(m%CF;Cv%QqZdG6%ZfAFxFWwct%?B7?O@$)tE7@N5$
<s1Z&fcH3j255P=O-yuyhZ0F+@gN7&R9F9Q73MoRIkkH_eIOvF%H#%N(4g(U?`VqqC9WT8A6%kMu&$l5v++}GF<w6IEWO9yH16w|
n;KyIc{XNxx2vXXcjovX=Mjpw2fe`@&uKhAbt-2*xq?F;ESQz#*sXZG+zxvx!7Q1uzS{>Mf*q69-BHPYz&d@c2iV92YX2f=fHZ=d
HIq!51}RUPUJuoA&>z~K)3DpB*S0|h6-JXSZzqL;T8;fdaR?Oq`Qp5<_|sVg>p!f<T=0j<yrqFxtYMRe@LYntdLY|O9gy6;!jBu?
50Hl?YzOKLRrM53o0n65V}U5HW!LzFapfdtP?!eEuaL(>e0CmfC>?6(N+N=yRqSm4;mpdey~)R;>uSR586OPIpGwcM=lv$61)YF#
M|kYg3{-aw!<XWm3?YV)m9(E)E0LP$ajBdd@Geol+s$%c2aDE%S9RdpiSfVj=>Tq}(v-H-76EQ4Hwo;%S{AME*u0phQ)6+DCrkMr
LLHK!uY(&qn%*+cyVY|Areg5_Oo(LeS!5%LL)y=R_FG~ysZO<jm3Dsz(G(0Bhe%NT7lqYpYpMI3L7v|C`-$;RHJl%osKzcM)v=x#
Wk!<H)l5aPDnF1TA>GEJTpB4yu@zMHZ7=E5&}K@V01L-YAoCiuxO+*^PJp?LB&JK20%A3Ze@vT*F&iVv;1PIUoV>PtM%^t4zpnIy
q_CTzOQo8_dOTJ3qk+lHRJ2N|GRo>}%j=26qW{IQ4dm;Ue%@M)MxHyWNGTkDF|XG?hFp;U`P?8#&mkTM!`m4r3fxsJtpYgcnC@@U
nRewMq|_8xDo5~4<MZ6F{4bh~vKZ{Z$Cp|$+vMF1|9O#@vhLv=pj+H4(7cew4zAL!a94Oa!2pnEA=Q`%1t;qAjbyu|iSWa>M*TkA
c9gAUG$JpU{*GQ90<L<_1{D}Rbu~hHa`M8*X%Gv6f-=ed^>K_S5xvUwwvsn|>p-oTsGP2bIFL{)q4slSV|l10C;yCLLl-gq)t3-$
4?Ztxc-6)&+x1)3lN}ET7u#;)VTaW?C&~$WMOE?sIB^h<fT)?HoLRmq#XK@X7>8{sasxdox7i@5M{S1e&n0h@h0SoBfGvn^-yBhq
RtRJnh?uXS@h&y)dpJL;<j}U%BX3&}vAKV*n*^P90OyeBoD?CC*gez5fOA~oRd+a6=T{T$F(2gEQ18WI4d?+Cycy-|JcR-9>tU7A
Uv}10vsI{@LLX1GT3@0vTu_|<{^(H=EJjIYS(*p>XBHmXiT_+lP9Ckc#}Y8wQng2g3Fi#r;=-JOVzd;>6Z8CRiSG#1{pYXgK~FsS
EH88vRnWX&9m{N5lj7rH&&O!JmI(61!1E+$u_jEF*l-iTCRU!%32O5hCZ=#eb!t_UiD~dkk1$OdZhCMa%ZB-suHNESD$<4xUf?Lr
LcUjHhx1_@f84RIC8&`Qv@;Shg{l{O6P;mRRf8>c&{4cLa@*E@B6J($Kx38t%^H#G+^CBMuL{(M1GNa0CLM59X&Mfx(2qcR3<=H#
m86LjCS04WkaOV=-=k2kDr$lh9_t#Og()4sTm>7<8K1mRmdGyT4h*wQ=OyXR%!&sFC}520GX!RJSVA^<@*T`hWNkCSh~sU~T6Z}G
QVOx|6e~VasQ=O?k_gh3l>GaGT5TpV@J4w%@knf%cW3N8DytW}CXo#IM;2d%x#)1(4l=C!m)sfp=+``nIK{ef$Zcq4`Iv+!ohG-^
m3v6LHDSloPs7~UVT6Crd;AcvE~f&H<#ZpcV6K|BQw&IPx4gXIpZYnsPro*WT}ZgEA|cUjrob0uL;M9Lr8gvSH2?O!y_RQ+0QA;8
<b`FLb9(I*&~RT{Qg+t-+r$Th$TzOo4YZV;@%$T<#$gZ_ddvUEJs<eiVGA-iW!Ry+;XTwV|HgIV*#$E+v1BkRTBzeBB!+t>>vQ00
$7HKH5O8OoLk2J+vP{dAqk=S4=Jru8XgGiJce0|O;t|=6pxvQT2_9w>!p+X~c|+C0jaklkplR9E)g}O4ODLDd(F37w6OuxRNR&FC
0ji?*!~;lWnWr@pcMIdx7=b`v)B!BY5!>_?)XCx00;6@%EL7)3N;s9<%W`SAj5$=Wp*Qn6Zwi%6+-)KJQOzQDBovY`Z2v{zTgT8;
do8y}H!-3gY+d4KP}z!-VhIDi5YZoV;SU6km&v}#Pu%;5OO1AvjP>m2qmE8+UdUF05%|TV*v%EC4^AG=D_^VdU~i>UnM1eDtN~2^
H3<5a&N2IMtHWVR?+`S<4&A-`!lmb=E=pf(>h***@@G@`eJ3W7Oh~;P<_z{0vxW?Ff@f3F=#+!o?{w|BnBB)C!o6b<aV_C|tj1r{
^3hzmg4CFy+^;Gwqy()Fc}*=;Yq2!W2yPyVr4lz%Mj*wY^OqCTR!p40p*I&O8)k9qgnt!yqy5pj>l6TNR#{qRqyOs1pX(Dv_{WKd
jDJxpICv#qtpcHtg+h8qAxD~Z6tvsFe0okDLZY1xNJ&$}$8DfY0CA4sS3FmKMw@GY@N;|MWx4KFaa?6_%`X6$5W;qWx7A}R6KgXO
7EsPGFs?#usbsmit4X+reJ@67GEHfCfFbGsmQbg@KBcS)RsoUVBA<*Mah^*nomH5fA5O+>vTNO|s!$6lp~{|@6#+g=8C?Cc>hRLu
o8zLDhA1n9zbO)qyd-I5)gM6zEb&Gm0nSPt{i5o!JOfU-C76sh*cg(_n9oVvo*D5j>VGu^cLx)hc67bX(wHaZYR-tP><+*((omp+
>6YR<<(vnAkQisfZ>9B;BoPlMgT;=sH6QIc7PmaqYlpQ2ad=ig&wk*x#t-LIOn6$xR33lN2En|gM==e^*%jnM?ojTB9$Bg)>Q6El
hXuVEJdJ-_u@7b2bXxsEu3{)|=)S)b=H6hvFbr0uIa$5wdS-grvGE^>bLnbZRQ63JlOET{XLZzWv45W`jPoJ07~d!U7ELbl2};57
^?eu!ZlqWqbT+y4GnQEAkQ>o6LMEliO-=9H`dXEH+ppV4RG1G*=)RERIbvlJpw@gIX@6X~5-4u>r%VW>dgdkvi}4aW4WE>~J8@l9
Gy1zjAwv!Jx>XgTIP?OO5Zy+KfWkAUy%JB;8DZSUl49569Ir2iPehq}oL(moT@fkM$$N94)$A@DhTgEC1Hr|!3vF>*_@$CqO5Of^
=H4_pBc|;S5@ZS35*xUn!&lizhIfe)*FT0X;p5z(di#!Se)8Z6KJdNl_DaefP{@fF#*_jf?$~Jh6io&qT1fm{veHkKp9ErELO-}m
N4K@BV5PUqdOkOR*-##XzH9C;GzO$HMbmDuj#!{FfZ3vg=qKSg!8&HI2eaJVBiDL4GIB9HV#b<FhsJS-Oo_SMXUNzg+YQEFcj-}Z
d5=(g7%I3}ma_-9Z3@TQP)Hlr?RBwRPyVfF)BPWFLk|I6ZKH?Eh>S5Fs&6*#wJl*$ns(jh!8uX9PQ1OQ>sG%X(I{9V<b9Q6@#6v#
%BhKBL+Uj(gZeu7&MtJ5e7qNsQINJ;3m-gGeAOZt-n~%z<^q?DW!}mhL6Hus_%o4H8gAWzWt%@G?r&FZ8lXQ$gbt13`m%MQ@z%`7
e1x`RDg~4($C*`JQy$5J3!@7Sq7X6@8rGglj@1Ex>t|Ahlg_6MO49H4dPZn0?;=(;BIC+miQG+J6S+VMFeAS*vK+p&f>syD*vb8{
^qq1a{6S$%Q*9H$&f#2u@(~7>6k28tk|KLr(K})~!<f=TfWl_<=$>$nfMa$fK}}#571td;IBN%Mvh$ip6Ljp)2YSq2@Q^H;cSeRF
CJkDb9C<hms%qUx{HZp&#^ty2FckPr96Jtg$nlmwU$UyUzC<%&mw+m^DUMvTM>690Y&(d<2q8jYaiz@nQX}Mu*~t##zJHu0cqA+D
$@>@(b>dD<GXCV0^xjrk(2gG9yx%*`qw=pyRQQGP8!esWWa3|LtAe^yz$M+@6gPP6E{w4ra*^jSc`B&Y58l=ShJ!xEUhFBmcUrF%
#_(00GvC&t-Rh?Dic{V$lWf+*f3(>SZlXuY6e@Pv!Lh=BH@j|3g#PN5kI@jk-sA?3h=Ko^u~P~nVqqPVr>!Tucx&!ldiI<!h{IyT
jCUJ|LM*xGAMNl+QcV5#<L7AIF<i|=pUYHQI3{&VPvYKwS*tu&4%B`Tc#mN6)k~<X2k&%ZD~;``J}sXTa@)Qh&YxcA(4Ebmqt}=7
41Cl$v{{>CYz;J(8cvkkFS5=_J!!#`ijb8%%><b$Q@uwzzXTzrK5-XXNPv2S(Uq|gbF^(+o4rjy+wh<DQG4)#AVah`nZQIs?;M~Z
(C0o9l<(P`gffHXUGRGcz7Rd2lk3|-m{3mwt!+I&NXws8@zndVUVYkW$GjwEgmp7SP3Tv*&R(!XU{@Mga`3n=rOa5QXr@hM3^q8K
3RKqsdI~88n;mxO0=mY`=+!#{HjpGUd`N(Av!8+ud4*$NE<quavliFRi6tD`kb8<MBB2le-#(nrRjMQd`eKQxDbyUn=p)`2O7#g$
5YB{^pFKqWR^H`3PbG8dyz3X{_NoqEUsNrWWKi2}H)%X<Mgr2A5E1rzXIh8qtI}<gB>sCJuP0>VEa9(@OdFU6u93w}6o%%{F10*7
(;!|*xHoc(&)1?c{9t!~v8jKl(7*qR>~39c!~fg**f8ZA%?<0{D>?uAL~=*4gwb#8GLvFw_?<GW0pE<-0ePLJ{VAFqtxuf*s!{qZ
Tk|Z?bQNc$KT*hWF<LzgX)NsORmnw+sRl`lffg#Yg5%aO<se`5!K0U$!!>&vRK6{_w9vfZT?NEJ{)bm7Kyu)fW?;m=*g@73soRG&
A-qOKzM*G@5P3!7P)2*Cs8uKP>T$BaLTbG<5QfO@v`uQ`a5FE$^D}~^?F03s%6eoQfdW+QcuY1&>Act-fUc@tbDV5cf@x>xo|Qkg
wBDFNsUD>6Gl+x8E}7t8BC%EX-ZZ53Yh@TUK;Zn~blTmQqiz^%WPGVzRL696wa<E40hjx;+QtGkBpGujXZ!HNOG_GsD9^r#t>ZU1
OTxvm+(I2S@98i4y*H@cfv<f7>4M!R*ST3F^p-be29-Bx1LvnrL36d$ba!V69Lw1JO+KRP4i$<$7i#2_F%htNwCif@+0!Q@n3#x0
yPJevOjgTJOVO5o^m>Zlngy_sD)8NPE*~$qLqr^=n3C2y-xhi3PTIw*N8VoXlMyCAY{7f)Z07=4qjX}o#Go~xHUgN?L4A?pAR+fo
htAh7Z>s(t{FZQKC~7hy#aZNJrnfaJ(42#=Wj|0yuIMj<cxEYK)oTsp7R?^`>|EtZP6155e)xI28ouP-X@o2JB-00Xk0Gla286j9
z_eG-eVO$RH0!TT!gecUHOhwrOgcIaFpm)#C9l^jbBQ~tN4ZcCqgpRRX*epB#+(uj@H`9zpVgasv*x9^WJr9l*rpHPN%Z!;sNaBt
Gy)G0!Xl}}(9E>b*y{6+E$3dMzz_t%+B5qH?6}$r?GntWud*|ZDm$0B>nimHw(1I8O|+o0`NP#Ir2_+2W7}c-ef`lZ%i6>fdLq!N
<pCtsIbJ52ZB0*yi>r4Dd4Rky<isiW@<efTtW!mOgBQK2=-l5oc#zeW>D>%*>d!Xtn`BLHpQwUtjbJ4RSO8bQ1*NX={C!|qjdk5^
-ielD<g6_q&{4SzfPBKJ#Z0_E>0{JSzKJ4FX&knd-~v-$tw{7)`KOvV6MfLDe1||RXH;W95n6w0RRuIv`9_^^L6_<cLGHQ2?RY&B
p#!W||EK-VbBEs7of?F%Q)L3w4B)2ka#J-2RnA9z>A#EM{>vrz-u-@KxttjWPKAGxq1Ce6$wxs`8`@K=eRzSJPI+I*@Z}-6QKNIv
Mipgowcbn&083zJIi?g}M$G!6;G}CsmuYldDNvS0vpow_|NK2z>4_^gw{Z|3Dv-r53|ofF{8ct%XwKP53@*8AskG^_G)L|HeKjKK
s~~P$eLW_xg4r%{e{&QX_g2Wv`Gj5DHcg!g+z8}t!(gVH$2O6-Tb5}l2N`|C2K0m;={*WeUZfiI{+0ee=>|XrMrG7J4CJA=+AoGu
uXTST%;eCs!XI>^RM`@A+_VW&A1a13m<EVh);7ox?@~bYydQA3B@Sl|(?-b(huO-IZ_J*Tv`%$Y*jIdEj{~6X<4yBV@VtZZF~`MI
j%_*yO)CHQYh-lA>Hc&y&a3*Wi<kC!H$-{yanJivKz<|^DeD``;U9yDWkC)aY$?KG;m+JHtb$b`Z+gep_@hlW5DQ=KI(D4JbU^gL
zC|}PK{(`s^fWv>h5P(8!Y6I;{4C$D^898>;ggZI4fW#!tcTO~4~=ei$UP`mx~u&A&^UNKo!Kbz9T+vQajZ~#!C~`HuN|8x{)s$^
?<9VXfz`rR;Hk~ZmeH0xb&6%Yl~tzF1bxBy=(Bid54lg%{(3_huSe@dI1RwhbqSVzOgOWq;{S=0#RaeTYoje9qkl=i(~ud!rE$!}
no{z9$jE}MMevB|I>MK_0{r{cg-=KtQI>?@%iTdvL)xG#Y{TjDcwkzzlmsP${BKR40aK`+)c{vD1qV2;$xcVl_;f;x(H6E-s7vAK
{KZLbKG2+Hd@A0X3&pK6cL^dF|B?OpqPbKz(rVq9Xf@qyb!lhF5c1Y}ieYo}LmOxr<To3t!Uv-GDgvDjDMr7@y<`Re^}5zCCvrK=
B_9<GG@A83UL_lOok!iBs<sGD8a}#2E@Pj16?&|u3ecDOR!?nYI_S^OgI#MA5vz7xK^GMf_uO9DT{r3{j%!%$-A_Ak;iKEyzW;jI
0}d_3r!Ep`3?<<M32=3(^0WXX$aIR1Cgfx9`^_me-Y32x&yLGqr`*KsH!<;m<aDahK^f>t=c)`%eKv8tecgB!c&>RVmZjz7dZ9p2
(~u*hRXAtaDG~4>IWr=j<9zwH;@?H#8QXb$RItoJMlTs~`7oi!IhWH%d<5>*xZk#J$WRX{MWWTDh{Sl(26a&E_(FhWm%$(8)=U4B
g|BYJR7Eu}pb&|Wnc;E}b+M>EF`B<b6E`sBrzkG3_D!@JE>JS8+;W;49MbwBw48^0@H#Kv(Nml3_GodwC~+I+z;PDG*V;KRk@jN3
DX3TQ3;HF$S8~syIb~8yz=*KNSE=gor6e3ZiK5v3aUnPs39F4{No0jOr2=zcC~aoTpWV|Ze?hH}_SB~=H#g+!50}@oqGArRP=#NH
HjO9{J8_nnSFbU$4;AJu!To~ip(I9a5aw)=Aw@8I2Fw&hOnaW;JNRzdIJwVCs9cp0@8`3guHk0bgv<ia+Xh$060o=&y>`USlwrEt
11;fTK2Wk}fV-ndycp0holLr*bttYK9)yGfG360eds_mSL43^(DJSwSFEukcm}Ry8W<^I@s5jAl$pIW&sthTru&And&Dzg(NN7vm
RJ8!F#6mTA5-C&{IG=iRSlard;B>5=qoW!fUF|52c_sX6f9qFVbIRBTWR=7*HjRMQlCNVVYsmZw50!F-x6CPjmYZ^HAs#of@Gv7T
^QvZP4T^HmV3=Cx)#w34`Br!}{TgSYvv)E%d0u=SCvuHBl`XNUHztuk5T;W(5g{Pd%lRe@!<Z=B(9IE`^tN+^8EhB3zY2v73o-A>
=GUpB2fea+uNC64lM$$I-=+c!LOnO9lzIaz=2sNDOkco#0TX$%j>XDg1=#eIEC1$y%w<BHoLmT&nB+(Tl_|fy6`+T<i^1SvJ~oHh
V^eLzcK7Y-Zw%O1!N+33#oR&hjeH5R#>~)74qq*25R~fU?E*S}H|`)V<aOO2Y9DYN{H#4V0^>FTB4=-Ka|WEY!F5VgL!p$Wb6O@I
2M^^p5e^PqHyRV^eZuk+xvNX&Xa&4WQ>KbxxaL_CfBn9)3?+LOx#&TCcH{QYeUtWzB7kg1&db`5sx#`5KTFR3yXLBNla_8SKDpEF
vTUb33gTc)n`U0`5ws3B1YYJ-k%(6WKmH`PF+wpifavHq%!>BRQ6uAhP=ijZMK~o$uKt}vOkh-on6P_uOwi-3vi^}Hpk`MGc)DB>
)IAe3R`ndc6Xnn2D^fAdj@gyc3iXp2vFusGa~;am*=<$q{RIp_e(*gTDetNz&+R0=Fr8<aF<P5~eO=^(ad`E(vAU{0=v9_yKeY(r
@J=3xtS#Qnp=ZfS#yXj{*RaP3Aq|~M+LwYw?=HiUnP{HSCZJ1(bshQt%m(C0@|-8gC;W_Z7JS_YpnP*8KXR$7{)m_Sby(0Kol?Vb
OME|mpeX8GF422>JNm=K?H68z#F*=+dQ32(hf5*af$7M}o|u0xy+%uznF;`sUdJMn22O|wQ*|Ows5(xYtvg#*T0zUGA9dAT8{|Ud
_L5S)BdD764b0}3SZQQ%@VW=y3L0vBY=UW}pP!k;*wa`s;y&{N(9e&O0_i`MYPR#SOJstbM;LrQ4zx%>Tj7R28E)sz_-ZsZ)U3Y~
u+!VbBPAE(A(NS^<Bb5${knA150aCLu7S%d7>q^*np|65qD^3zPXB2HZqy>9vfjQ@3`r1>PX>Jde<6ba*bHco`UWzYNLcTmqqAh;
35cK-KWeEBK<;vce*HSk%p9^P=%-{>f~!q?DIRfvCU;l(Y5gdNTXi?$crw`Uptp@#+{@XH;I;OTQ){CTF*_@|UWCBmxjs?>vWfM=
32lO&53S$e6%A^K2IB*t(oe;{+-_rh^EZ32JDp0A`LlHm@=jO>N=tGOEM@`6CnY<cqwZH+GsRoNl#LGUjh~OYZpQ>L(H!7R6uzi;
y5hoewl5bp_^bHus7^PEX~_bVThWW4YG{-QP|&NS!dt@KP#ypuhov9t$CH#0GMGcx)UrLPR>rk_4K{PRUB3L0HR2y94BvPY2c~7z
rmAna4V8`Wnhndpa&6S1xk3(?=Fq7l&}93f318Jsa7_>u_UXQ0-7Ow)U9VTlkHt#ZN_N>klS<HqJt<x>W|1R8Ht*6KX1t(tLQFBi
A(Jh|tejMMIV{Ct=}8jrdo5cj(VLAjW))NdVp0Xb*!q!}l)MpF=joQeY!>PaN+DK-XpiTNyZv+jmw2Qrs|JBdQE&^;4ky%u>A#AT
UbYXi?G#Z`0PO67gXhT|pKdK-<q5)>dfk!D<0P48I|n66JhK?WGVnPMKQ@l58Kt)_EA(hz?m&9JSL(r6zW6B7qQ`^t{9J9wI~KNx
=Q})bL-_O924>Q|QsTr+xUu_<r;agY#-Mcb;kTbpH?nyzt6H4<C~}^?u33`wTTD`kFp6NqqUlMq^P8oatq-1dTVKMe6(RzrL`><p
F=ij{<eoROKD#~)O=a#Zvx+bO=<1j<xptRIT)ml+lD~5l4ye1ELRGCHVA}BmI;9-Kegu7^$}KikO9QWmFtGuPz~Rssxf5^#Q*pmU
FQ=8;86WNLk%PaV;&+;;nEC9!vsOW*Go+mLVsc7Il2ee-ff?an^ppnhPjfE_Bi98bjrjSkF_gW^5PG$NRg<oB`K&1nM38qh+U=co
Ce)?fMRUR9A!_!}U+lA!8IhaZlf=noe0?*rtKDNbz@NXS@q4A+YAp<efI?hD2AmHfp4yg=ht&>kEvFRr_!rbwd>T6{M`-jU_i<pt
ZZe4OQc<&^fPCf-vOGxTrLhs{x(C`pq99t^?8Tb#pTi!M+soE9|1o6vHa47Rw`6LN#~Aytm-9o3VjCNv@X|yRfPthdBQh6Lo{!o?
994%)ey|~p3=^n=W&hCF_%O^973XI6S9Zv^x$KGZR}5*bgG=OOQp{6b;dl6A+h+Stw_IPFv?h1Pu8~$0q=;^EhnVLN-KAq<q2$Y=
6*$75MWnIM6hgaO#p}nB=+Zx45+G+XTJ4lRr^%C8?xHg{auV?;(T<JSaT&paG*6IIXDnd5jx+a@R&W<tYaYg@*T08+-?~^UC+20_
5K_dM_lqZ96)LCXybf#jfc-m|5lSLQk2%Z(!164Bhx*%{X^^X;cdqmC9xQC!f}uE$lu(#l8Yj0$&xBFgF(vpND5`*J;-G~t1HR`S
Kj;&5if>%nqhg7D#zCR$R8|tG>S3GJaD?=S1Dbm!K0Y)*dAX-Q_v3p82pWwf=x9G%q(#9*M5Iu=goV!{Srvq7;@E-tPjTd3Onbf^
a<hb!X`stiZ=NAB`phu)xAmy9pWrtw8bz}O_36!1G-%1739C0-E_dTB=ER(H%q-K1m29R=HyxCQExJUfl3sN(^IpmmJ38+$v+pKj
NhwY-JI7eK3gDHHwlK|{tu5`epsYAsZ2<H|LLD9GGW}Iy@&^qpvVj`P%PUcuMS9&c|9jzKO4&9w7s-^7?K2VMI3OH6)10ZPuUa=J
-eGXy#X8la9Y2CQ?O`^4Y+;9(wMD6hK67L^tn5VMkO!7l8DplQES1I~q?f+Q|1Vx$A~S^~MAip~2kVn{;>z@XFPJ7BP0ijM;s;oC
Nv=C?S+N-zs!)D6BQZ1xTY7A(eiuK1;jDOp264bw3ys;Zh>%7MPAREKoqU2r4avGiLttLWLQN`Ep;ip}L<B7#Wp&wfQpZwy(AJl3
qi-Zf<?(vQ7@e!~7Rc?H-#o-EhY4@+#I4bly+ES}Ci9x}45-Ti4wOm7r^r7KvBUkep43`x@vtPik;C3@mo!z>Jb0PA{^fLJ)qOK7
#f}w;2zbU){+&%(;y+Bv-S2;l2<7v|q!9{elSuCSm+3;GHTnfgJHwJU_vcLWv<xBz2wiXkV&u-+N4nU_=>&NqAlnQ16`a3{PA^$>
E-_EtQwHZn403d0Pe3(5AV{LdpHBby_n~)xWNuB4XCZ)KV=C7XSa-b_VtL|6_F7Y!@XiP#kiagt=u?nVAs7^5nd4mL^1BED{IV7f
dKNqd0Flv9eyW4fx!bv{*g|N~(W8?GNDVr0z@Uz!-8+{Yo+6HA6MTUTkbxV9^|S=>X@l_-8=GG2?b&1S(q=ijQnT-rqny@fq3(YB
ktO>Llg9gLS6?x@xt=3HPi4)ZUc^|9=cyQ~a?@?#V0QLM;XwqsLPGJD9I{193xz6(XFO3Y$a?Z9*7<zYd&6(g&zDsX!@C`Gk0U^6
`y^x>dU^Ofx3Le`l_L%Ti+8;=+AkwAMJZN8vwP^bQ;yTfwOD4c$>CTG;RbEHYK>e-mDwv*{+-gO!lb|sA+L%R=I^UIMzxpG0*isB
2FA^k)dEyiC_8R;H@G=w+jK08S|ix)wd0Y@Wwq|vdR<ewd6-lUyKM3LzR8)=VrG4<F-?B(mm+-xFMB<B`p#3we6oc62#AmF7A6l*
OE?`R$S`GUSGeAO##cpT)f8y^>3F{TE0V*__V8*l1kKv%8mlfo9XXcC>kMh*=Rv`dSEzIpwKhu5+((U!m=|C&4~!wS%?Y9&pEuWE
2u8X9hD`3K+%%0vv$wf)3;n&%zuJhCa9+8UfL2NOBHpVd&gOP%+Anlo>Z@A0VZOGR_lCr$P)r<m!CUU*gH$|!4j%Lw6$RS_3!*vr
uK}Ah`rU(|M_!`v!b(rPlvf&OI>NV^G|5qE1(s?RIP-K5t`8sZ;~#$`+q_6!3^@9hVEvU@gmn9*PCDPl%zyOfr@^NVNOut7$M@6R
G~l7&fX}A*q+(70K$#dDHY<-2i^tf>Nuak8$bg^W1+?gAqLNxxflKC;C)i|iB4C-z$$AomDJ)6qD``+O&aRgQS9S_{v!8vzdIjeY
)!(IHp{b{4vEFi?JE){W+3n138x3xM#f;0zJ0~B>STQ*{*|d0-A$XQgbsrfGzx(n5ne>NM#;NN*pY3rhcikxZMA67UlA`tF4AP{m
Q|wz|44n_NqBV<YJ8Uv@8=bRuWUGU8#SRCWy7$#8*Tv%1-h!g(-$VTP3cO^9vA4kS5pyJ#1#!}LO7is8<1wGnumUGb0S#Zu-)8&<
q#Oo<YRmezGgb<9JTalcY!^yTgB&y-y-?fvwQ;W)E)25S%Ia(3xe|Xm_9h%W5W4@wG6c$NfeXTDWE~VOzHu=O*RGlqw1!uxB!s~}
oilry<%Ud9)?#+Rd-$231$(jf(I*aJ6&c7%vd027dm`T?(c~E`;91$KFx|w+bdrzJe?B%BgKEMFIVH!-4s5SaL1dPZV(yZg&myc8
hKz4Of+?TIscs2U<1j&*fc}VI=44g0kBDjoi<4ksIM9{-z!Nz8-mpq`l1toFF2;}kCXTksQ@IO)?hPl5z~qrYfEEwfI}6vdZWSsp
pJB)QBNI3n@b5N29kcF7ZY~FOg;TjpSe)QW!AI$s!hd8e|1a2Hdhmt`#__GxwnM5KY3STCp%oPlbYMSr5&y6m`1OZEl%Q_8xlzTW
dx>oKoW9cV$?sd)4-3qjZxqZU3$aAI8F#<8l0Ycpyb0Lx3EAxZ^3lhO+Y?>84=ab4e0gxCkHy<=HT6b_kE1--O~6uwZoq&CKP8wD
#y>N0OebnD#~}a)0&gn{W(ClV=?sI2JPfJ92<?`n^+W-7kZC+A3sDN^EZcG*knTX#n+TI2eP+kBXp}je{iyAWSoE|s;%Jp67?I0|
0KMB<Hq)rqGsQt?TK`AzwD8Ho9V+I|#X0Fm0-ZO;#Ch@XrHPkYW!C#0i-+uah|Z7YCgcO$E>wJu!oWXFfI7u{626lItI#;!Ey;IV
5~2Ev&}h#UCpo-ZI9o;6@d}>dAIf*%s*{Fkr6&H<a^s^%zug~caD|G!*m@2qHqSoFFJ_`aquYW`MU3iM`mc@@hi(Q`uH*|f&;t^`
Mx~ynFr1{?&dzbd<<5ul#_6;fw+bZq8hW??oJ`O}Q(*2xrUCN@X4;Lv000006a3ht5LX&p00El61M7_hjm&-1vBYQl0ssI200dcD
"""


def decode_all():
    raw = lzma.decompress(base64.b85decode("".join(CERT_B85.split())))
    pos = 0

    def read_varints(count):
        nonlocal pos
        vals = [0] * count
        for idx in range(count):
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
        return vals

    vx = read_varints(NX)
    vy = read_varints(NY)
    vd = read_varints(ND)
    vh = read_varints(NH)
    va = read_varints(NA)
    assert pos == len(raw)

    def unpack_op(vals, k):
        dim = 1 << k
        mask = dim - 1
        O = np.zeros((dim, dim), dtype=np.int64)
        idx = 0
        for p in range(k // 2, k + 1):
            st = [s for s in range(dim) if bin(s).count("1") == p]
            m = len(st)
            for i in range(m):
                si = st[i]
                sfi = si ^ mask
                for j in range(i, m):
                    sj = st[j]
                    sfj = sj ^ mask
                    v = vals[idx]
                    idx += 1
                    O[si, sj] = v
                    O[sj, si] = v
                    O[sfi, sfj] = v
                    O[sfj, sfi] = v
        assert idx == len(vals)
        # Verify exact symmetry & spin-flip invariance
        assert np.array_equal(O, O.T)
        idx_sf = np.array([s ^ mask for s in range(dim)], dtype=np.int32)
        assert np.array_equal(O, O[np.ix_(idx_sf, idx_sf)])
        return O

    Ox = unpack_op(vx, 9)
    Oy = unpack_op(vy, 8)
    Od = unpack_op(vd, 6)
    Oh = unpack_op(vh, 7)
    A_int = np.array(va, dtype=np.int64).reshape(64, 12, 12)
    return Ox, Oy, Od, Oh, A_int


def exact_matmul_int(A_int, B_int):
    """
    Bit-exact integer matrix product A_int @ B_int for signed integers with |entry| < 2^23
    and inner dim <= 1024, using 2-limb 12-bit Ozaki splitting in IEEE-754 float64.
    Each partial product has max magnitude <= 1024 * 2^24 = 2^34 << 2^53 (zero rounding!).
    """
    assert int(np.abs(A_int).max()) < (1 << 23)
    assert int(np.abs(B_int).max()) < (1 << 23)
    assert A_int.shape[1] <= 1024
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
    assert np.array_equal(Ah @ Bh, P_hh.astype(np.float64))
    assert np.array_equal(Ah @ Bl, P_hl.astype(np.float64))
    assert np.array_equal(Al @ Bh, P_lh.astype(np.float64))
    assert np.array_equal(Al @ Bl, P_ll.astype(np.float64))
    return P_hh * (B * B) + (P_hl + P_lh) * B + P_ll


def certify_lower_bound(Ox, Oy, Od, Oh):
    """
    Certifies e_0 >= a_cert in exact integer arithmetic across all 7 Sz blocks of the 12-site cluster.
    Common denominator of H_eff:
      H_0 has weights 1/9, 1/8, 1/6 times (1/4 or 1/2) -> lcm(36, 32, 24) = 288.
      O_* have denominator Q_DUAL = 10^6.
      Common denominator D_H = 288 * Q_DUAL = 288,000,000 (exact int64!).
    """
    N = 12
    D_H = 288 * Q_DUAL
    sites = [(x, y) for y in range(3) for x in range(4)]
    s_idx = {s: i for i, s in enumerate(sites)}
    dirs = [(1, 0), (0, 1), (1, -1)]
    bonds = [[], [], []]
    for i, (x, y) in enumerate(sites):
        for d, (dx, dy) in enumerate(dirs):
            if (x + dx, y + dy) in s_idx:
                bonds[d].append((i, s_idx[(x + dx, y + dy)]))
    assert [len(b) for b in bonds] == [9, 8, 6]

    sub_L = [0, 1, 2, 4, 5, 6, 8, 9, 10]
    sub_R = [1, 2, 3, 5, 6, 7, 9, 10, 11]
    sub_B = [0, 1, 2, 3, 4, 5, 6, 7]
    sub_T = [4, 5, 6, 7, 8, 9, 10, 11]
    sub_D1 = [4, 5, 6, 8, 9, 10]
    sub_D2 = [1, 2, 3, 5, 6, 7]
    hex_0 = [5, 6, 9, 8, 4, 1, 2]
    hex_0_rot60 = [5, 9, 8, 4, 1, 2, 6]

    # Target shift mu_num / D_H (exact rational): pick mu = -5936/10000 = -0.5936
    # Wait: let's compute the exact certified bound dynamically by taking mu = floor(min_eig * 10^5 - 5) / 10^5
    # and subtracting the exact Frobenius residual!
    S_CHOL = 1 << 20  # 1,048,576 -> L_int entries < 2^22, residual ~ 1e-5!
    S2 = S_CHOL * S_CHOL

    # Verify symmetry, spin-flip invariance, and Sz-conservation of all dual operators
    for O, k in [(Ox, 9), (Oy, 8), (Od, 6), (Oh, 7)]:
        dim_k = 1 << k
        assert O.shape == (dim_k, dim_k) and np.array_equal(O, O.T)
        idx_sf = np.array([s ^ (dim_k - 1) for s in range(dim_k)], dtype=np.int32)
        assert np.array_equal(O, O[np.ix_(idx_sf, idx_sf)])
        pops = np.array([bin(s).count("1") for s in range(dim_k)])
        assert np.all(O[pops[:, None] != pops[None, :]] == 0)

    # First pass: build exact integer H_int = D_H * H_eff in each sector n_up = 6..12
    worst_cert = Fraction(10, 1)

    for n_up in range(6, 13):
        st = [s for s in range(1 << N) if bin(s).count("1") == n_up]
        idx = {s: i for i, s in enumerate(st)}
        dim = len(st)
        H_int = np.zeros((dim, dim), dtype=np.int64)

        # Add exact H_0 * D_H
        for d in range(3):
            nb = len(bonds[d])
            w_diag = D_H // (4 * nb)
            w_off = D_H // (2 * nb)
            assert w_diag * 4 * nb == D_H and w_off * 2 * nb == D_H
            for (i, j) in bonds[d]:
                bi, bj = 1 << i, 1 << j
                for r, s in enumerate(st):
                    si = 1 if (s & bi) else -1
                    sj = 1 if (s & bj) else -1
                    H_int[r, r] += w_diag * si * sj
                    if si != sj:
                        H_int[r, idx[s ^ bi ^ bj]] += w_off

        # Add exact 288 * (Delta_x + Delta_y + Delta_d + Delta_h)
        for sub, O, sgn in [
            (sub_L, Ox, +288), (sub_R, Ox, -288),
            (sub_B, Oy, +288), (sub_T, Oy, -288),
            (sub_D1, Od, +288), (sub_D2, Od, -288),
            (hex_0, Oh, +288), (hex_0_rot60, Oh, -288),
        ]:
            comp = [i for i in range(N) if i not in sub]
            groups = {}
            for r, s in enumerate(st):
                sb = sum((1 << bi) for bi, site in enumerate(sub) if s & (1 << site))
                cb = sum((1 << bi) for bi, site in enumerate(comp) if s & (1 << site))
                groups.setdefault(cb, []).append((r, sb))
            for pairs in groups.values():
                rows = np.array([p[0] for p in pairs], dtype=np.int32)
                sbits = np.array([p[1] for p in pairs], dtype=np.int32)
                H_int[np.ix_(rows, rows)] += sgn * O[np.ix_(sbits, sbits)]

        assert np.array_equal(H_int, H_int.T)

        if dim == 1:
            sec_cert = Fraction(int(H_int[0, 0]), D_H)
        else:
            H_f = H_int.astype(np.float64) / float(D_H)
            ev0 = float(np.linalg.eigvalsh(H_f)[0])
            # Pick exact rational shift mu = mu_num / 10^6 slightly below ev0 so Cholesky succeeds cleanly
            mu_num = math.floor(ev0 * 10**6) - 20
            mu_int = mu_num * 288  # mu = mu_int / D_H exact!
            A_f = H_f - (mu_int / float(D_H)) * np.eye(dim)
            L_f = np.linalg.cholesky(A_f)
            L_int = np.rint(L_f * S_CHOL).astype(np.int64)
            # Exact integer matrix product P_int = L_int @ L_int.T
            P_int = exact_matmul_int(L_int, L_int.T)
            # Exact integer residual R_int = S^2 * (H_int - mu_int * I) - D_H * P_int
            # Compute sum of squares of R_int in exact Python int (no int64 overflow!)
            # Note: S^2 * H_int ~ 10^12 * 10^9 = 10^21, so compute row-by-row in Python int?
            # Even faster: split into exact Python ints via object array? No, 924x924 = 850k entries takes 0.4s in Python!
            # Better: R_float_est is tiny (< 10^15), and we can verify exactness via mod 2^64? NO, use exact Python int!
            # Actually, split S2 = (1<<20)*(1<<20) -> R_int = (H_int - mu_int*I)*S2 - P_int*D_H!
            # Since |R_int| < 10^16 << 2^63, compute in 2-word exact arithmetic or Python int:
            M_int = H_int.copy()
            for r in range(dim):
                M_int[r, r] -= mu_int
            # Compute R_int = M_int * S2 - P_int * D_H using exact Python ints (0.15s for 924x924 via list!)
            # Actually, split M_int and P_int into hi/lo or use numpy object? Let's use exact int64 quotient/remainder!
            # Look how clean: divide by G = gcd(S2, D_H) = 32 * 64 = 2048?
            # gcd(2^40, 288 * 10^6) = gcd(2^40, 2^11 * 9 * 5^6) = 2^11 = 2048!
            # Still ~10^18! Better: use exact 128-bit emulation with two int64s (hi, lo) in NumPy -> 0.005s!
            # Let's do exact 128-bit in pure NumPy (uint64 lo, int64 hi) - 10 lines, 100% exact, 0.005s!
            g = math.gcd(S2, D_H)
            c1 = S2 // g  # 2^29 = 536,870,912
            c2 = D_H // g  # 140,625
            # Check max |M_int| * c1: |M_int| < 10^10 -> 10^10 * 5.37e8 = 5.37e18 < 2^63 = 9.22e18!!
            # Check max |P_int| * c2: |P_int| < 4e12 -> 4e12 * 140,625 = 5.6e17 < 2^63 = 9.22e18!!
            assert int(np.abs(M_int).max()) * c1 < (1 << 62)
            assert int(np.abs(P_int).max()) * c2 < (1 << 62)
            R_int = M_int * c1 - P_int * c2  # 100% EXACT int64 with zero overflow!
            # Sum of squares of R_int in exact Python int
            # Compute per-row sum of squares (each entry |R_int| < 10^12 -> R_int^2 fits in uint64, sum over 924 fits in Python int!)
            max_r = int(np.abs(R_int).max())
            assert dim * max_r < (1 << 62), f"Gershgorin sum overflow risk: {dim} * {max_r}"
            # Exact Gershgorin / induced infinity-norm upper bound on spectral norm ||R||_2 <= max_i sum_j |R_ij|
            norm_inf = int(np.max(np.sum(np.abs(R_int), axis=1, dtype=np.int64)))
            denom = c1 * D_H
            sec_cert = Fraction(mu_int, D_H) - Fraction(norm_inf, denom)

        if sec_cert < worst_cert:
            worst_cert = sec_cert

    return worst_cert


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
    assert int(np.abs(A_int).max()) < (1 << 15)

    E_int = np.einsum("sab,scd->acbd", A_int, A_int).reshape(n2, n2)
    assert int(np.abs(E_int).max()) < (1 << 50)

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
        assert int(np.abs(M).max()) < (1 << 50)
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
    assert Z_exact > 0, f"Non-positive norm: {Z_exact}"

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
    Ox, Oy, Od, Oh, A_int = decode_all()
    a_cert = certify_lower_bound(Ox, Oy, Od, Oh)
    b_cert = certify_upper_bound(A_int)
    assert a_cert < b_cert
    # Exact outward rounding of Fraction bounds to 6 decimal places
    a_dec = math.floor(a_cert * 10**6)
    b_dec = math.ceil(b_cert * 10**6)
    assert Fraction(a_dec, 10**6) <= a_cert
    assert b_cert <= Fraction(b_dec, 10**6)
    lo_str = fmt_6dec(a_dec)
    hi_str = fmt_6dec(b_dec)
    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()

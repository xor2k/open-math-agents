#!/usr/bin/env python3
"""Exact integer certificate for kagome-lattice-bond-percolation-threshold.

Certifies:
    261343/500000 <= p_c^bond(Kagome) <= 263103/500000
    (0.522686     <= p_c^bond(Kagome) <= 0.526206)

Uses Wierman's substitution method on an edge-disjoint 4-hexagon diamond tile
(8 upward triangles, 8 downward triangles, 10 boundary vertices, 0 boundary
shortcuts, determinant-8 translational Bravais lattice) compared against the
exact critical surface of the Martini-A lattice (Ziff 2006; Scullard 2006;
Grimmett & Manolescu, Ann. Probab. 2014).

All computations use pure Python standard library arbitrary-precision integers
(zero floating-point arithmetic).
"""

import base64
import json
import struct
import zlib
from collections import deque
from fractions import Fraction

D = 1000000
LB_PARAMS = (522686, 524400, 807907)   # (p_lo, s_lo, r_lo) / D
UB_PARAMS = (526206, 527500, 805577)   # (p_hi, s_hi, r_hi) / D

# Compressed spanning-forest certificates (sorted directed quotient Hasse edges (u, v))
LB_FOREST_B85 = (
    "c-kDA1C%7m)4&T^$f~T&tgM;o>F$~Cp0#b;J8SRWnzy!X+qP}nw)fVy{l)jcc)yCs%uu3t@7_B}8ZAjurf69jBgxWvNs$mR78oa~"
    "QbP?%X=F|6C27)RAbYef1teXX1YD5}$pS)>DW#FHlopr?GYLQopg%AR$P;Z#b0i`;AoC<DxxfmEfghKW!6>;Tq#}|hHI$;HV$so3"
    "V<`sKe3D;^1^loc0D@90DGvPO!463gDGWrU5>gUrmYh^73@gb&+R7=UVp0m}0`L@=tfZ7)NU5YdN@}UJlv=t9oo0tlGf3$mCcShU"
    "tg=!jDZQLoY8agbVza_}R%yGOO-dqXhx|FDcsVD;=8}p_xnZ0~N+IW!@=N)o*3tPPwt&<&x}a1@E+iF|3&XgGlqeU4JjKDcq|`_*"
    "C3TN31M}tJY|BYYqsvPbrSei80L$g2J<*9$6Dd*Z8(jhBD@q5VE5X@Sk_JRqmRd`drI1`%TCY`>>hda58>xzvAXk;zN!6sJa&_sZ"
    "R72{d)`UIOlFmifhI^_bwTH}w<hs&7QeCNoR1fq&QWvSd)BvP8@LzO8>3(!0$kAAO6x~FsDmRrnO3kEvYICWU++3O#-2&oTNVVmb"
    "5Z6j-EdMJtlUqy8<+hN!-T!DUca#=Jcal2FouwbqU148crKM_D>9W>M+M{-pen)qgc1Yc&YoJL?59yNBQ@RW<NRH_(?UDLO*QCDE"
    "ajBnl0$#{TX@GP_8YrEW21)0n!P0!-ygEc0E)9{A#0-_LL=Tr1OC#Vtj+7=yqu`B>l72;x20d0fA3YA{#!H!ECP=gRM0k@Er7SU%"
    "q^vQMrK#{*W92E*A!&;AQJn_wa+;JQX1X+6nl6oto*{jNnG-OY_y04|b3o6PzCrbjF$<)$@<OP&2;RhE=xK>m)Lbf+j9Dffk(NtY"
    "<dx9#D(HE&v<4)nyjI#Rt&>X1>!q^t1}Q1pDD9FqNn3%$n9Wipd5csbW-H8Xm8!_w;Jmj>)#V)!zZ2$m!+Gq6e7mJgXpdAqX0Nng"
    "+9#cY??3VZ=}q)Osi}NOIt<cWJ|aDiJ}R}6k4dND^iF_Rd-*i<cLq2sHH<kgWr(>TwU4<d-GUQOFJFfHyexH$xhi#zxdw0LI^5e0"
    "=?+-cW8me)+yeVHa7XGa--WkxSK1kUPihzQpY#AEgZvQA|B=)>=CSlldMss@pTORqN{wTlNuQ<XQc3-VG!DIl8n58IUrTl5H}F>8"
    "N&}<cL9g$nvN0c|@zEcl<|k=z%xCyrevxKGf0eG8-=v{2-=$$OKP2S-gtPu7-HQGrjf#<FRaWFI@XabC`BJnd8z8A=Q!WAIjKOlW"
    "Y{{{*El0^j4#<wo0T*}}P34KvOiqAN&=uh4$<@ItT8@$P#`qwIPaYZ*3o(AV9(-HH1m(tZoZLi?ms7}LIVtcgIwH4(46WoOa%-4r"
    "BPWyF%E{$+;L%=ADNl<@1$olKd^$M;P$nil=nQgaIip-#&Lro=ndKI8W?72KBKMEZ3Vzw-LNVDPK8M^%&MD7~$tC9osUzo+3(I-s"
    ";%+{<gqt5?3djxQf^s3C6@1&kYFoJo#1)l0%EchIIMgU1SCvc3U1LhgYIJG2rd&p@C6|>yMwf?uCW2i-t^!mA9z|CKyOP{gt}Ks@"
    "sRntfL;p484iHrfs`rSg3;FBG|A2Is>&xGw8_131hX12IoJw0bmF5uLUTy|4E#&9XEup7YF#cDb7t;=6+5;T``1M0~Gh({PlW-S#"
    "Ebl7cQ@hDM<Zkj5+)W<fc9&Pj^pL0Fo^m~_r(B2kk_XDY<c3ynxu4ueE^YOdXMlAC_@VZfN4f*#Rq_Bii91l9j|a&o<U#UuK3KlZ"
    "hsb_3L~aIpN6b)p7)TCxxZJ}UA&-|w$P<BNXrw$<9wkqfN6RbmXt|a<M$TxBh4pd3czLcoL7oYoxzI#;J)R^_ktfL;@MO?aU~MX_"
    "O_OKI)8+Tj(L8siydBSi`Pp(=caEIFohR?X^W<rKzPwysApZxHM+@csc#(WYUM#-=CZNUgLA+R=&zHzg<R$WJd8vFDFN1u`<qtqr"
    "v_k$Uuav*Q4r`#*a#MGWe8gHSf8y)pQ}PDLvr*m#oW~pGOV%d&y1ZF#%{R-F+%57Mv{gQfw#m1xZSq`qyS!80AwPs~S9h0uSl%t)"
    "#CznsXfK@OKB&82erX*5`ykXl1ho%C-6QfR`6$#rCLaghpkwl545#a!l%L^KQ2Vqj`Oe5M@mcw?d`@2Fo|iAl=jAu@1^KOfQGO1i"
    "_xLizUy;AcSLILm8uWJ!&f%IIWnY&c$v42h2|e8c`?h>fz9YYs??U~%a=d*HdiW2{^ggUTkR|J(EL)GErzf)NJ_Y>@dV4N^gH!wn"
    "QJ>^ju!pyx-^mBuPcZ*k_N*_Uzsk|pcR67Gkh$_x?g#7zTHC+m-yrGnA33G^M^0w`mD}5rGFXw6)T*S^G-YLoqA2GTRq1RaCB3RC"
    "8B|?Kq8LiNX)3dAtZX$b<*{kQ98sbbM~PCXvd>^jE|n|siVI@_c*<%!N~vQ<D{Ji-@bxL}%~<8B<yW@Y0i~!KP#W5CiiYErfErRt"
    "s$nIhMwGCcpoDP}B|%N9RJW2U`|V^(c{RC`&rGgdvr{M+?379_oJy&0rB;sGX_U@NTIe^OvQAB}v@+8x>+K9mPbH&5a3*Dwnpvr8"
    "Wl@$ZS(UA7cI7hg+|HpqwsR^4lw8U~HMjCe%>#BGrN5aMbUx*onqRqT7EnIh1(ln?7rT%$Qz@(zRf;Gd)S}9FyO^@TF0Oo4ODJ8G"
    "lF9<5l=9myt#mTVD8JRR%3r&j@>eadbOj`osB~2-KtC0g_huyplgdgZtBSJ9s;U^Mno=F4pITjsK{b@Ac1@+CT}wG;)mA<zb(EG$"
    "U4@Z)N-66frL|IDX#=>Vfzm{2s5Dj@DWlZJN)&0Lbb}dLZK`xPnknf~b0rqHPzK|cN+#4wnWX*;ci37fW4BRkwXG6I+9}zs_R15h"
    "gVI~+poB<Ai0`DtsGXG<y9@N$MTwBEN>S8J*=cuEl9297KC1`ZOHZW~>ZL4Jd&9l-QOcseN;zPf*-zPQ^j8wm03`z+p!~50DizT{"
    "rJ*%QNkaxJ!{BCqm_wDSXqYm}8m^2~Mko}IRJ!9)N*6R*S#OR}>Y#DTEoHni2u)C?D-)Hw$|U74P}rUfWB4~wG6nWGRYB@BWgMEW"
    "6ely3TlP$4BATTvRAwvj)*RT|T(IXUvFbdf4Vtf9wiYOJ(LyDtE>e~%i<Q!3iP8xzh2EDbOVDy<rny47p{!C?ptZ_&v`#5%uU7_{"
    "8<e%iM&+`yS-GlgQMQ5{MB9|o)^?@7u|qki>{Rv}yOfv8ZbiX+l;%LZy%*;9DT=yZd8h1$9uFv0$wB2ZI;5;H4l9SOBg$#}sA8$d"
    "lso9SLevw=J#<pJq?}Ts)YHlk>x}XUorUo^_`RK1o}mlS^F<|2y`;pem*KZ?MX5`!Lf_ZmJziJdqZ{ysZYodBTS|R$Te$-=(Y&i*"
    "^`7Ea|5FB=_my_m1BiR5SlT1S)*dTFdjjw2sq(~l27NqN(vug^$4jM_{Yo+LYo!f-qwKNYD$VV8Q1d<beoz{bk4i-Qq?qbw<&p6P"
    "_V-oM)o;p0<A<WDKb6Mh7redSN(SqX(hUEF+LEdRO^K{#(-bwkrm8tLq=r>Z&8-<~Ud>eVX;^(`SZbVVs|hMmgQ^2IRpV8rj>8<r"
    "u3A<T>HzGiAvH=()S}f`5~J3!ec%(T`fa~jjRe%@B&hZ?;~+;o5K{Z#u-b@3)OsXAorsgDZAenJElH-9N6FPpz7%Q&ltS(3OQ~K#"
    "snklq1C&~Qg3_qjeQDLID4kkTO|SO#Wl%GM^dy<ocPO)Zl4Ma!t69|1zO3p;luf<kW><576!zs*^Qbx1LTWCx7*Jfzt>y<x!0Zr`"
    "SDoq02jhI|V>iE=M=JpPE~u6T?~-a^b+NCA`j`|`pOF&kTep<@-YpGlrPVj2w7S+;2JCX`248t~w3-OLS5Oc7DykFIO6nI<8TziG"
    "ZueDHFZ-&gwbbhBe6@yp-B(lfJGIm$YHf81s-rGNb=76)A2saMR|l&N)Pty@+5k0DN2-n0=4ul)i_=ui27K~0Q<-S4=5Si5EkT56"
    "rM5)>s;y9KwV=~REd&&H+NwU$PVJ<&SD&E{Y8SPm8Wf$>Qch>J6Y2sryQ*cKu4-6xRqfbr>O8f(TFvR9E>?T06`WqGKeo3zN$sQl"
    "<MdS{vHjGBPJifmfZD_vs3wmcq&9N~s}XI8nl^T*nnW9>W)j0;uOrkk&}~O&l$u2wt!CB6z}#3hXY4pNmo{F_9XkQ)PJ}a^1aE1w"
    "I>4E%7LJ{w7SN`urL<}4U}w5oPMe{YjGYO7v!JKh>H>8R=(%c1F;7j5ov&8c7Qos<b)vIKo#ZSAdx=_4TdI~t%hYx1a&@V*LY?8P"
    "RF^xe)QV`ex=CHF&UV(QbDXv6TxXp+52z{DtJTm3Slg)9K%3OMVzb&mc8fY9cB^{Q*{(JeJ5&wrR2z$3aQ?g1Js?+|y=rr@Pd%gV"
    "SDT^(YAbP2z3UuO&#8yu?2o8NL9(G^>XO*wY6o#bJqc12ol;*or`1=^8MPETtCmLR)H3Ki-1P-jMi<q~Ab-_s>Y>={>J5<ZfKG3!"
    "Kh#?)rgv1E-c?V>-cw(y|EVLyeRZUGphnS$>J#;$`c!=c`jP6RkJan3PgFmBqTYyorpD3d;Qs=6sZJKJ)J*7=Iz_xzGov?Za{5+H"
    "N#8-u_v%dXLH(qD1U|v|Gt~Z~{#3t${;JLw-_$Jho4P=JhqWJSG4w<I6#G+MEPlcGH|*t)nw$PrmkSBKLozBx74$n+MWqo!pOA(="
    "BOR5e2KtIjloerA6j`VkvQa5SP&MkHGKeCdpP@RGBY|ABQwWp|d1$wYLNO>Bh(S%L4+T*y3Tl3c3qbB5#KobA7LO8ub~J?A(=a+N"
    "BB&EhK%Hq)lny0Bx%|md51Jh1_NPF3{V8EC6}li&ql_pG>POR}%OV}v>Cix$9u@UxK!a&UbX{ab#r>Jk4Urk;)3QLXSy6d^HZ+!I"
    "N5!-pXada%^>f2~9+V&DMK%2SP)&b+l&BRz6@WVag0ROzKw+Q=dMS!Ruf<SxtvKissHRpDHT9PQyEIxxOQYug@@N$;k9N>Rw3Ajs"
    "Bm9+7HB=dLRY4nQRa8x@j?U8>s3xj~F45X(w!aQ)kLscM{(n$&R3Cjo4d84WqKsN2lvQhtvT03_<26OOwPxrIZI0g47O;<&C_nIt"
    "wn7E8R_F`;7j5&mh8k^9jMo<VymlzoYY#nkK!0gRR7dNCWY!tg(>kMr{w{E@UD0WOH?$D-K%DhPlTaTt0QE%!Q9qzR%nv|myn!gK"
    "HwdNk2E&~UK}ocsXdD`brl8?yCK`c|HWIz`k3!?oDCl!E%D~2eJr-qR<Dl2^D7QBO<<%xaualtH$tb@!1r^k$qC(m<R7RVQiU0-K"
    "3{+H`iRPkNsG>F-75C<#65d=mqj|^(%twpS0#sXDh|01>s2p32%CjZV`%+YaEki3nDznunA+QELLTk}?v=041>(NG#)Pe1&Guw%t"
    "qFtyP+l`ufdlA<5qn6$QbP%K;JA}@m!{|IZf-a+@Xc#+=E};{sqjwVBMW<l?G|Hr%L1)n!G@hMBl>+C`M0Or!*DiqnMbyi?1o{e^"
    "!LFjW=o)&CuA>3o4b(7j6Wu|#VQ+U}{w`Y1?x6?hKj1!k1>e=|A!-|Vgr1?tsFL;s^i#BvJwu%W&(TEh1;o4rUZL&mHR=&~gLbmF"
    "aA$APF7_UNdmqrSz(+LO`-Jwh&uC2G3!Lp&INNV<cHhy&zz?*@`-v8NztC0o8%+!RL9+sX(Q;4H@@ulDfY_R<Ees${*EFpvd>=DI"
    "Tko0LGlsS2%+l(D$4f@E)d5F)$Edc=W7>9)Ydbtwi_$!8dmu{N5s21`X)#(w&8PilvDzQz*Gg%A?VuOXs%t^*uotJ*)Z(?U7SfJ+"
    "VXdAP(M|>uv{Qj3S~e}IcG^p(<<XLB=L0D<kEa4VwHD3OX?~twyBWx!#qo?<b}f^ZRm%)y(IPxM_~Za`0=a<PKt9NuAL<p*o_Ynr"
    "E~I7Ug|*LtB3ce!6vjohoV*yU7uVi+C7_>@S}o`@KQFB%YNfS;ybS2F+9$6Z%$L``cons3S|#wS4CBgLX<kLMf>pKOUNy*7T`SLP"
    "Xi`)SjRkAMxE4_Re~4fm&~>${{2#4gTzzd1uCINt8))0L2HFDLP&<ViY143HZ8~nEebSn0y@5SiGwrzDT$_zsXm_=i+P_*WZ65wt"
    "8>F??O6sjOLfUBkw6@wntsTs@)8=XIwfO)e9kk9`N39dcLf`<5HsdZ@H?50S%kHZANH>jG-65vCb_{pdf}{uJ>8WkRy)@J6t@YLV"
    "XesnQ+7;YKYi#$^&T0L%9e99tK^vgG#{;!pc(7JnAFS=gL$tBlP^~x_rY+NkX=%uCZIU)zYpxI1(vlI{Q9M#hPey4s@n~&@Hd@O_"
    "#%i;*aatRFJoGg|o1;wx|H;~IJVjfgP1U-^P19s+y7myy(CUzx+ANS2z!N+h^c-!mHW&6d5A6A1&)2B6KwGCT)S8k-+F!gx^Q@)X"
    "A$_?ftd-h(vQirrw@S<Gtk&A;YqXHFR@<hn(>juM+7}=gTo2>*S|_qW>r6IkU4T7to3yjqCM~DFS?fl&Xr-L3S`V^K>q)k2y?}dh"
    "JG5!~4(-3Vop2UAwG_c!T3@nTtKjU>4r+U~0c5Y%&e;b&?bklU9ne0;9n?1JhqUg_VQs5^MBAnx)do7pwBEoV;8)ynINRe|w%`fv"
    "uzpgzq@B{nlG9qQ;2AA9pvIqvxeLHW_)qK0+EnL?cGbD69dxc~nf2>h7X5}c%ekQy58l*L#oyBAIJdPN`W<bab60!e+|yn=|7i=I"
    "``TOQftDD2s6Ejh0Z+6~&QtA`_Dp-LJ=dxQUud!PrB);O3dXO2H^5u1PVk+UoW9qB`Uj22f7E`#t4vQnX~p6{YnkY0tzqzsHaG68"
    ");Rc0%Syj%Ip_~<S=>*pdGME(oBq~@>3_7m^e@E!)$&nEPo>Mc0+L==^|}=4HL0dIpt^2=)QC5ATgQ5rprv;W+IlNW^nmW@J%Uu<"
    "9mjMIvRrrdXrNC}=)I|@uh*mWlt5n^t@oob`oN%1A4FsI!PKu0p#ePzGM2{a<7m7-A{f#~2E+QOU__rr6ZFG+66hnTJ}#I{KdvW-"
    "JSp^v!Ib)Zno3_lQ|pUq8oh0NTK&A9PH!KdUSCc#=re;E^^WnG^elQN=r=RyEc!K?RbNZ9>0fDfJ(r$cUr%%B8)#1bl%7*x6wIYJ"
    "i_fj+)${1X;`8cTX+C|po=;a<ejTv_dKJBpZm`073B8D3S}&@P(~IfFK}rMZSP9T2fl@$eeM_*6elf1BzC$mk=VRsdf-F%#q9^Kw"
    "SOtAou%doKucV*UD?{BX`f0tYenzjRmu1!UgTWg5MZKn;$ZF~Z<7?^t<7?}6K`OKQdMDOEZwS(jHPRo%HP$ETP4y{yGyQs8bNy1V"
    "g+7e6)F;KY(nqm>^$&5a_4axjeRh0Xy_4QnpA+9szZGn+PhlPOx$zzKt$JsDF6#pQb=4QLZu%0|UEi(u&<6qs^q%@by_bGS@2#(9"
    "ee|z!ef48{KYau1ufGZofSw2HZ-RrM=fV2B;1D?Tq54iXO#c`hp$~{3sqbZ@^wA&}^)dQ&HdY@MKTf~T#>0Lm=#SY%{Rx|-KWCGn"
    "_bK2rRsYDQ>95&z{VSWHPmP<Ye`mAwJ^C#D7n`lm)#m_n^}lSMZpP2oRlYz+e4&0pUj(s>^(BD8m+0H{rTR{N8N9jWV6V`l`6}4s"
    "YOvSn@qDcw;_LJc@B+60adBY9Z`70UO?o(Pv%VpI3;1mXw&|()c0CP{EN%zn->GNiyY!TCyTRTA_q12vukX{-#_iWP#UIcM@Pm3`"
    "en>CE59^uYj>7seeQDfrIG+=G8GcfqAAd?O$Is}w<Id_^<Ih2k^T37wkw5N|u9=tgN%)e!BIdFlG%xFu@fAJJysBRVnTD_Hcl7J}"
    "bbLdPH*V;u%^Ug*d{du^Z|Pt3+wdd2qdx|Y#N5??==bz__&@!ZeqUdJALtA5Lp`<eNUvZ%)>|4+^tbvGeJOsbztNxSxs7M~a{OFx"
    "W4zG6>M!+g`YU}key!h(dZVw!Z}oNfojxV%J<Na5zw00MaP%jAGybf1HNWUTq4HMzRcF!P^s_PF^&R+!z7zk{zs3C0cjMoBO5=~7"
    "%J{1fH2>-cOv%`fWn-<W7?q+_<CuwzJu%w<|IuMoGz_DXVH(#=Y*-*Cv2ENmiIK{1jMN4*(i+@|HeBNZ7N9*N#)vY6FWNXA6JumC"
    "d`5C3)=2L28%d0SQOpQ}jx)*_@x~n-GVbEAkzhoOIGkXlfRzV0sqqjeGpa&V3XtkXN@Gn-DyWefNCTubUgC7dE1Vv3WiZO&jK-^&"
    "OweOyV|Y{+qq33J_z{!MNFSZu$P<;rm>iYU_=<BG1&!QB5hIV0-^gn;!}*L~IKScf3K)NIL5L{?^$HtpaS^Cj)aZhX869wOqX#Zw"
    "e2*z<7*;8xtWg>$W88=;Yb1#-XAH&V4aZ7^x)mU{q7mz>WVlvkLs(Ueak#1xWmSV*)r}adhS7%9G}@9{MjfM;(T>yxUB~D^>KcE1"
    "^$Z{W$7o>GH_8MW7+pz2qqot}7-=>#x|7C66Od%MsgWEvGZJxgqYr6e^d&8gDS=i-C*xmZr@yt)-DqPp$8C*XMq8r=ZfCT{?Tw+N"
    "1MH=v(ckE3w8Nc@5u`KNosE&Ci&4Yh)#zh%Go)a5i0N*OB|VIBq^B{S^fD%pKH%3E=m!ii`kMod)y5!Wlrh-I78qg-HisHt$S~u$"
    "G2EC-Mi`|6BaO?jx`2!}Mww%b(dJlVj5!Y8#yBJBj5j736Aa>?WQ3i`Mg&OhOfk|pQ;q4yG^34gy3x-+!^q;yFjW6cW2-UK$m+~8"
    "vOBYl9L^jgC-5+KuCdWS&sbp0H&(#chZh(HorOjrXOXeYSZpjZmq7ic#uXS{HI^GI!K-dyrSUqj$|&osHV%^2Mmc8<tgkiJfuzRk"
    "jf&0&<E($9Q3h`^P8yqyf&MK<1-#YBgtr-0@OI;-vE8WY>@eQO?lhFZE@O|e+o*~67?;RiBaeTdamLth900i;IB3-IAA-7vjqAn{"
    "qla_U=;<6YdI6tfj~l(66GrdYldyiu=z~u~4`+-4_^ffwIA;uZ&KraA1!JUh!I<H@XpD9)8C3$8jgk0@F$!Nb#^P)6hOQe20ym5a"
    "_=eFXa0~9@wlM&B=D%a)H18TSoO{Mh=RaeJdEaPeJ}}b7J~W;hkBswy$Hp_`u`%Cy0{W@Z*L-I5GoKraofpPy<E1g)d~HlL-xzt!"
    "x5iBWJL7}#-uMIGtIkK`r1Qy8%+E$+^NWGZug2WiZ^j1ycjK<}!)RgtFdjHRjjhfv<FD}>_yhbkb~=)YOxav&D&`(XHQzYM+~;WK"
    "J4ZL)JBEotJ~_nv>NqAhsoC4l%pVRnGnvB7W_o6v8D&oLN1HB<F`N2)W)zJzH~9Q!3=Nn;ke2>9GeG0bh#7AV@P$B!%@B>4y#onm"
    "geI8(#U?SEnMutgG#TVf4mnepscA|x3a2vD(KKcTn%2xj)0r2{^ky8+U}mKm%^u*H&CG0;_GJN`)vOiBZYIY$%<g6mGat=q3V$v$"
    "H%LD-k6DQ3h5Y%<6TbXrQCh$p;4f%ariIL&W?{3hS;Q<wi<%o_i<vcPakCaJVK(=bH0#q+W-GI_*^rhoGy2M!iMX6u0hc!i`4Y`O"
    "W(A0=Xttu2%r~)>A$JwCxmne0VOBFo`l~}+O|!LG%WMO5r?t&aW*xH$u4@+Y)iaypdS)N`kJ-emZ}y`N%mK8a*~@HX4x)`AXA^S>"
    "ZECKJZ3cZeH%HMHFxS%Tj9Zyq@W0S+Yw&GjcE@eaVzKSaDYU&g0CzAunjOHeqd9|iGH24x=5${db13c#XVJ}^M|(i7o<J|4x4DG&"
    "0o@nqXD+AxOefgiTtNqzgUx|vGXEgZgUvN`h`E*yHMjYPnIp|%X2#gz<|uQ7IR?IC%+bIYb0QvVo{t@8UZ&&Ci6GbLBy&gXWOKHE"
    "ih0~O)!av?nfrm~bh<gqoMA3AXPSrTEOSU;w%H!fF+1S7X4lwx=6sM7bb*;RcA+`Rx5)fS7n^735_1$@YW|_i%=Llg<_eIBcqQEL"
    "Dl-LMZC*3ing&~M&hT$A)8UO~EZb!I*=AGrZ!zJ|0F$%r=23Hp8DTrk1h&hpiFcbx*&Z_&-fO02```}to9WmAGao)+wgl3%gJvsy"
    "$UI^mHZ!v$W;=Y;ylftW9*>(H@d>lD@1!}@f6C0qPMi7J88fTzta-ycYZhYX%);!vIo@{x&ikTSFmMUxFPS6pW$6D3*jLRmzH4S#"
    "b{*^+u!oywBD-bA<J)FMcGpaX??e9&%*O1YImrLW^u<0l!}zH=Jn-7A75moA<a-Cc@68bYX!c^C&3=I|=7-p?<}Uv?a}fJ({s0;6"
    "|7q67zfB$gF){vYj%I(&tg#ZF>XUI%pMom}R6KzpTmfsiBGz$5pMf#_pr<j6r!xz;$2LCTCzxUfhvAzHGrW+wIJZxL?ctjKDD1=0"
    "ID%vF0I>StSe!f7kK=IwuV+C#49DS(EFN!SA-tJ|@fH?=xC9^x9*>iPPKGDq<oI4}3cQD<#CusPoEl_WAPv+`i%+q1crZ?nJNh!<"
    "i!37^g)`w}EHj>fv)~gfE6#_r;TtSF&WUpXIdNy43+8g;hb#}y?8}QEvwRSfA3tRU@EBYW7Xq1x3*$AhMQ{gP6nDhMa9>|>h%12`"
    "#+Jg}aB18fm%)j+ES~8r2f9429!SK0Sq0q8UlGf^5>|O-jCd93p(^C6hF8Q^hg>x<<~4CGkaoB>Zi(wcu6j6%{{wbI+#%2i<{RS{"
    "K(^Q>pqt=nzNYwJ+zj6fG{=<!@Habdg_H7sLAS<ZaT_?FwzyNEJx;?rK%I`bUu-Ab-`5#W^moBoc~|JO8_vPI!&(nG_nts6*kf<#"
    "s}Ice#e;xa{(g9guRku#2SCn&xOHGKoW~G6+cy-CgxeX3hXW&U&A=#Jo{xsOF~C@0955bN;S)f^F8O5ar&ICa;4~bj)A2z(9Y^R4"
    "oIq#dId~SHi)Z6)z&vLT-VUQf@$>L5ya4B=3-J=X5I3QVa38W5=9b{ycqwieT!wcAm*Z7<Io^O*;6Y?1UW-@azH~JnO4eZ6T91*n"
    "0dj4Gm`xC~8SE{19N7W(P8?<J0=)-61y<0#cqQG3|6usHTWddFO%LET^dMeK4?&K@_!vHdnRNtT4IahZI)+_f6Fm+&PT-RuTj?pB"
    "$WG&K><oT@&*47oJidl6;C}2P{(&#ze!)xlGQNc0;;Z-rtX#)8!0#qr8oUMiHnyxg*tYIsV%@{k`VZd?-iJC5pw2_=S&yL3V;pTg"
    "gZKR$zr-(qmv}#Wg;nb{{)FG)jKR0i-#dtT4>2FGus-6C@t<&v^%;D=U<G&>{}q47-|)Nm@Ayaj5BwWC`-6YtzxWrv8T<<|l9iIn"
    "mSU-vYauJf(yUxux84N}D?c}_!W>(|vMk$jEN)T21s?%;KosD!#)w!e-tt=+fs`U(1wlHHIIAOxw>puK)tQ8?MOMV>N)oKwB8k<V"
    "B((;3$*i6vx%JsfVf7{{tv)1`)t98UzFTRm7(1;c>~z*ZlHM9bGFTxyqcwzNvWAk(R#H2QHJoI%mWXWDNRr*kXXUU)csZ?)UM{fn"
    "SUtSF);%wuHId}E3RwlL!(KsavRBBGq6%9hL=g*nMXep8m^H*IZmsr8STjXQE1y@&Dr=R79?Mvh!MY{NS=+qw)(k7rT5eUaj#w3~"
    "B~B%4o2X)aa;jQ{R<jhZx)n`pSf|{YR$Z%>6`-}PAgu#-T`NrMS@*4ftOQ!$N&=*&4XlPB>1iWtx7FC%L7G^tyrxzwtC@8}G`F6*"
    "Ev!9GOKY#w%G&4r3un^WYG<{vzFKXq0<@jA$ZKyEq8+TCR!6Ig)yW!Zb+($&E>>~c)oKCUa=Te2X?N=^>0u4CdRoz5FRQxfZAICA"
    "tV^V?HNfg;O#tHT{#GY%0PJy~RZI-B2GYS+5_^bsiwv;_)1lT(h#pFZTf+dqH^NF|kF>71qpV4Ev^CBeV@;!Dt!ZG*pyRDeVuCe?"
    "POu)j6Rl@t66Bn0&8L&CJKhv)0i9~SBGarTbh`D1%&;bUGp*%x7VK-5HBQX7vUzi?ePXV)n$EM<(D~L{y1-gT7h3D-BCDgf*xE>!"
    "z_~BAHq&L+KySHK&|YDwY^8<RDr*N_V;O9%wZ&Rzg}wDwDz?E&!Zupz*d}YG*bMvGVjZGet(o37tF_o}9kzB@+1XC(g1gHq#CBWz"
    "tUXo{w%0mM_gN>s{jk2@I!g~&dF+E=AF?jc!%**tmB@}-Z>*yh^^RE;*$JyMJ8gAhXROZbtW|@ZvyzDO)@}Eq)rVcO`m)PbKX%3H"
    "&#qe6Kt{3a)&+6H8pm#0@%Ali0=sQZWOuCpth><PJ<$JI)7gD%276$AvL0Fs*&}Nadu&PG6YH(@#L8elwU)DI)^m{6>;=rdwAQj$"
    "Ru22MwUNECa@lXK&Fr1Eg}t}7vkz8&`=hm!eX@43&(?1C#oEKZT8G6qYaja#d--AY5kD>6`(=H1e_MyyAL}vuYdv9-eT>QW3#QmF"
    "nQFgc$bQW<ySC8nx6H8r3e!$wWBVtw>_5!5|1x58o7lN+$Cf#@^V`gx>Tz4=uDwtQJJ$2;upMPzcBAcNb_~SE+J5c_J78xQK|7Ae"
    "*&#dL?&gK;1Rl0uiHQByO|XA@N$i7OQacq-4!Kj<X?aRJD^F$T;Hm8lJdK@;r?ua^>Fg<9dOJVQU}v#2+ArNqpflT}ye#%tFRNXg"
    "XS1KU+3nIihh2u}w9E25b|TMfSK|5X_g;Rxpk2VO$_v?vc47M&En>GLMeW9{m|cw&x6{%Rb_2VFU4xXgyV6p2RZ`k+Vwbklkuvr~"
    "TGnoEm$U1V@^(FvXvfhCc5zbCZfaMu>yXNJOS_6))2?dQv8&lN?CN$c_{Q^^Fs=pE2I|<&NnP--XOATR*rP~&sMEk60~F>Bp-w}4"
    "0Br(!n%WadGtkZLMx+Jk);1yS?KGsbz0;ohKPZ`PpCk+H6(9*@g?*i@w%4+?wnWz38$eo+E%rX}OhNWQj(xEI{q{%ufIZDQV5edS"
    "?di@TI~6%(H)MzHSaQVvZXdO0JICyA<hVVEoq(Jt?I1a2pRrHd3)vZak#oV$Os?6{<fi@5zG>feZrPihhxQ|o6y&k}&UtJT`ow<k"
    "Jhf}k=g`MH`!iGw&`+Sh!uY$rmj1AR**|PXe%gK6FZ;Rk+kWBvu}e9BVO=H(L?MkFl~g2%Tw<7{AefY*7O6=ItU07SVI-Ca5=FfK"
    "Q5n8L9zz-sAI!&+=EP6Rk~ort#FG#SlW3k4awG$i11U&(o|2>{X-F$z9ZgR%k_==E%}jRE0;D)8M6S_d<TWi0c}kFXv?S@rN<qHT"
    "L}Fz~J+Ks3o>XQPNgq~;jAvCyHBuF*M#}Q)qz0);{Ja*#)&}1?KwY37*~R`L`&oU`8oEr$8<KxXLxOlC7&j(mcoWhLq&Y}A-V*w1"
    "LsrnXWF^p#wI{<!2dLMHSfS3O8|gyEldfa}u#t8pIYZsZM3~(~yOW-z2hfvDCB4XQ)|)g8^?|j%WFPAXwfn<4^d~Jt1ITbPkoZG`"
    "NQ4gtdnoA;8b+o-l~jBL_>TfclcIba)EH0thbEEAd@|&mN`{4|L0{9MuNmYznMqdDS>y<rO%{+j<T05`o{@RvIhjvhz|1DPkSr#P"
    "$mGysvXw3&iEJr3NS2WubOqT(SCT4h73^&_ITBg}XSkM3VC%?4ww~-E8_4O<MlzjkB4<OJ$xOC|TncR=mqS}&Z5!0tPM(k*<P_Zr"
    "wRS<R-Q*>#Y+-xJ8?ul57uruQ(gWl{=pd{eg8mMZ$Dt#z|D)s;J4Rl!<K!ecL7oDqLMOrJ6!{i94Y6m)&(K+Nf}JD3L+6PczCiAg"
    "i{ugr3SWkrS0LspxduFkZvwwglJFZODZdG^x8Uq<lXv6}@xpgO--Dk1BX>jhi7)(s6yOg@5&j5ze@x=SPoU;gLc-5LKPQp!3z86i"
    "32*WhNfv$$v2REf{+3kb??^TN9?ts%>Fj(YpUEfSGwJDkA#3SZ(%bn)Mmyih2Ks}Hb$*h>@GmmS`Az<i-(<4$2hQB@1VE-Zan5BL"
    "@04;vP8g&zi#W+aiaTkX>ER4cW+#*LjAnM`hO@w27H57qtCPdY<}?Up2c6Sd8qVb`3+HnRIt848P9bN6Q`lL{ia5obqRvlR%qas="
    "<D8PtUs?+6(m)w!7c1}V3nx00oeIu=R?#`YsyWBQHJuZzmea_o?Yw6HI2XeWoKa2#XAI1YbDB7fLrtA#AXA*?P8X+z)6;3~v~$`z"
    "-GG5$-3_;QIy>!Qt)mmqJ305mot*^U-FY1D0lqz*)Vw#u_ICz31Au|f1ZS}GE<6<UFsCRV?iAxAoUzVGrvxAEl;LBXvV4LwC^Qjb"
    "CIM3&5}EGIbY=iEogs9#vyRSj;v#dMd32sLpDu6~ISc>C7P{EUOP4tL=u&4n$S%6V$sAef6sD`3B6PI_@7dW;*E+@NI%g1F@9cFp"
    "K)#L6E@zXo&)Mv3b+$OW;X8wFb57Fj&Q52Cvj@KO=`Lph-R&%)d%$lmu+O<j_dA#90l2?|PRYn&r*!0`a|Wbl<g9beIp^GRE;;S#"
    "6{jM->QtiFoEOdw=e2Va=5IM~=xwKA<c{->-i7)5PRZ~C=aKW!8ABgC%_C2px%3(A?K#wa0d-$FZy{1*Z$Q6wmecpnC+CCHKJv-w"
    "82RdCpx>N~^t)4x{(yb`bbf=BqAE>JHJXwd)TWr$3)wUeb!eDU8la4ZC<ogG+oN$b3hZe5Cmcil)Cc2O&_Vhj6bJM1RD?owOe6u~"
    "lhAB5Da}oj(TS1dV5g*GXev6Erlx8n4PDOC()2VPtY?6=j5I6F1Z1W;X?BRs0pz5SP%hB9XjzsUbbh**6`;##LAsn4qC;t6dXN>N"
    "*&{`1F_8JRI9)(X(1o-l_>`h2SZR8am7&9EdAcT&NTVYaX^BuJx;9doUSd^gby^Mls?+t68nk4jCT&G)(K@s?y~XO#O_92^KK%!%"
    "5B)ZvGigKmfHk7OSYxV(n$X9rDb#8PG0lM%bTMrSxmrPA|I+4>)^rGML;KOTv_EY}N7D8*F4B<>rkx;HXBy4B(gCy^^>`1++mlYA"
    "y=Xk|P5aV5bRI+vfvAPxF@z2R1_MLrp~z4=Ju)0>j-cuJNT@Rk>@kpUEIk$(M<>zoG#j5lbA={S8k$Vsg{RQi@Kid3PNRkSbXt_p"
    "q{V^#ky+FV&!&s$TzWb(kDiGvgj|bg1-^uyk1VBC_-eX_ZlKpA8|hZM8OB>^RlbexX4~l=wuA1XJAqwvKif^KMfT8-k-ap?_tE`y"
    "A3Yx0PZRh7dMtd99%F}SDt;L5;0QfSkJ4|EWAp?)4!xhC#enaTlk^NdMN#-Py#Q7@ewJRO=cq4y9%^2ozatlEHGT=|UWU3?=rxf2"
    ">^^-#AJBL73Fs#@D)NjL4?U-E=qs9xzXtu5%IqDb3GZp%$S3-het~^|rH>=uVDCR@tI$tcmj8lUziD~kW%v(G<bSEcBvysXtSTT9"
    "6jqI^Y&Sz}57XG0u)+2-iydM%JIn~<%mFCC*$EcI&aqflB;;ooS%6()aqOQ^h+Si0X7C968%bd4SrV3kC1tl+GO$yyj4UO)6G_F="
    "vD9otC=Gka(z4<(O5o{PmjCzU8Cf!(iKXP3St_2DjgMqw2?^O*I-Y}-VmVoPmW!2Sd01(d7wmj2E6>lyh6=#AAS=uZv1^gS?0UEe"
    "_!ea)c`;T7vX^BgSUFyjmFJ~cA}`G<@G=lvhE?QcVc+GzE)RQ7ggsY)Jy&FvLH4sMYzC{wX0hsQBdfuVu$t^BtHrjkI&2qf2>Wi#"
    "N`;!R1*|FTyE(hUTEf0NvF@xhTg$paOgHuzMtxW>wgbKy68f>}tUsH`2CzwNAo~#+1ojX%nGJ>cVQdr|$)><}IvWl1W7u*wmQ7&e"
    "U~W9<NiaVd&SeVdsVoJb26_fd!)HP-v)E=f8~U2VGVr<3&s>&~&u7&`3)u6>LO7pAu(pKd;7h@G87sh-!*~T-%~k@dSW&(j=GU;|"
    "d@ancV_VsJwux<EITALqED4+7+_u1(ZG|)227cRFWxfOS&i_%B?}2mL3+K8I_P3wqOE>^M9b`D+5NjPi3}<$PeTf`}^<(f>jsquH"
    "frOLbbBd+q=a?^Y0p86eSib^icNMq>_i&wcjND*y!cBNHx7btozK+~sPuM+HDD)r8!tcYL9>Cc?1Rk;H@GZxmK#r%-=QCC}^c?Q="
    "1xuCi5^}v_uR+rCH}HPmvh@5NoY6b>EApOI41Z+RLZ6t<KSRE+EO+P|oY8j}|6sZJPxhDn0)Den{0}P&WKQ_Y3MNRrJePSQSGdkq"
    "0P!kZ`~UxKgcnXQd0LKnp@_wAg>0Uh6CR3C_?b|ijB}oZdprk^g868${X7*9fE@%ojwj{uJb{OJDINwL;h7SW!dfyuAe0<*3SK-R"
    "B`=te3hZ>eSR_5v&%mqkj64g^%q#G$&{H;;%MNx9UX|y9ac-WU=Yerv(D`^JUXT~#g<xD5bP=F9KNKm!S-2$c6e`8b@zUT^26Q6i"
    "t-yzcD)W*FRlu$aROdH&4IXf7@R$CYye+TENBC;-vu<tPnAhfE(1Bnbe%`Iihx_aC`n(?R2HXdH;vZfnP#^pn01bgg{0VT)ZOr@e"
    "COn(lgx`v7%6sx=ycdweZO#+j7QBMnl6T}S`CYdaujKyAr}$d)Y@!YLwdKov?RW>?j`!y6`D3>u#C7CZf}J2=XI{<Ug?9z%;C6@g"
    "9=xmD6XtsZeR%$0U(o${U$;NM5<7rD^AF?)_(1OW58}~*!Mvdu!te1R{CVt9evA*}BlvJ$LyX`L`A9y`H;Rwpqj{ac7=D9~<%z*@"
    "d=($heg27jdSDWt&L{Ij{waJKpUTtwX7E{jCNP`N0a?N4@|j{DPw6h;OZWnQjxXd(`6AvpxR|GRm+~cI8DA=vgWn3iT&(0P#40|("
    "znWj>Yxr7_p@DTgx4RyC+Q2vSjr=@N%H70ExSPRe3-1!#$_u&M_+hb~ALTpXyms=FVi(Wm+s%*gJ^Y;5!}|pH@*=){d_Tw~*!4f|"
    "0X`sjkT-A-fzKg+jUNVmgg17N@+LrU-!X0kj`NfJ1kdR^341;TwNCRZ{0zU!&%*c|9~V3i;|q}QB5(=jF7xj070_3KYru8jCchDT"
    "i}&~6hP%DZzlhs>cJL0r3)0xV%a;W1@p-}j;J)tjNAO}61RubiJ>=co$NVY0l&2tl-DmJlp7U4y1^)|Q)qM@;@rJJrzU4ppJH9^n"
    "o^J?#fIWTWviphW@;>vz?icX=%A301_z(V_H+O$P+z+VplXrA~@xs2}yoC1$>ip&Vf|A?ImEGR1;;JAo1IW$hYOd+(fazv+ZI`;l"
    "&E#|3{9qMunfw3$wDg4A%JbaO{wO!-M!PW}9X+2r)fejqT)!J~<J_<t4}{#i!HC<>m*5WclDHY%q;7LJnfoZ19PAWsMmMFK3V0e!"
    "?WT9rxSiazpwqfH0_ohYV08np?%<Wx%>-nIKC`%e!0HQKehOxHXL>o@H2$10m&={w<#v~OdEDh*Ug$F)#OHTgfYseC=oWShxl&wV"
    "SB@*<mUWA|P2FOki@W9A5^e>zq`TKE<+gH5yVV0_pk`T!DF^fAfkdDJ)T`+J<5qGTyOrH$ZWXsGNMpAe%++vff;4t(x%GfHZf)2@"
    "9kA=VjokV$-vDR`G;%uy8o5d0nnJE-kiR+f+yd;D?i;U_+uHrtO&iw+=G(d*+;%{F_lwsN#+{&_&hC>y7tlSxzo+X4dx7rl=8NkC"
    "x}Uo}zQ6lP3~&dz1KmktkULoncBhCT?hJQ``&|rmr?|u16+jI!++FDocQ3mm-1)#$ccfcejB-c2que3hX!nsf#yuK8)*bJTa~HvP"
    "k2}FV89&jT>`rt~#ZLk~*_{p?f{gRssc>e~+|k~2cQI7@BWAc4<7dMBEcdaP?SAm)xCh(??t6EkyC3)f85g@t+~vS$vDD4wEpxw#"
    "<?eClY%_Fq#9ak`t6j-k<DPWaxU#p-o$al654szm-bQzyyUE?<ZgEF?TOno}<lgR1@OHSn-JKA(3-oSxy0^#u62BL6?Sr}fkmmr{"
    "2O<72=%em??-;}$hxrq(5_QTQ9y;w-@Xolm+%s->&?iD?-P56S?wQbe7l$sm*WC;54{_0b<z8~H0dL^sZiTM6G;|f#t^wEGPwowO"
    "hIbR*;Vt)_dmDPb1Ml#T`y_PN{T;gJqVRvN7QXMA;Ro(*?~(h&edIdf$1V*&bt9o?t}px?;$FBfLE^%%+@IcS_br@S^6&>YMfjte"
    "GW^*Mi!X3yU)}HSHvqok2i)sV=<SzVO#F6#i9c?Z@L#wCNhm@VlBbA7p^C6TqF-1Olfs4w2~#)%iwwd7Z3_w%3lWhWM)Sf{^zfMA"
    "APd8;SRNK)Mc5Ply(m#W6fIVTV?;psL{P*EKghap0P+Pzw@{pz>cxvq;gHxI4vQIHM9lOOL{gDN%=VIsIbJfc#Y-;cc`3wRFQq6M"
    "N+k|@sm0}R8nM_*D~@^TpwIN;dMJZ9>17mm!kNS+FSE!avWP+=t7sj{Chmu`i`!lfamULk?s~bz<8W^AB%DV)4d)fl!uiBwFTZ&0"
    "6%bWJ1;yKNA@RX0EIxWg#D{QE$X!f)^NNd~UJ3CzTvB`qml9vYrNy^!8CWX|loLP0<v}M3J*tBEBr1qM;fms@s3dBO%AyKLT~Srs"
    "5Y@yJQC-v&HDJCb%+&&F19gNIsVj;_>WLNNA5kq*UsR7Y6g4A_L>i!0q_Hr)CIWj+MKh3kk>+BPXdyO>mZE;7m0;e#B2T2XxGCC*"
    "rJ=UswrD4sMcRu_qJxO>I*ONI#d@8^Ytco#6J15n>n6H`d=x!I+elB*JJL(EkMt28BmKo(F+da!4HPN8L1L&FEb4`ZilLEV;5S@M"
    "79#|Sj1-f^C^0fJT8tN?VV`5fI58IHCWxA$iQqFyjEPJZV<S_<xX4toTuc*-#B`D0n;|AeW(qYjODq<%#T)>K=8E5;d7@cpzE~m_"
    "K%Wc6EAU<p9?M}S5`w?c#WG;Im=#$eMn_hPWsy~4jaV&KMAnFTk+pE9>)>6i7q`R)*!M=UHnIu!xmmmsTf|n7rQSB!+jg<s+aXqX"
    "JHcm{I4pLH)!rVFDYRGY6MKao+6Q&_L)?DxD0Bc~4~nSJA+a@bSZwx=K#imDu8xUI;yA>g5NEuT;;uL?&Vbw(XT?QvPCOLnL0=Gi"
    "BNyS0FF~$L@YXJi>*5M<6}Too!1tkdLrjm{6h|YsL^yI=R0-V?$0B#d#Lzvc`=59V(9nHxJn{f?JP;=$4@HmABatNZSbXuGz@0sX"
    "xA+YDeGc#Og*Y8~Db7URh=HMZu=XDK0DKgeB46S6`%Qd_{1hnsOZ@hJi$C69fubbucSP}Kc&azkL!J&ICm3Fri0RGquovxFUW{jZ"
    "u^#d6c#e19qn@3>Jd(h@N1p4&d%}C-d0t{D%6lA%2EQ1<=lzE7AJ6X{i3B_;D(Io8I8P+RdwNs|YK5Uz#GB<M@#c8RJrPOaE$~u$"
    "|3y-Hi@elcS}zTd)?4bO^Okw(z2#m8Z-tl9JMCri?nE+sBSKlcLS9x+3uW_ed)d9&ksMxbFDLYt%L^yu_8xk9yi#6XFCifx^p@Xy"
    ">J{*wc?G?(p+eqAudru@ig@L{qTo}^EA18cet0FkBnc&<-%{RRnCTKK<H=EFy<`dHJT0m`^qdGiSAg6Vy`Q1V-gK{;SHr9Bjfd}p"
    "NKJ2|SIe8^)q(kj-l$Mx&j>Z~)_G06mR@sjDtt2}wDP7#{`G!DT6^)4HeL^}t@k9-&g<xP@JOhmcRkX{GsB&|HlZ%wey^){)9dCP"
    "1h4*~o?aiX7tq^#0N<<$ec{aeL7o2IKyLu-YoPZ$G6?Dq@px#ccPlc?8|4j$J&pi9()$A6><Ob`eYE$@8{<vz#(JU9IMCz0EC~}}"
    "zY}4<li+?PL(VC{RA3tHc{=QQruQW>3)W}D9nFF9T)3Nga3}L2*8=amw-DkNd2d6DVQvYq6nvI>9V5%V*O3+8dT*t-$y?=Z_Ev+v"
    "2K?8;Ij@89dT(B21L%!##+yKI_VOicfqiZD9(&v1zP5YSLOZ-?k)7V8&~A@~_ISs=y-@T2I<5vNv63Yk+taVD7u&XNY_zfMY?4hj"
    "wr$&Xvf0?SZQIGe=bt+FRdsjaR&~!zvIjZ-Lyo<8Tl-LZKe!zL_k%b;6cL3S2Ja)_a1^<YMSS<iBTnMQRJAAZ9!^EX^k*=`v#`%a"
    "obcx(UPWAt$QfRWcpGsUxvyYmS0g@P@;89*5!dmSZXx&Wh}8BDV(vy13hyERL*#!Hk<>qqsA-?Tei{+iKZD<MoV|#+;a^6a@vpFc"
    "9g)_)LGHKkc^9GGd+dFP_#E*O_=G$8jQuYW3Efxp@eTM6{D>$T{=^;siYOUIB13ItlEFqHWy7eXR2YrKAkl%C<T{H<sES42vRH(v"
    "*yIF>O}L6fgo;bDuy`afiAR30_+&hZPkyrmBsED$tV%?p@x;WdB!rL%k_q29JRr#xCGj{TDHX>aCk2@xsg)#!nIf6ECYBhIja!mI"
    "Ig*rkl7WOIvr0-zvt%TzN>1|g6eK-KNph%EBr__d2Xd)2BppdhDzkLhOHV5C4A2=#HJ%ANGbyC9kbXQX>Cdx~T0A?cPjZm4Bqu4M"
    "a*-Y+H<>{4kkTqInMCrDvMN8BLJE+nq#$X+3z2oaFsVU`kgcQ`*~E*Jv%Cbkz)O-cq!cL)xys9sYrqYlmMTkXt8(NPFHdgs3gjWL"
    "i2RjEeN~yf;8n;=prNXYeAR&JWFWpx)gPpps!2ZcTI36_O}+vxRUPt;*CpTipJWiJM}G49<QH#1sAx!-XoQ@NNhj5WbXHAq-i!<;"
    "&B+kbf}{~GNm|j0{6$)mo~jMWDcX`;q8-UC+LL^u1L;IM0-Z=d)tU5HT}V;Ul@t@*NO94fj6hUL(F3|C^7TT#zsU&In~YR_VE;pg"
    "lD=e&>PPB`{v>%Y0PBHdf*J(>!6Z#EgftaHVGkqC#c(oBjUX+>NYYA-BFll9YBX6T#$cvnNjou)%vIybRxttdo=A3zNo1Fpj2u(Q"
    "G<ZydWD2H}hhzr1DrS;(WHxz9=8%PCE?J}Ikp*Nvc`g=^7h)mVpcaut!D6yWEg_rLQur<-o5*tL6~qNANzz~yNfxXoDT6g6x?D?Q"
    "$aSc*o}>*nkPN{__-;b2&E$aELK4cY<Tlw((#ZYfJvl(mt0SbmJVuT~s>l;0VQ`B4Ay1Q<@(igZ&yxD`9HGG_(n4M#kJVMwx`y~0"
    "q?5c!QU$k27kL}C?vftz9_cCXlV0)xd9NOl59$&6d5p6s&`(kS8JQ-ZlXv6=c}-rDx8xP<*W{Oa1D<bTzax?Ld$LM?K)o+ym;6Rj"
    "1m8&<{R26Ep^x7rfsPbp3L*!GWt4yhQG<j*w15ZEg9|bS>{vl;$Tb-!5ISy<Jct+EmhppBL4qJDPSXU50;dxPk7Sa71Q9_}O@gN~"
    "2%brboDAnYNE?XYvy{OXsRIK^uPtI7;DabC3^MDa@J$v(SIOa<B8aV0260rXAg)Rs<kD$^_$n>V(*=oDdgu&6ew`6IQxK@kLAD@s"
    "&>IM8mLMa|8f2o`f>kto@RQ~Yve8^Y-XK?yljaU`(L6x`tf~M*f_$*^1NhQ{K>=C_`-Ou-v`A2x77fY-#e$MS@t|=~0(Oa@0x%If"
    "RcNW8T2LB$WrC?e*`Nk6Jt&9s@<4^44y_o}rImuYLFHgxP!;FZfa<^>K@(atXcg27x&!@b?Vx^8J7`Yp1kHlF!65o)(2CXzTGRSL"
    "8`?04#2N*oX=9u<0h$8Mg7LI@&;l}%whSiGR>5T2I+#M+1nq*hK)YZ%Z6C~_9fDc3V=$X`3jPi{2XkqcphwU(m`}R}3ut%jbq^NO"
    "zk)@yN3fXo43^Md!BUFp(LTX|pieM{{u4|J{s~G$|4I7><7hwhIRHHlK;41C>|kI}feu1{gVEoRV16(ZyoZ7JaMT|W+~gy%KPo6o"
    "M+c+mm|(UZ8;pa@rQ?IjbOPcgg3BaunT)(s(8E;lnHDsl(}SUO2Ie<2SP;wtuQ|vw7d_9z`GR0^urQcI7oo=DU>RK!)MQIB&t<{G"
    "V0o|tvN2d0tP55JTiI&xTNA8>Y{br|U_JP40KbjF_h1wH+#H+@wghG9wqT~*9_)bZ4R!{1gI&Sy;9vB-C%6{;hrPY1y)Vd4_Xnqg"
    "1Hqx-U@(Cm!VC@v?}8)2Bj9~-H245?qsM}e!SSFGJrR5fPQw2ba60Ho&jeZMS={wG%;P-faRD4I2G4>^!HwW@5YQ{oSA&N18uYc`"
    "b8sE{27GP?x#_Lod2kzV=}zzx>>dX9g4e-)+|L8ldVm=|4C>KGh<O}54W3|*&(Q00%<u(f`3m-H-0z#<Eo2FO7gVS3aR;A*#`FvF"
    "e+9k)KXE6&f*AC75Q#>jg=u7(gGQmTX;fN;Mx%ey=(HY<L2J^Ov=xm-8{woejYBihxU?;eM-5GYn1nQfCZgqNVwwcf5vwW`zh)rS"
    "DW%ydqctdpub_WWi8F<~8hH)YmiFNec|Gk(L*xzV37(YZrpaguNMV|qcA#l!I!J$+o}T0x=tPm3W}(?=eq_#1bJ9FCFLXYj0Q?Km"
    "va}F%Vel+M`_iJQQH<87#ZjXK_Dax+vLt*;0cC))*eeH~<$((5vm*FaqGRx_Ppi^dv>M`S(4olEnAW0oXl<Y_oeTC0X#={5HpG4-"
    "pb2e8n*z<S--4EtEomD}tPO2Vr{lW})9Oy!(^;|u?Myq-k+chPcBM;bH#$mmN6cU7zX#A0zP)IF+8gJ6fqrxd9RNL$j;Dj*HyHL1"
    "U?}{CBlk#P6fhc`$I>Zu9Q-EGiF6V;PR9Nex|B|(2jw)_(-AWRm<i0HbLebf4(z$eJCDwXEP=I*E{0wTy_{xX%jr74oNhBK=ytP`"
    "UgN9iYRGNAhVC|N=}W$jexU1UcDA1WXEx9Vd?Wq9H_<b6Gu;9?XtvUPY%ASiw$VdoJ3U2r&|iEfJx6!Zy>vG%!v3X+*dF>Hq@dV~"
    "^L@0K*iVa#1MoRW_nAXfvcvQ!Jpvr1wZ$>`9H%Gg30j$*qz%PMdc~ZgSIueopP|jgS?F`Lr8p117ia{#h`N{PA#s`BF;{4Nag~Pb"
    "8to{q)9CUBjUjK+nDQ3ALvPb~@(xYU?$GYyE=?fs(c9)eJz^fx0`d`hdrS+-C-fP8N|Uf>$orfU;Ier^DSJs@K{$I&ztcD1`<7lX"
    "@2F?*>1*?WCS@P#8}o^NhNNU)Xe#!VreWV`Px+npl0WF*@+a*re}Ug``j3pn`pU?xpNzr;i^?R6#$vMQ>|Ys!eKs*!Di(`<F|k=X"
    "7Ka^@aT#Ip*aaD%T`~!nW(gT*iLjTLMKG{55$vuc*dvG|?1~9sQ}$RgXwIHW!JbLUK1;=}8O?r3!+skJU&}5U$D%0DqN<QZQ%PBL"
    "m5jw!$yrL4g1s~;Sv-}B-889L6q^PyY1vnkj(s#4SOS@mRgsxkRUn4V%(6gg$*e3F%gWk|Y^<%!&MLATES}BDy2xCti^$D-$~>$F"
    "%gYkme5|+3$CB9mtSl?Qs<MKZMIrVFE6gs+BJ7$h%8IjMtTJ#%7H6ed3HC^qgf7LbEscK4FmKDU=dv7P%Y%CbaIXlv5=&_-v$(1X"
    "cvod<Y&DkFR%a2a1|#YZ7O0vmqpihSi`r};tHZL`x~!e}lV!8@SW{M?En^K>PTP>JV2#)W+nD9CP1stTtYghsf7YCJWi425){1Sh"
    "tyzR@!wSi^tUYVX_Str<xNXn+i4LqY>j-oLI%6JP5YvU#mR;E#){XrIoVVTCFwuiuwmn&8+l!47f3xehH>+m*uzu_xwubd(<3&Hz"
    "9KdQ@u(X3Po5Adn9m4v{p~y3g&1J*cAUT2!mLu6pHj;g@qu44oiVc;c*)TZ<v18e6;IJIWX0h>XBAdYG;X5C=CMU5rb~3vmr?BO0"
    "Dtes;pK0u#oPpXi*%LVj@pIW1IS)A(u*Ga4`z;q?#)~oIC3qjpSYNvwGhPk9HNaY69UE%bvsPjQOY1hW9DEZ??>4gxZVTHA$<Md3"
    "ooqYH;&!l#d?%~Kcd>ujZs1>*)9qn@iT_v+v6o$8`&cirpVf2+*im+n6>x{353>vG2xfbf6>-NH<;U4Tae@_hCs{jp3b{|SQtk}v"
    ";?A<+;v6gM&a?9T0_J*=RdAPBPj{L1a#vV2ew9^m*VqJcolO)s*d%e2Md!C!9Da|@5ck;-_kfLa57{vHh{fPf*gWx+J%fB=&)IbM"
    "0_QJTQTd7$ldoBE`GzeM@9_5D<NO2gk=2x+aNnQVLidH$kzbMf8!O1avyI{hYaxFk=TFvB{$g9iFIK@u;?a0y-d;xGon%zLQ$*vt"
    "M06g9$KdN-Ouk3Nf*qUpl5zMZ7mruu@%dJlfLG@Uc@3V3?{kTHex8IMa1p#LC;Xrb_z+3?P|4uK`EV)t2r1#CxZ#?QmWGd!mKWxZ"
    "&$phBm!6lhAuq<0@=81z-{X?=Dm*!_227SI_(7QxbyD%eGBwZ3)9|A*EziT#@j^U3zbG^COEM$YnGm0e-*TCGcAkabkXd;yo{isi"
    "+4)_WgWq>K`2&}WKajckLzjm?a(VevnU6nl`T28M0J#dH*FyZIE6iWHBD|6-%B$Pr{EaKYf6J2KQwqJ5=I>n@a4gH?x^g_WD$hT<"
    "3YbSl9#2&Q$I3uepc+t}<7b?I=YQ~Dt|qU;Yw<RsHg7BH@F>16kLv&AwM9MNfY;{@L<1hvH{@MJBi>vz<}E}M-cmG0Y%?C;H|Gg_"
    "OP<KL;+=VG-bb|IQAAtb7nteVapK$a9KHiDEIROywgW%sI`Ry@6VK>7^TDDEA0oPP>AUe2t~(zt{^BD<4<5z!M9p5jq4=9S-y8k*"
    ";eGi(Kwn<m_e0(O{0ASvSMWjnHy_5Mis8J5AIVqq(R`j5!)Niad?p{yCqUwhi9Etj;!F5so=;5S%f(c_LQLbk+;m<{%z)oaPQ@(V"
    "$j|0$`5fNF&*k$V8^wISNi5){+(KSUEaJ`mV$@s0m-D6kPq7Sda5>)K3f|hU<c-BD-b}2<Y}O#hTFhoWPbfF=j(!vW#<%hvd>fzY"
    "w(|$Dy8E5{3*XKA`u+SNKfoXHgZwBz#NYG7e2_oFcetaxo;}Wo_>=rLKgF-{)BFtZk2{0)Ssu@y;}`gOegogz{35@~F9DZ<EBqD^"
    "&0go5-3^@G1a1Mh`51o}Jnr!i{67B*7WL#q*pK)V{+O4wPxwUt6!-m%f8@`3Hv58q<}Z0$`3js~18;!0yq<Um{SNo?j!*ILk?$k$"
    "i8m3Sp}zoM@h*Pg&VFJJzj$By8*_*xqKn94v5x{BRm^qKL|G9{%=gj75E(<n5-~($5mU5))l$S3B}E)jO2iYRWqkN05P?r9>WW07"
    "q)jXuio{}qOd=YI2*eQ4Tm*=th-0Fo=OV2TLJ280StZs<EoMt2QVJ^yT8A?)QUH}iD0a%EBDqK=V%QYePbs##RHBYe4Lc2xR&4d@"
    "z$2ZQ?9+=QGK0t@GKym|li1-i3+=Or<u<D*BC?4RBD=UKbBM|!r^qdG0lBf4M-&3;h`b`Y%O?to{6g3Qq5-UiqOkbjiiiiYsAwvR"
    "fq!xMmjM4#;<+p>TKh8St1Q;##A{g|b_G$*R>ZoJsD>&NY!#8)Rz=U%#1UUz)D|^>KSUEz6ZvY1W4^YCrs`lmbwv#IC+gMvKbngA"
    ";)HJ?;;KgCv~PlZ&4A`W3qe$Caly9{n|)i+4)RoX0GEy;y6Px)`A&%GEaIsysMl3=7u|sFB2a&c-m-@nB6^B(qL=6^{}%mZZ!ysK"
    "5qJDQqMq+Bmihr=kQgAwih<&zA1t29A;>#a{F1}OOF07hM}p%h@yL%B6T}!1UyXwv|9=oQ5&0*H-+r?AM@|)y!|7t4m?36~nZPXZ"
    "-p|I{nIjImd1APnFGk1(VvSfRj><)NH;ct_xkM1ZRIC(B#YwqL+>tB9J-HG-tHfiuT0D_!!Dk)#tQYzG2C>v_6tCnaq5NjCRcrya"
    "VvgIycE24QcZk+@C+4sVbJz`@yTw8OuSlTwh$QMiu}|y;-~HfwK#=gDh$#<Y9)~fHV`88@E(XaHVz4|3zNf@cc}D2)lDH-=ivsS7"
    "C~B`_Uf0A#d0oVkH^gLlOH7rwMF)Qex$cVl;-2X1?qd!Q#7pr|yb_PZYw=jjlTXAM`Bc0R&w%IX@41L>Ux;^D-IXt)UjeU0ZTklO"
    "zD2+9aIf#t^9S_&5gb2>c=EIO?7!fheHCxyH>|&lcfbSx19$XO{FcAONBLVsR=-756-h=@k!1`SMgFo;WeXb(b~MRtbQxF0knvPZ"
    "8DGVc2~=#^&Bl?5R2&)FxH5SdPZAYh1}cH<EfY!?CX!uc64_5i$iY64H9eJsB$G;Vx!emm6xMJVO6rr!aWa`KZIjDJGKHKdQ_4v)"
    "m7FZo$f+`$Y$vnJ_A;kjBy-6wGPj)L^T>xbpA2jPnK3LVr}#p$mMkof$|CZZEDF1*Oc)lERb_Em-j$FgA&-11tV_$YvaF0}%fY9-"
    "{MT2IcU?tUMOFeT%R4}(u!_73&wId0Uk!fMff~Rc^0BNb56ar|nXDuKmUU$@|EGK@>&c(KKKg7R-^hlt7drS`HkQq06Zt_llZk9|"
    "tXtr`g*@h4%HOh;Y%5y>ZT^q!VOz|)9r|i76Sxl09f3|jXXNTEvxZ$T@2;44H~GVLmqYAd$k#*W4)H&Quovt;(ue=Zt-dd2(GRol"
    "FNgR6nCn1U%MX$Z++f&4fT6grVbH^6!El7^;YVV&qvRMl8W<yA$+438ap+;ZEMq64-X!=>lCSM#_)WpRPDSo%va_EqpUWAtjGu|#"
    "XCZF3oG0hVd~U8>25Y69FQcmkGKN|xv)V;6mR$_~OOS6V&X&o9YB}@@<Xb88hpRBl)yTI-7WHf82Dc9R*2~v&gRJZ}V%D4FJGohI"
    "ms{jsxee>>^0V9__xhdkq1z?D$=&k1{8z?Sdt{;TKh)SOzq@^?u^(^pfK03oVn&C+`!MPpL7k(x*JI#)Os;juQR{@X{-nGwPss=J"
    "w0sJ@lV{*_7JKL91$kaR1mfEZsC!YK@R#IAcUkteSL8K$6}X0&>+rt;{~Ng58}gpJiT86$Mpn0>AK?5U@CbMej!)3{bMScqt}jvl"
    "73|lr-(c2nWlj4Ybw0?P?jw5m1p712zu^2U&cDf@=r)o10sRAce#zthw|ws+soplSN^Ya5(qUAUBaEg36+<O-F;y2EOT|;MRf#Z;"
    "DjFunegr@OrlvWj<~X5ZTB#N|tyVgtax0^rE32|Nr;;hB*1Aw_a7on?m0TsUDbyC1LY;RhRX&wUZF8wrA(cjD1hT5MDht4MIwf>^"
    "l}BYzc>$v{sfRAJN~*KLH@nKIa;VHYC+yrf&!ckcyegN@k97g{-4%o`tXcyzfM2eNDyfR9{;HTN?Tf29s)UN_ORDC+lxpEis|l)%"
    "nyAXE*1nuttjdF91=Y@1RPB8wwOmzJ9eq`GL{-DOx~i+Hs}a5ia{i%etD0EX2I>HH)foS$YNqO`R;s?rW*ey3wvlS88ms22iJIb@"
    "V!xT{YMVp109vXUzLlEkTdNOXI?A_EYkXTZNwrgRe0w!rbwJ&Y>Mzwvja8k&u?skM#d$YHY<D#cCy{jz^wd*r^S#tC^|u<JdaGT&"
    "59aodlDe<bx*z7&A29>eU^NgJr1ts2YQG<%oFA$V`(Y}#9j-<|j`)%A8>Pmm(dw8VgZg9De|{Wlj#Ju>S10@gb<$5%r~D*!+D}$_"
    "^c46^Rr&Qa=;`XbpQ-Np*_iEY+|e8rFPx{As`+Y>TA;4@g|HX@ANlnXl_Xq-o|mhSYK7XPR;m4JwMwMdsGEMR+Mw2{=ypALZ%|fm"
    "R1tQQa^Yt5x&^*l;kylbn~LVQt9@#Ry6ktVta_Kqp?BjA{EIiRN9ET4!EY~W?NbHxepOH(K)r*w!$ay5zNy3G>ZCe>_j*$ORHsy3"
    "ds+qdta`7`saxv2dgL#toc5xMXD@;KWpzzmR{#1dnCVrVUsJc$b#S|(oW2SBmdYC5QOWgP#NShK{C$<kK7jpDrO}U6M*Uc251-&?"
    ">8X09o~f7ksd%GaAm$~wz5>_R@O`6lhi_G$@SVyVz6alrIQyg)`Oo10MHL9Ys?Po!X7F8QwLerW`xEvr;J2bSl8y|?A4bvBeN_Df"
    "NFGMhd2Do@(8kcIbxhsK#?r>d*4cF&olD2nxph39P{-GKbpq&wx=5HvC)bIz^@(*dokXY95jwslumj!KGMzKzx@ai$9xt`g3eY-p"
    "Xms(=>Qmmq&jX<@6efjEp`ZDbI-gCY^PqY`okpMWX?1#?PUjBO>r!C`okeHR$9+bf+-B0H!^}EIm{srh+2EfY{Bi(!5SJIo2jm9|"
    "0EKj6$aYgi?=VI6PE$-526ma^dbcT|yXz9VxGAaU=u*0*DXobqqigH3dWtTm%R`z1y>$iM0ytzU>V~?KK4L2CKDrA0s_GiLnywCM"
    "0BfQCLpRbjbrW4nH!-#JSyNj#H+2wGS6?uH>Q<&6{OSV@^cB-kuY>mx-B@2YP4q@o>SUVfTc)|bZCdDYrlsy?TIuelwZ3oK=pLpm"
    "c(l{KOb7kMbkws<C*4(d*3V5B=&pL6>89tK?)tU)OTRHa^kCf+xqIm)=5NIH)*nqD{mJ};{l5B(>8Dql{;&t=?`EJLrU&VtX0RTC"
    "h~H+Yj%0_y9<H~T5jv_JsiWCZy0aOrYnm}SrX8!7=&`6b4s#o?<Jbv0uAK;;lk{3WStqbl@P4N1M0T29W~O7-GtkRSJzLKLX6xl<"
    "j%Ic)a?I0f&3rxEEP%aGYr6<~v9@-J-e8t$Z<pzfX1PvkSLl_H<aU)#VOQ&vb`5H;)v4_|oyM+*&j!5-(@SqR>8)n7&S*F5G;Ry{"
    "Zq;}7HoaGG*ZcGiozd;ok<2c=NACvLe|0Xq2Y2%y-uqsh@58&>um5oebYFK6affwbdqhulNA)y!Oc%4q^lW!r7jh?bUvpBIv?ujk"
    "cS@JCr*&yyzB>a>XZ2ToRxfnt^euf}U(*+KX?IaCb(i#2eHpl-%eyOjjk~I&nX9^jyQV9;>$<wVuK%((^agiRS8=!WCU;xcvUf1E"
    "yLzj;r|a7L`cL~n*Rv1xN%u(aa*uU?^H?{skM(Z%L|<@Ebqw=VH?hxjZ1Y^l0WP^0;POJ3GB5QP{Ys}Zuk{c8THkVS^n3mG|7dI9"
    ">AUW|US~e&=)isVQFpYT@H78eceY>jWA{}*ao=<|`(3v;KXecKQ@?S)Q0q757|G!8z4_pxn7%fuiDjajFD|C}=3<%eF1Cqd;+kJB"
    "o*^c_34od=fvIQ`no1^-DQ*&*Xg-N)Z6Zt?c*OL9iRG#3V3_G>xQXk9iRYy$Z<HzJ4PvZG?47COy$K<GO;S_QCo|M1H_WFnrA<oH"
    ")TA=0Ap-&B)0h@Mt!e4g8SB#<=QEg0CZidOZ&IJxwD(y|c9Rux*-dAk%MA3n%^;uG4DtC)VUyns^97&_no+(GbYU~b7cpafQ8UgL"
    "Gvj@6Gs%}QrA$e1FJ-3s(%@XiO!sBY3}4R7^ySSsQ^Cyk6~VibS#BzudA^F7@2i>xz8ZY1n{~bh`2JyPV=9|{EwjbfhF=}i#MCw0"
    "{hwx+uV-4A`j}4xv(7X$?Mx%n-ZVD*d=s<ZH#G-*GjrHCH%EL6oV7HqAjf@c(-w^8;d{!rGpBufbH;ZtXMIO=&UZE!d>7LdvfOkt"
    "mwk70#s6h`nI1q-bKUncTg~6#-N!@@|1o!bU)1eq`a|yf0cIGcnjjox9{Is0Q8>gT4u_f~;V=^s4oA#L<Q!wBn6a?O86S=}VK@Oi"
    "CYog7B(vH~HYvg>$Un`b4riDZW~Rv)&N8#jEVCBh%;6mP&IRU~Y~g&f*eozP!iCU_Os;UT*<zNMJmFH4H(X}&h09I;a0PO$G#kt+"
    "oUMkv#uN?Lg6}$0JY0{x4cOZVY%-f6Wx_46x0tfwR#PtAZbtf@X0+dJqWXW$YqQ6^G5?u(b}#O6pGjc%n}g;6?(v|xX%3lL{;(nT"
    "2=3>o+3Js(bLO}?Wlor9=A`*yPMfpl3~&y<=gn1f!Q3zxO=Nq?d^6WD`|H@hf!W_Ocg$_$!aL@Yzl+)5GfBhy=9hV3zM6;Tqj_Ya"
    "+9#OJQ*e1^UYh47OZWo%CFb!89A9G|Z%oecEn?o8DE2+#J|ONR=J5&h_>BE8*#C+=-!O~s;PwNv_-RUnzfGwyk}VxZwoz>qAetTR"
    "qub13Oq(@~WwV8GY>qIlO=08OeLkMO;^W(^KB3JMCbD_M#P)`dus$R<jSa9zZ3fFM{+?TBxy9dfi@)hMl~p!1P&_o)w>DQ8+LU2Z"
    "#3V!R<cLWL-&ClT#-8_Su}%l1xB0@1cBIc_+uO{xlg(nYLjJVb>?EJv_O>}}E}Ij4a@qbix6Nns0D0{Ye23cnww5hmZ~B6^jxB6c"
    "hehlZU(}Yd#cT;%+|F?&>|KxF&c2lW<Vs_|tgU9t*_yVzZSE`BinfAX=_=ViwlaFDVjuacs8P)x_BGJsAMmSbpZVJ8yN=!J>)MRr"
    "pEiG3&kphRZ8zHhagA*=+r$n8zPqO2)XWwLo7=9o1<qUA6TX%G=vt%aHt4Ob?Fjs1+re&+8FjE-YzKSFcd~`T&X`qKI{=Y0eK+*g"
    "-JbD1(R(l8Z_KW@Efe;!`+Z;J8iez~045L)!`z13*lvW4??&1LZj`;`N82%w%YLk#V8>bS#@o<Mut)qvo6=3P*ZpMN<rI6*PPO;#"
    "G`q>qu($n8I}38h&$jja9L#Ml<~Gl+@$>C@x4<rhBy@}HI=k2=c1tk3rI_0?`_M19tLzGU%dN!hR-w*n%x;Z+?bh1$@J{8{V}2X#"
    "aKF)Rv778hzs0`v+wEn$!|sG!x4Y~fyW8Hx_qF{GcemFj4foljcAu@`_uEMBfIVps+9UQ5a2PmZKlr2AJ7(j$<Mx(4fwz0g&hV%0"
    "XMe`tuxD+AJ7@3O^RO@2OZFmg8TJ*_xN4odX78YC=x*3U{-%BDZdnE-2XcqE5qBH+eh2!V9pmrg-XGYc?xB4I$saz(y+1+!Pi;g0"
    "%sz*N?ge<iw8`8n=+`#2dt(y;ef?Xj!*{lpe{VOq4>orA(SEj{Y+LskF<+4LE8fdD)cuZnKM?oRPW8Vq<KH&2i{v6)WS7uIaVLCK"
    "7Y&loMR$9A3>VwQ1Y)_&VQg1CjN?xExHyaN3WW)v6S|UNVwc(_aY>P3lOwPLcg9o49CydPaLJr>r9<U%gxZw}joa@n_M9skhKNn("
    "e!3K{RG1QRserWZo=fL8`}FRS%iu2gjP8lc<Z`;qZkNyEuK29(s?X+*`0Vbx%Yprzh|lFl_}uQM&*Lh)e6Fg??=HIn?usku3cEsX"
    "4!(DN5x2${#d$I0E$$w>60V{v=^pq}u8b?~R^t26mvtXpIak4zcc1Y643ERUl6#G)s;&x96}76l;l8?i?rXT3ke9xZYv&rHR&#gT"
    "wR9hRE4S3Qacv==d^>P&@A|mTuB+?fdg1%hb#puXU&!AB`FpxA*nR2#c0YV?`1L{lzV5g0=Qj8OE_FEA4Rb@>JU7(shPBQOck6*Y"
    "ZY1VB&czJJy9toBZX(X6xY*%TH`h&b3*2<*8PGGKXS!u>mRs%?A!afBmOA|Z6?!@9u5ik)Li}pXWIfI|02^_>)ou0L+z+=Me0I1Y"
    "ey6kHE^yfG;)VZ$^B(ur{fG0tIN#^``u$Fa2i!qO?C_8~;tr$tBk(&0pX2a3;Z8zCc*<RHr`;uY2Kp@YId>j-h1C~#(d7v*xdP#3"
    "%<Ky8=c;Svuen6wb$8$0aNqq+_}#+(ZM=^=z+Jq@2UtJEJA4HF7<HZk&yeedEAC&yeucYxgY{eY-n|3f<NbZa+&{T&;TLz_e}m6="
    ";5XiRB>$g}?DzR7e!q|EC;4dpxR35*`WXHszNdU_AJ@n6=kPu6<M~lOzQ5@c_(YJoKCw>%VLrkW$Xy@!HJ)P4kc<0?UihS5`qp0g"
    "hhBT<4RTuKbpEjSI17QK$eRp#llxgdg)iz;`QkpU&+F6qd_IFO<}+fQ$>;Ey{WhP)xA0m0d!G&K?0yfv|M{Fg7vz)A?Th$4@Xd>Q"
    "`TRkjAL{~G7xX)PA=E7ly9iJeC<YWq-4du<(*O3Q5L4Pm3d{J&VFf?mSH!xqU*v0`)*rr>uL;!hvBTQFo3G;=`nn$fRz%)<=(#@p"
    "8~C_kLmw|}gt*4Ooo@o&)F%j=`9r=rdTrrb`Ig|&3ca`Xr+piL*0+UUJ8)<Z4jp`F-x28SXZr5G2V{}&?ce!6ewpu!y@7tJALNJl"
    "!F~q5GyPCM#t#FA1LLqB4@>|i0+TV5>Cm%KYqsC&=lG1_T-2H85BLSBy%4z<VZGR|@JleKrI_6^>@UY1ufYCFFTz#WUk&bSkYlY+"
    "8?M9tdgR&wYy>s|TYR2yEB3eHuD1g_;J?#9_PhO2|1WyogLkyopTW!8kILt9dLENF?~kF*312ik1N$s+!Ta!{&lO(s`NJzdTX@yq"
    "@YjIrz)j@4jr}|RzP|@N@X!1s_&kPw;){e&eZKHH;$On&wg2wl`d^sZC)^tT2Kb+_N`{}Y_XYTd^Y2*yfc+D3zY!NHj10*iMh)YI"
    "(Zd2^%rG{jU>GM9VcalR7(a{%695UrY+<4hzwcou3G;;{^dUu@K#YdJg?3?T?3N6}5dQ{)e=_J~SSN>0ftb|rPYazM$N*%-I!l-*"
    "%nIL}VNp~o8Ria4VJBah7swx$L)LQ0UM?(zv%+B!c$Ex`g(V;*!_r~d@PG8K!ao"
)

UB_FOREST_B85 = (
    "c-j=#1DGVe76#y?QYo|D)1$R*+qP}nwr$&-wY~eVZQHi@e)s9;?Gv0zC8^YGFCj7^M1f2&6n;=bk_d$4gj@n8BB8_r4<v^akQ#cx"
    "Fn9t_Av1DwKyDZV6JZK8;FSE41fmmx*x*1AvcLq81(YE#RECCJAXkw8Kw`KTBN;%TB5^U3l#mg6!$`=0_RNq?5Xo)03-_Qg7s)kA"
    "Bq?N0B*IBFWQWNx75-9A3J9DOg6on*QXwlH^o1$#7T!TBK_UfVFwB9u(3Hz0gk6h;oG=3tpq?O;o039Q?4|)aRmgThA<el$Zb>Rh"
    "gPs9UimF5qRPqI~$r_0w8c7PdVIa(feXt*xpb<Z$gHq56+QK^t`F@?G#jchX43Zaj91KTMz9*R^Juyi=Y7$8>Nk%9O8Z${gzeSeg"
    "X}*9ef<?x`KglBb{WkX3CIw*))DUb^!0(Vecv?$9qz>66xMV4^vQd{jM7aZZ$rH&Xsbmk?fYVV|@Q`Pcmuw+k(uw=9M?TUS(Ifjw"
    "Md~LnB|ph62S_mzAlu<690OMfkSJ&h&7cc(<pJ_a3XsoIki3?{qy-6+-Oy49leegs@<)-q*tsP_6zR#Mh%84)NfIILg$U`zBczN!"
    "nj|JMq$!OdorD<TvKaD7iXkQC7*ft3OMVEk<ckzXl8`v!p>brt5J$dB@#F-FC)H>?5m-Fw&l8bkBoQeMryy2HM0!9^7{C*gUP2Ob"
    "1|!5H4&q73Pbn!$N|TagkVr^MF2F??%#)JDax&6^CL@W3WTY<);mOEvDH*9GCnrOB3Nj3coQljAQjrln6{+P<O}LzfjN<9=EYp#E"
    "a2vkEC?OpggLYL;N228PL}%&ASe~8~l`{}a&Pej(4arV3ks^4bC-BT97s*Tt!$g$x%2`MOym>ol7BY!vAsOVXBq(Pig-A9sg=Zrn"
    "lq<;D$yA<$lpr~Xm*pVSP%bU!AT9hk$#kBJB%!%TA~_c+B<CY@cmYySE=(5kqJ*%bWHDk_e=)Lz7bD&L#Yq$^P72G#Nk!=HFGYN;"
    "6j{Mbla;&-Sq0VQvZNd-OR7LsXaJ3%G5iFDqK%;q8bb}_4}u9W6{f=sSne-NcKgeb${4K<G=XvqWoQCxcsWv2E=LB#G*Eoy$O`0d"
    "^_M4JTAq|=<w;#=25WhFQcEsRhQK6HedWnYe+A;B6^Q1mKvwxHlFOtbS<fqxmZTDC4G~(2#6Ts6HfRlX<w|58EP#bz_$reitxPJj"
    "%48$2Oy<i~NIO=AB=9O^B+8brDyfEDr~x%0F|A6fvZ`bguS!PARf+AZMmF<mWSGA?sYR-j&QP6IC!L@(Y~j^OBe^<R0UMEX%3p(|"
    "pfyMhR)cKiHArK*1{n(p{+eWyzZSWJQJTuN$awJiYLQWB+w8AR>XO=|9^|97Ndf4?YLkAjgV!dT<=VvWt3&EzmkZK5B!Kc5e;snw"
    "Uyt-+^+-#(9@!2dUjxz*PqQ3tK!&mgWG`<(TFVW{1b+i^$KQ~Ypbg0|){yLy8<L2x5!ufhlV*78&7lpnhYm1?H6{np*G@)+7+(`o"
    "g*G7vc@q-rYf8qkrer*HkeiVjv>7?fn~{!kbCSr{f*j>7NGGQSNsRIge@oH|Ppd05pe@NX){-3KEy;g!OOnLbiky;Lky-xMq#12Z"
    "X0X=ejNF>cM*S_k^S2?hSR2w^ZbQz>ZOLrbmYn46NNd`T%wg@wT<9scBj@1)r1Z5T^Zf0}Jl279!79%14y3o-fh_QMBxiX?(nsz{"
    "()c=&608$h2#esV+=+bkcOu{XoymFLne>ypkj}IV>5q6FmiW7oW&ZA@C+SXlK|kmZ>tQGBPF~2}$y?9@-H8oupa<E-dXSfL526Qp"
    "l0mp~G3<nGtS8wIcjTVr6=d=CBu1bYIly|6yK--`gY_l{;X3b4?x8-^=}ofvdJ_`pO{_p4a)|XIH+UcNP3}Vifxcu2{?$Cp`jTUC"
    "llLXx<-SBfdoa+S<nj$7_xK?4R31bGWe~~h8%*-~hLHTA28NR1_{DJ-uCSrxAs<ST2ZoV*_*HS04I_{EFd`|#NI~ClG7p(o{3FRj"
    "GK!3biLeYFp|*jHAuC`bYz9il5Di}NF{HR}ESX8hl9jL(1Ui;j@RE-uQOa0S!Z(i0CgaE|*aX|)88AAI7*NtTo~$P0$#eWt;dCNd"
    "i#xw0lgKNO=_FFtH<`@GuZlhJ8s78CB#APal=Dp`)A38=AcW{tl0un=f7hpxLvR?vbQ+0<PkcIgkIc`AsgxPy17`b?%))wSk#Br9"
    "`Ap`JFOX50OHN~ipL{+^N#~Q_d;v*C7mz=QS(Sxk5m|`myO7A@LZZN5zK~=?dv3_5EGG4QOGtg+QX)tzNN&1<_{5bY4_!&}(^X_0"
    "RxeAdNg=uh|DLTOg%MS04JogzA<cd3NK4;(vI{58kk*q{C`Sc0k~Y2svID<*Y$<`X^=%@Kw3*aVwvZ0Kt>i!Kv{%|jd{AH6MmqVn"
    "6Th^bG*q^e&c0own{N*}iye!S_K;@E9ugDSM-Jc@PhGl?L`(ZfYh^!aNDq+u&`vo(PC5rkF7Y5~uN)*Dlq00Ga*VX1$4FA?80n@Q"
    "$DEIoA-)qNg>-`SR8EkgzLTVwc#`x|PLkd*%y)`(q^C$K=?qCDog?YshI5`=BIn69xDLhXc~VO}PwGQMXawn{^JKhoo=k!1FvfSD"
    "cmn51N=O&DKyHu=Bn`blYKs?02I(S6OD~e9;zg1X<-&nWBptm(YC?JO5}Bl2BIA9RNT<LRa+O>mS)?muzH)_3^j#t0z*SO*UL`HX"
    "tE3HNm9CO`%2hJSca5~6*GOCO8fgdFq-$h^a*Zs4$-e947G~aFyiT%9*U1v)CjOq^B%SC@(osZ&oYGA)8tuzqxpIq)f$6?mq*dTH"
    "=|XRlvC3_-5_$&ikUY{|avyKvCvXDyNbkUX@(nF>e2>Uud=~hgkdpKXDIz^5S?P099PyCyoGkIZAYbt|{D2(v6)7dXB43=><PF}2"
    "sp4x=T6#muz&GbDDJy*-bHop%OyDC~=lepcNMFb+{|{0_`bmD_U;E$i2LkjbSu6e|>!2q39xA`cUu2}Azep|V7wI4PO=?SjNFC`f"
    "sVh;Mi3&8HGMWV%NeWe|LUY1lQK8LI|EehThoaIJl0l=WLGwasXf2sEj+!(dlmVjJG!eCFC1@u(v^;fa6=;t#QyqHB=h8ydr5z-f"
    "p7wcZb?T*^Brla!FFot?(_++5yGQ|gT@28!h^88#XZ;a+PmIuBQiS@{XnJ3ap~-0sO$m)?ENu*ZrC1tNW9bcFB6{1Gm?oh~={;XE"
    "8m}g&L#5O-Elo|oiK*#GlvAr|XnLB4eihTuG$=pyrKK6wwDh(=J$>QJKr_+|^sktK5}tul7$;?*+0=}5yp)k<MSSJUL|^-|(#cX*"
    "norF}-}`dXT-dEbP!y%lzC5&~nxD><3eY070G)^U(^s4(=EZ3>wK%2z;xsx?oaPLapn|^)mHg%C8mT;83#z{YT_;tf>p}Ndq8p^j"
    "bR(GlDl|c=LR+d;sO7Ipv+=5QlT@9${u*?vREus0pT9P(Lu=EHYHjLAIX+N_?v(1#PHG+6%&kKM{<^dfuS<jedUUtcfEMEoXq3Mp"
    "UF>g6mj;^9gHjVZKy6CP@TT;T)Re~go6*Bkb9zK-LA%lxbcouLwxg|SGJjjznYN`V{O#yywH;j&Xivwe?P)51S9($EN;CMo(SEcW"
    "9SNgh3@m^xuocd;ZnTirjaGoFP#tQ(K&KlW4^v>e)18i`-RVMD51U~H>rOAgJqT&tX<?`a?~uDX(1Z4(J?I7qYdvTYs09g554tAM"
    "ldfVtX_VHJ7KOEeUUUSqFSA}WkK3CLpuOoJm<qdLFYJTYtT&C;deh=i4;ny2nCtYW^PN6)8SO)3v_7;1YzXwF>sVj<1!A>+v_E!W"
    "ARL1AtRMXjacK9u{b?H3pT=wbX=$k94xocEgE_DYj=)h!%LdSm@DqMRB5eR|0mq#|bZcNRU5l%ZLsD%pEe|c+A#^AmLWjX{I1A_D"
    "0(iwCG?_Mpc7%z}Fgh1mmm!5Vj5bGoEo^m$)0EmsItowi8r+0vaU@NRw!YdZdJ9i7tu~tWhkb!Dcs66`c$fe)V3j(CrqjmIkUN&<"
    "Vq<A~Z7i+rj-wCgIGS1<M>A;S=ny#PjHBn_U|=H6$0pL@+C<vLokS<oN%R>!hiu{`ngg<EljsN-1*8AZnM9Yta%VElDNd$YwaIi0"
    "5O*>?7MMa`(J3^SIEChcY}yn$4o*8$X<l&}ouEyl?cM2g7M)IWYSZaKXF5FuCj&ERQ8t5aRcB&fX3}|(TboIv-C49an?;L=vuGY|"
    "7Hxp~nZRuNna-v~#o08kHk(d^E6!|sHZX_g)8^0_(Au3#&j;qw3xWBx44Y32YV+xA=;bb;i|`gKhUKsVPW=C^5EsxPFcL<?dTjws"
    "fI-dzIu$Mj7SenFe+$HgbPT+87SYuh=^;j10&CzjJc6F$Vmbk~YKtj%7t^bOCG-rkCW=exB$y66wWV|y40o2(m6*wUm@O`+i?x-s"
    "s=JDQ!6{rMuA<AdRrDbI=d7Z40;}nAZ8bflt)bs=$3*U0x>Q_C?+4b=19TldqphPuob_}M-qcgt2AY7k@Dw}>B+!EHCY;4h^tiZ*"
    "Uez|!b9j^gI9qVt7J36ti(BbV{8cyzci^VBjUJ}k=ta7nUV=N?F8VgGo8A`p(5HAapJ{vP8D}s35ZF&&(EapN;1E5Ax9mT7qaC5|"
    ";63zrj?nAyJ#dWv44j}RvD;s?6Z9wi(N5C8fm2lFr|Bp0G}RElYo{p*o~L5)0=<H_h6gXwtC)opyo7j}TKZ+G1h3KS`1tkPGy(^l"
    "JM<mBi@m=~WAwY!6TC;g!TU5Tzfb?F_i3DdpT_GCX=42mO#;E-W15>k!8)GM6#5gIQh!F%=r8g2_9ab^m_dI<GwQFg$8TtP{)T4O"
    "-_oqm$$3vL?LAEz{6N3b4>VcuBdx|i(VCE3|3p&+ztgnAAM_{vL4Uz-Ai@ty!2k<v=m#rcE9`<j@In4TP2~p-Ko|z-Kj=XHC;fxb"
    "6yYazU?uE@P0CNY8}`9|D1^LT`Y$R9zo-fxD6agXrJytv)_+q?_)Xs_f9M+FFa1aVQjQpe5S)ac@?V-%`AbtO|7bw?N5ilH<<oFR"
    "Awo?kp$kG?l?ibI6Gp&EnF%cwCbUr`VYDC#<#bty7G&Wie3oS)Mp1+qK@r}-VMP^mK^3;is!&cb1XC~sFMNXU@Ds8zLs%jk!XHS3"
    "oV1E5T!6irEl|}KZfK6sOmzjH;1>+$7wYN(L195*lO7|qQDcP&ixsA8@j@vUFH}<Fg%)}uAx=#!jD=Qu5+SLOL`Vk7Atj`SG*Axe"
    "KtpH@Wmyv8y_`falq7;5LU2V-CZxdC>0y(cLa4}63dxmJ!Vn>qa2)ZJl1502(K5g=_=WlvEsbzoPb1vZ(+b_uTaBd^Hh>rP6M9CW"
    "7Rw}TftPw_VXTl@*vhg9tAs2<5ha^2LC7X#QL_mz^z6b!A*YZBib7SG4C`Sx%PCxg`z)7`Psk+{hGI}0szH5d1RG!n?1nway$%oH"
    "F+5?pg(gC7VJd8dov@eX5%S}X(;xwwqP`Dqviw4Ap@1+;C?phtlF$a;vcf_c+`R*Igk#VKZAal9d}Kw0dAQ;~IE7V|fcbD5{$oXj"
    "opMp3l2T0QirFuKGjJB#vtq(=sG^q?7UOQGSSjI>P+B;{$_eH1)G9zl=nUQ98hnz=34?W%_42}XWKpraFjFZn98@X@m2gFGxB)#`"
    "1!1dPK`4OsvLG0hguH5Hp_WiZxPx7;4vtt&s43JF8o+;gBO$riSZIzD(gHiyL~Sax6q*W@wGvtjt%M#xlvYA>t(7oAZzHIzjc`(L"
    "E3^~Z3Vpz2Z3PRmh;4<^dOKk{>mmdo2nEC*LNBGK5Y2iD#l=2CJnJKr68j3d^nOBrp`S1S2EtJI4gX-K+)s!o{e%yCe_=SX_9z2{"
    "LC72lTjT*k8D+2_v%$hId4v$l#t1%TtdQRrCoC1l2}P9&LP2AqFbOAX22Rs3ak6k*o+3;arU(n6pEyMrB~BIY;{?ov?8+=*nJ`Ca"
    "CC(8Z$n%8dcuI@#M2^cVgfH?cp@NbiY{5x+0PE!hAt&nXwFH3~TZG5LR$&|LgM)Awp1@yutB_9FCLBTUQ}_%QQQxO+6G|A{g=fNc"
    ";gP&Uc#f0%6-w$mg>S+x;W!M`b_rf%w{QX{`W5^U_6P^y9K43VxZ7K_T!#0+*g@eC?*0KdJ0yI>NnD{F7dk1Y1e=`}&f_Hd5r=7K"
    "geT%T;R;5&r(F<k$QOmH!bPEgc1^g6({u~AD>sB4@@?Ubd{20U75@|;2s8Dk!V2Y?@B*{8_%orb_DXn%zigC!64EQ*g<tp!mx_NE"
    "CTrh?IOB)VOa3Xm)_w~P`zv_ZKS6{Lgn_AqNsNNXbX{hmqOts3XX6xu^@Svc#bTJnN^pyP(84T^g_){GvqUU0O9IIt6{Ln7uuM$M"
    "4#G*8VW1A{phhq;YZgqxlH;mOkR6tbN!VFfV<cfU(bqhfl%-=yS!T!sErQ8d7Th5(BpAt9?O<}20V8CERYr1_3H4UN6f7l6!SX{v"
    "C<J%K6zl=aHBzw5!IZ23GPW2gS=V4H_Eb#8>Ld0Hre^6e>jg$?whOWa)3O(0TJ~B@#}*suSmR&@)-;%r<$;mGOzeZ0iRDEc3?qVB"
    "*)SL%%*N94Z0v%Ooh9PgSvn{b%)v78oUBMN7t6wPv#gK<ZWwu3PM(Jq59VXHjr^=MW?U**kQK(P%kqNkp;3^P2^L}{SrJy57hx-c"
    "#aP8)aaJi<f|X$<*qUHT_Qoj9ss+oidb}*Fz{;{JtRmYQti)=vO6**)3fmE^#&!j(v&F17dl;<4dayby+N{g!v%0K~SeM11d?#3!"
    "Jqb2o4Ot^L97eImtT}Xm{xAYY!zr-|Yr&eZ0WcEALSwWY6`QlcxMCtCh%H$w){=FF$<RV<#k!&8d$2W|%G$7*tS!4Cc3>SbdKZ`v"
    "EYyW9K}`vD$Nai8C)9)W#>WozVSQO2HV_Qnht)FsurS)9Lw#9ovp*Yz*?kuWupyYy0!S1Z%2I?zv(DxiHUYDngc(eMJfW$qD4)ib"
    "vPEne)ZmL)Exv?R2`yz)&E;$*Th5}z<t!PjGFPw|aV1;*|5kGiTg%q4t>#*`8Kt_R^(=v{XPcmYXaj2y+Q>?X8`*AiBWs9qALtv}"
    "#s-IWv2*5bc7*L=C)j?bi~HFP^9ai<9$||@N7-q1l%0j#;!)P#bBtvb|6?c7dJe5`&9iKM=sdf~&a*G@%{<S(!`9FRc9~sZKg^3v"
    "5HGS#q03AZuP`oNWs-P}-C);PUqohIV<HUnTw{kr*V!$0oqdI)p&RTDvIcu@GEKb62EYdRFLa9y6z?z-28(yuJ$9E_h_-c~#flHu"
    "L-v3@2N&fy7!F6ohs*=<FhYF962T5QCO%;=*c0{=KEXHeqb&)ffRwNc&WKOh5B8L$LL39T;e_~%1z{}gfr#~-g~aD<97J0$*dL6X"
    "PJF@k!3DS|zGQ!Kr%U217J-T4Yxah{W>*jsTd!FXco=%a{-HIK_=Zh}q}E$DMSRPy!IRKC_MUxUH^mPuwe^wxVjo#{@gtiderEY#"
    "7TgiPvw84L{K*zTHtQ$*9Qwl+i+|Yn5D}?JL<aexpe2jtEk#sCMKr((TcRymVi0OuUNIngk>?d%?iKyqFNQ_G7zG8PFa&u(lz6n*"
    "-ii~`h>671kc=l0lZr{iG(3fvR!kvg;wi=SVoI?PY8k|IVo5QhSPDj38O2dnCULZtU7Td)5DW7hV&!mdak`aHtQF2L)(ICDtMZ~^"
    "X|ar04k|+xi05U*^svV&BkqU3;WA?Xa9MGORaV>!2cR|TJ)vK?oLB)@SBI>;oVe2}C$<S!5Zi?-ig|cNu|4827!j@{9<wTmC#=e1"
    "6<$TGiaXVS(^eI+Q@E;l#;PXP6sw7~c{TAY%I9EwxVl(}R~Ne?P7K!;>xp&5D^`86fmmN`0?ptHED1Ldo1<0nHV_ww8;PyOMq(1)"
    "NX!74;kngFTp4a6zO<T(Ys1aOKVnPqz13Rmg3QvqwOEd~5exA4Vh6Fk*cpP}j$&7_qxi?_EFK7V6MKl=M9uCd9!B|OxTn}l>?`(%"
    "YvCc{P;rQu$Q~v>4v!QWA0>)>v^ZWIEzX3wz)?>D8TnW-y**yc$tQ>(!jr@$;w14)c#1epoFaY?PZRTdr;GXQ8R9}*H6JSRxnfa!"
    "5%yz|SlV7Dt`L`rkDwaL-l%1wKWc@z3avHmRpMuqJW*@K#8K<S_2N2lBUJZp5I3RJ!cGu>i+jWakTYtZ_)6R-zJWgWLGh4yP&D`<"
    "u|U*eafp3bEE;u0wE0o-vUpT<5Zil?i(Y<0^g&8~N<1%~5+6f=pAkd+toU3!D~9<wF^XRhv-8Vh9KRx76|abIVXl2ud?#KPZ@@zP"
    "rdW_a6x&8U64%?0#CB1S#h2nUv2)Z5ajX4a{3yQ1Ieaf3MENiru|J4;`3G@u)JO3@`=i)D>Z>>=>YMmO{4V~2iu|wmPb7R^6#lEo"
    "8JD3TEQ%7j!Z}|WCGjF?T^^<I=eEjquJP4T1~<9EqqxJjL<M++2l#J0$fJ3X?~Mxa7#`xWXce4zej+L{&&LyU!%4!E@-)0SPtQw1"
    "1)iDb;`mpZ=i$|%E~Itx@eEFJUXqvQ1)cI-j8x#&cunp^>hngtK5quip%Yw&XS@M#3tiw9<dqumqEbWNjyL4ppdVa?*YE}y`Z!2Z"
    "Bi<S#wukO;4W7VTXn?+kP(*LSd+{c`H+<wxc^fDvHRa#*X1pV2(igsBHZ7nPjD*SmFH0@>9keb-TmdDcTk@H_C6AF>^16B}J{sAx"
    ";1^7nTJf1sMsLk~NNxBosVyIl6=_C$J|45%4UMJtya`m&JMg)@1784pumi5tmG{6WEcN2cG1KD^k8*vz7q1=NoA<%Y2f_*HE%oLN"
    "^xizi=*{ay_v6W>{(LF#&o?7Bh#tUGN&|Sq=)ru5G?+Ju9>Op2Av~Qlgr9~p(omjH8qPCIBY1gfB(Efm;wz;wytFZfw~Zdpr%Ds}"
    "B0hn)lP2;Rd?KF*ouVi4`Ftv$&8P7r(hS}+dM01S=kN>C9Nss2F7Fq;m=B3w!AC}~=Ii)sz607wtNHQhHGC&u!&94U_%@VJM6c!J"
    "qSx^wd_Au#t>-(VH}EZd1Meek;1f~40GFaS^6h*hKM5D36Zk2fz)wRzDS;1=Ht}tIGan>v;e(~Ee0ua&ejs`W--SCqjo!&;NPGD{"
    "zLy_@RVcSL_wv`#d->bwgM4xHA-+XA#{c8T_&K-;J5b*X`(dzojNgj>kN<?<(I>FZ6Z~KF8GeDE;U}eYd}H)E&STDTDdr;I9DSKz"
    "!HK;Ew?U7&%)<~LbCnb6Do-49jo;@t_+5yTZtz6XP5yx2<PpT=F?V@t=`Q!jJm8_2hx{>r$iF~r%p;yD<}uGNJ?4+2pYW$R!Bl$6"
    "3rf%UbG#Xar03j(!qN+z`4`-RmJqaFa*y<qx0PP;V$vJ_4sS*fu>^FK-tv;td;S3@{s+WKA9;6hVm|X&=`&9ZJ*6-FJ5GK@=?5<v"
    "^OIMV{_=lV#q((VM3R`KK_rGrnPa%5NL)$+b0kTcD9MtJmKK&OO+jgzWJo52ptEI50m&;Rll;;kD@sZm6Oo$6#7JqSSZR-xSZWoM"
    "RQgX!DlLglC7qShOPOFPJh0MBiDEKHePXgmxuq=9K`EP*15UtqE4!2npYu{)sRG2s<dZ5(g`}vMBGLq@xKuW#oK#(^Bvq5D;9gaw"
    "b5adydQ44epj1<8V%L<Cpj;rPmeftEEe(Uw@G`o#R3)a4G+b&RSuu^INm65}nbcewX19_$ORc0?Qfq0p)J9qd<Lx$5{g}2=f2qCH"
    "Md~0ekUB~8W4cI7q^{CnC>_&X3dZ!7_MtXH8Yzu}F>nmd*(0UgF{7oi(qySZ%q(f4G*6lji(oMv$Lg0!You+`Mo5s3N}HtZkkr{E"
    "i7|Vn1JYh8x3gDjA9Fyuh!Ia=*Dgwzq|0y>p2Bl@0lIuia=;5*L4-`cOHu(S>bopG#8rR6kS|Lv%tG6ISO|-JSERer70HyZNCAjd"
    "u1F2h*2H&JdLvzvsC-R&>ANPq@m-g0NY|x1@Bu!8AYYfl5P@j84~dlPQg-B4fQr5w(rVvL>9%xJij{9l59Qku^WTx~;}h~fkRC}7"
    "q{on6elF#Ky2?xGt@KjLC%=*!DX*k~zPD0R|2yfu^iKK(MdWu<F(?jQpsn&wa((ZlJWw5K_})v+mG{y##ErfWQYra^)KU2$_49p{"
    "en_9BGV*8XoAg;Ki&zf2_`XQx<!_SX|1MRQze|0gkMdnQ8~7uM@*k;~@2@1uf2Hj5KS_b6J}R$Q1ewW#d<-#%kI5@xjZc;}S(cL`"
    "_VMX*ysXR56<sdlGvsAHOSWZ8PL1z0@WJQEe%X=J${yJVIiRD@D+gt-90xhkn@JAHN#&576;k*ka*Q02`}?BhByzNz3_b=D%gN;w"
    "a!SalrjT<(5npO~r!TFXPR<}_gv^iy-&JvkTrk*|Th1@%kqgL$<qm2wxrAIy9^or4SCfm&KLVxXcz<cRj9gl-BA1oB`zpy9VYIKh"
    "oWWm1t}WM)>q7%*25mu5Ys$^#nsR#>q|}se!S!%W`DwVeTnC?4a961#FNvxv*OTkYO`scSYF*h20eBXwE58cWle;3L2Mky0$+}uk"
    "{u!<({|z^g8{#ucX(qS8oo<I)$i8rExsBXf?gaJK)^a1Yt=wGgAa|BK$gL3DLYYt}xkFSJc>wM<NbMohNKbi$+D9I(_LT?9gXEzw"
    "9QMJx;2?QwXpnpaE{2B4!{j0I7+8m_aWLB$CT~FN9AmgVLLMcLM(;Iwf;<r>!(vzpH<bzUKVyP?Ff>tK`~O~Lk~~qFEKfn!DtW3r"
    "3+BK^codv2@0MrCvtbYHmuJdz;UGLxX39U6S@I#Ytd<wZ%i#o^218vSZ#5Rk=Yxx6OI<84!<|>cC5Tp+%0<i-atU*#T+&>F`LC64"
    "h1ba`)Qxfi?pg?OOejH~AKomNQ8&vcj4g68b*o%K-7Z&AcgUI5o$^u4W-lC;56DO0B1*^P<MLhOgxpI#EuX_IuE^)*r^W^OvV2v("
    "3FFmU@@@H+d?9pOuB_aV8$)#XzWhXfBtM2{C_RTV;kWWT`MvxRe!y?2qP&-D!!$T=zLzh-vET=}p7K#XVSbjs%0FeM{F1ksf8>Ai"
    "ADJqD<nFK-cA)K<`B#2!Qe_XkHn}1zTv1>(zE#CgY)B1xApsu1k)WZp3Ym(fn2Li84?cwzuTlhdz`&4S2`YXi8j8U#_zte+SM~?}"
    "O4Cq4iBkefRb<6OGAIGn;I$G`N<wwm3vb|`5~ci6B1(OD4}URo255k*o5E2gk&+nZhLR{Pl%&cDNMR*YT4CgqN=hXYWC2%Asrc1Y"
    "N@pdNau%x!scDq1N*X1Dl}5=36N2fK%t|_?hmv0Di91}zRY}yW$^a#sl0(U^<idC2P!7ct&aLE8aw~<Dd`f;O2o<dYia%6bsc)53"
    "x?lyR)so8QU>T*NQbx(6R#KW^MYW)|+D7RPz16l#AEm9*AA0=1thU2_+9^HN9!fv-j8g|HgO!2G5EuzfP;UX3LxYs$>L8^$+z1a*"
    "h9aZAI!sv_8m&|bk5MM7la$HIBqgOfMVYEhQD(zjWtuVrnyAy1r`B|3mNH#Qr%qRDLQ{37l0luNv{Pp*bC8`$ov$oZ<|~~M`$PB8"
    "B4wz$NXZahtemnID?hCz%2H*CGD=;htWuUK1wyNpH8?G6;bm~GqJ<Nb%{VDrAg!991ndOmXfQ!(9onR9RW>Q-A!P4RcH*QQfkC0&"
    "N_KURQcK;doKyBG2OyWaPf2YbQ0l1%6(e*=$zUH=t}2I>{OU2~KRnSJ&{aLHTv5&_*OiOPCAg;CRBq#RK2{zoPn1W>GqBX>$_JdN"
    "9O^selk!f9Qr|0IaDqJQSLGW%h1Ks$5vZa5P&g=1RQ;vcP+a||h$>OTDpe&Ys|soa%Bf6^f%4E;mDR+ms#aBXHK}T-^KC=D5%j9D"
    "s!v^I`_+MJKurXFVXzuh`>Dy)<S-|cTur5>Py^w#YI-%D+C|NvUb1tm1=QT?a5axwP%W;Of^KRVwIc3VS*@wI#@#xoP1Ru#?X*xw"
    "s;$)Wp^oY#wX-?~qfbCjac7uX!WpAZR>!IpoGI#bb&5J0=D>1T347rboQI2W2}0HswP0k5S{|xEHK-n$s?JrXs*7O-tcDBl!JMj^"
    ")>L(4WSTl(ou)2<wQvTm!bfwO8e>gUJD|T4bdF3{7hopq-~e2MS>|;02-;7<>BtQAoH|4OjQ9h7M`o(C)S2o$NPtan2yVe`D2D#J"
    "P#+pZW~m#IeHd=STyvJX18qAav(=uFIqFfY{4(N|$XxXpR^y4Dt9qm7ssCa0N3hVGr)IV0sX1VHWS%+_Mn&eUyRb4Iy+GZKnLmmw"
    "RG+E~)fCZ-)TQbo^)=M67O4%PaAc8M5o$uM$YS*kcI!RlwHB*2VJ_M>!RE*k^#gV)IbvJr7Fnt;!)UFn<?44lmA=+WHBDrt+CQ>N"
    "y&hSk{!`begRM2{1e7O6)~V~UdoLp!u+|MK(>ACaB$!}rP$xra^fiO#k&Wv9NP;>hvPs>Ho!j~U-Lp2SPa|8@dDa$n5aQs-Hr3X)"
    "skabsN4Beuwq1>j-l6VMcc`wmL-oKSYlpfNrbc$C(;_?7)X{s?mDV0LCt|MXz3M)kqWy3Lp1~LR3C!NB#z9I*1BD`c)v8b<vQIsT"
    "tG>b?h`0BttI)O{5+eK6;~0%-`_**zel??gK&9FNRYJ@JM<WN-S2zJDAd7uSEdcc*ht-pK>Y{d7&1xT37oxsBa!mC_pHThU3H5R0"
    "q?#=Hq?$7NlzJMc{RZ5J*7hm2I~0kWR<}gXsO=)>)soO8a#6jDx8W^(g9-LUbwK2jdKquWJ$MJdQ2U`?QLn=XoOCt%n)*6&Lw$(R"
    "m)W;eMZ2Z0MjRKpt=_>&eFCa>Th-uM<c_Lqchrp0ch#Yh`|1PC<}ps7S9^l9^-O&ZFW@Cyx1XsG?C0tY`-R#g@)~FAt!ij*)gh60"
    ">PO7v6PVgNJj0LbXMFNT|4_3<|5VdOeq-PMr~<@96HSX2v>efrCTogT$WgTH5k(sxu{EFOY84$<D-iK$0WGM-Y9TE-r1^jJhP8+m"
    "))GTTm<M}3QCcRnuJ%T2NwjD!J3NKw$oi<I(DG|3wN$v;qi4`EBXgWLtCmjBrsdGGX^%YFwM=?WEgM|+<kj-%`Lw)xA+4lVNGk=s"
    "V3en@R!l3b^@h1H(<rPZ^A^|2XvMX1Fc#W*ifc1GCAIlRNi757f1WbhBBQ*v)Tp3U)GBC|pfWUurmzZ*!cw!M))pDZV7XCITV__$"
    "S|Yn0va7&ae7A-ZT2<|mR!!>!tIg_KXRW%{2R6cKxDIQL>Y8QM&}wTnv^vlPy1)PkST(g~T1~AVoP}#}3)UMoHOH!@4c2ODo8cU6"
    "FluQ(&Dz>|jI_b5t6kLUY6)gNt-e-IYX#fk0c<wvX`9gA##3J#iQb3ccpGSsw1(Pvc&s(jcEc0cW;VwC8*39Gou`R53A1~JotOeU"
    "&1TwujJ(fmgLSvnI=~^Lt!8-JYe$TZS`V$G#`KQbF_gKdv(^o({|#L4tSNBZ=&aSUx@cXo+U_9fT{IOmy{py}twpVF+CN-X%<8TY"
    "y@yu9>ZNt`^wmOoKP?QGjDA`NtG_l#>#t?@4A6R81GS;r5G|2DL>p)g)n;m=wONo>pQ26G=4kU_3Ap-PEfz9*=W7e_S>s)(Ez%Zh"
    "9XyM)mD*x$DYA0ttF+a4+G}7BH1Vv_zTv5^gTvZ-Z38IwMs1Upplt!4o}eYR6SP$JChaet$Tn@OM)j@QVQZTv=-ag&*!=^L4CS_-"
    "-C8RBfOZ5U<=2mB7p<e(e>hby!S<Zee&J+%chBPaUD7UVSG3!B>au=K8*E?K0{V3=O24Vy)oyCh`Yr7RdJX-ab{|hMx&B6btG&@a"
    "Y45eq+86CBIG!(BYZ&hNuKm!yYjwQ8wJbW*MP1TuUC~qPs&4AK?&x0quN$Lh*W>l1ki<!>=hM^Zx%G5<0X>VJQ_lef_3}^+s>5fv"
    "Viwf7RZ#a@h4i9&A-xn-fT~afiW-IV<aSa0o?T2Yt{2nG!XvYop2jM!=eCRM`Ry|LC%e2}5hFK(CZJjs^ioCzJ=(6QSJtcOHKDLs"
    "Rj-3li`dolK2~+T7G_WzcW4Mrkule*tJl-(>MivKdUL&*-o|LAFR^;*eeo%0^wn?K1N61#Kz*n_P#*<jVH{L42J7?m!TKsFVhz<7"
    "AS0VGRIduv?NRzfWN(J*#wdN8F;*XsD_6rsW1Kz-BMh>~>${Edy5>yKlNl5BDQMjb`;1BYJ9~<Lz?i8&v*+ojj0JifW0gL~TCG1b"
    "HtEx>&H8SP+{)OEx$f3q8+-M)#sU4Hen3A2hv6r9jDz}9>#%+VEuW2}`Z4{eej1`teqbKc&!8ozeOy1KpFsJFzQ(+!uQ%`M@x~MV"
    "ss2QN2Jhj3`9wc!KGpLZ&-A}&J!HPnkC-p@qvi)aqw!Jyt$)-FL>GLJ0#ZU6s0>%lkGf=`&-$eQ(Ld?b_@w*cn)ykWt<U;DoCeeQ"
    "tOwzy`9&{ge9<dHHMoVkZhh6i;ZxlBp{IwG)=%9we(F!mUzpDyJ#75ZUz)@yV^BkcDBCbB!!Qy-I%o)$EYqlFSw>^SHA0XUniyUq"
    "071iN#G;fGdYTa<gAp-W!gwpzNNyyC6h<mY4J9FLr!Z33sgRe-xNoO6^4RH(dZ@KEG8#$jY(@>c80J#Us1KR#N=6l<l2H?y8kLP&"
    "s5LUGVII|t7DjcWHq<q0;C?lY=IBl7G(&r9jMdI)4;`Q*bcJrv2L{4m7y{{I+ZlPG5EO}RZ*<3173}uL0LXxPJ}4a9!RUmMdO|-K"
    "4i)VV#&nR-R~$;jb~Jh+tFqn6C>Yz>=wWm=#=uyZWp_4Kz#7PczOu1hjL}9HV;p3S?P^TG?AF;`jRd=!kv+DD(HmD!fh~3qV~5?_"
    "aAW%zeKGU?@Y?QU{Di+y6YULR`x^CQ`x^t$%bkJ7AgnIz3^JmiMeJZB&KY71#Y#sQ!;B8G!;O)c{ZwNV?mx<y205KkMqcO|JKE?L"
    "JKiYej5m@Y_KTf}yh%pN*vUpEXR<LkcDj)+c7`#_m|>iQIk7X1xv_JNdB$903EY9Ds4s^Vu?via#sXta>@s78vCP<RtuPLwv?q3z"
    "anx9C?6KAu{~2qH^Tt|Z2V91M_BvyuvCh~DSKum)v)3D&jP=GzV}o%Wy{F-jwb7_$Cm6TTa~A5@n~kH^X5)P9R%4H`)wl<9>}|$g"
    "W1Ddw9>HTcZf!GG+S`o-#&+WY?(*E&W$cF+#y;b`wcmJ$+6C(%=6T3?X&f`o7{`sb_EqB=W^xlF<#HYxPmG7gE915C9?Cl(jE}|#"
    ";}d*`AJD@5V03{TaUYEQaUYE@$Y^PPH1frLG5#7~jc@P^{y-n|t1-g-Zj3d57(a3KZ}j|y$>u+U00oapOlDHEUK}%P#CgnaaS^ki"
    "88I(e5p!5vv>9hco0qLrW;QdGSqo;xrAL2yvp#f$Ms`LstC`Vk2<^>GW>M$>UEzh5$!uz8GKbrl&BkVCvm3m$GMmlptY%YO)f1-L"
    "+014by_cEYEDg<}x0%Dt38i3JTwZganb#Z&pRN362{S+1^P9uX0?035F0u=lYwe=uZ>yO32NL2+nA_~qreK#b%bI1(a!?+|!JfFX"
    "W(BnFj%#H8vm2ZH<62-&Z83g(vj=891Z=0HIm+y8j=>5>ntjZ^@G@?Qna>$&eux`qPBF)uWt|CTIcJht!I@_MiJNZDFsGX{VIItf"
    "e%5r;h@WA$wPu)R{7iE;dh=N`O$%jz{2X(!Imeu8%`rnLN5#)IM_BXB`4AmH-&}wZ79nE^K8fR(nJdjz=0<akxem6#b|`GEG26jD"
    "YlFGhOfdJGo6ODV{m<HN?n1^%Ymd3uI$$0&51DVwqvmb%gjp^AtXaxBZ(cJmnH{aG=411!`2xCFx6F6QxC1ZEN9H)|z4_66Z>C4g"
    "47K7vn4it><}c9gpXML)r)k=vrC7368Q;%h4Xcf1SjFNUtB&Pb$)GMIwS86t%WpM=uFwm**nVq-9k3c%L94M9vNAyv=mDecu$9FM"
    "TTP)S^oO))>j7izD65$jWetFIDEG8ut)W(&)f$FDW;@R6XUAKKtavLcG>T7bWwVo5+3gh8I4h-<$4+HUwNhDm5f|I3t%+6|E4!7}"
    "$^kR1bk-D@1qJPl)&@JXmD9>><-$lM>}*y^JC{|~&TW;m^H_PUJXU^~4GW-td>(6Pd_JpymCw2ySI{bC6|st2MXi!nDXX+q(W+`y"
    "vZ`CPt>)N~F>uGOYkjaAT3_rYR!gk>JK`U^nf26eZN0MFSZ%SBL!m`{55#`f5bVM*SZEElk~zbymDX@;gf+@a=S;A&I8#ucX)VJ{"
    "mct5bm9-kyz*^V{2_QSGtO(SLUu6w}(J&@{wWT;~taZpvfw(??jkP6yt+n4?Yo&D7S*hS&{CaDvwcg6_thb85l=uzSwfK!zF=wMy"
    "+DWiBVe~C<J${o_*4b=rvo>4h5Gy-dt*Xv8tD3XjsvEz<dKbUb+HLK#4ua|&w2oNEtrONI>m7WDI`NmSYt|L(T-*ceq4mHzX+N}1"
    "+0U)l)^qC(e1%_d0d1D^+=_8tSZ}Qt);G9lzpxTHudRQ`zG8p2O2vJ%GCRL4V*j$J&1?}k6oO(fGmhJ3Y{`~w#a8igZ2Uw43kus|"
    "JJwEQ-?UTN5AD?UBRh@#7`#pzJJv~S7q`>ePr&D7u^Y!{vvb&a>~eN~yA)(|%G(v}^7bZtZ?>D-t?brzU%Q9B9N#bP{`L%L89&_q"
    "Y>%)VXS6-d9%KKo$J*<_?~Jpj*yHS9_5^#QJ<$$3lk9)?WScnC?c~l(d$&E)mJm}pv+UXSEPEHelO>vC&%-CZv(V1uEVH-U%k1pV"
    "ayy5!(k|evw(~e^?844kT)WXO>1?uh+I#H1un&qkd+ahWJbteon`obXz&>anf|~J%>=X83`zRc<kJ!iU3-(p}qJ7Q2ZkLL`Vber6"
    "?c3Oytj=Tmh5g!o18w5p+VAbRcAvQKHgkSr&cAHx{Ix|W<^03ERY!LWr(9gTQ`$-7q;e8NY9|e}i%;#$iBIeFi_7nnbBa3EoMO(i"
    "xH3)^)c(X(LcO|E3+h3AXa#McEd<@_P8gV{x}$*(Z9_Gj22Ks98MKC5;B{*_UqSTLa8xkhVYr6#B3#p{?bLJ{K?jiBn$9;cJvAK*"
    "82Y0i5hMxMcIHIYb{0p~aq2pCoW{@%;@vt<3it`Gr;g(VpQo<V1X<nTPq?o0FI>+Fdg?jZ!u6d$Zha@@Y2aLlYUreQ8#);w;%VrV"
    "3O95rh8sECqMA6LqnbL+ou*C;=mmw{rcRuvsgo3vLkid(YUZ>=Rynu1lRONO7EYe1R!%jyjZ+7*c-lJcuuC1GCuBvvTvU6fkJH|1"
    "=(cyVd)hlWpkBCxlhf1DY3z1#lt^c%i__U@<#u-3KpszLCm-a8Z=o(uUQbu2o!iwZgjgfo&FPCBDD3Ixw2bQEbas0<U7@I_hf@p+"
    "hI=`^G5dZ{!qdyC64l#z64l4)>GpN{z>lcD&abF`&f%y5PJefRQ{FScu_6PV!OlQu1dN0oupjDq20D$QDKvw&!GX^9&_L&GXt2}L"
    "GuRQrgPr*BFlVeY%sB;JL&KaGq2bOrXSnk_Ji_VZ8R?9|h+~}5&Q<8@8SQlQjCUqD<DEtD90qwNIFr#b50=6jc;QTRR=`Ub;+g0S"
    "h2g=84hc_o)+1YSr#Ks&Db5>EQ6BA?>dbMbIvZgpc-^Va7|%3kmov@T3-3U8r#U_t=b7%za;7_rVH50zeefO(cZRdsnc*CO4`8Am"
    "fGBsSv&EU|90UvHNuJrxN@uoHJ2J;{-MJ{wb-uz(&wS^*Gv7(<&UfZ`7C5J!1<nsh?k;qaLi_L{XMtz2bHQ2ST*PYsI?J3@@DG-H"
    "mOB~Tl}=`NmBS#5yBd43+F1wdJ*%ArXdhbRya}&$Hhb1OV}cu;ZP<lfo{dg!H^C|4ZgPr2Nq4ie9jhqrZgKL%LC+RvNN}rj&DrV{"
    "aCbR-u;LTgm2;l`&S5;|BUsf@s2x7+?20<(Tz8H+w>-z3+n(djJ!lj>>9llDJ7=+)_U<|7l5@@}5Wa}<E<0<2SDfDNP3N|A)42l="
    ";2~s1TSce^viGK=f(Gq_H=TB&o6b%+AG+n-#g$JWyL;Pd<lb?DQFojiQTLqt&OPTTG<EMe9`8Npap=C|^WJy9g&#PNaF>AhkrVPh"
    "cAhzpoiJjR@N?%EPScst3+FXHv!dQOA8|T9Lqh1CliB;;`GhC@8?D*BAD!Q!ua4k;b@F<@I{BbW=$rF7{N4G9r&lld%b6Jb<52gX"
    "Ge7vxDG?T3$rasdUeWCoRNY*z>bAgtj&0X)lR#eAbn~H>KWMw>BCcD=b=?6`9@p!7+*oMq^|-x4UYAGt+@h|}t?UNfRFE$ma#Oou"
    "HwMx`S||lI+$gs+)N~_m8R+GWcFQ6wlN;yik$88YH?iB?P3$%aCUzT#lDX;KWbR0B3b%us!tLm$bhAKPcpgdXro*V+-K=gl$N~Q^"
    "&-Z3^7eS{`Hg~Z%yPMO^<JJilatB5gc8j=$-R<7ut`uF$Est4Lzzmv)E4r23DsJ{*HFssOrmID2xif-w-NtTRx0_qf?Ew#>>bp(c"
    "`fhA=12-<ZsoT?S>JA7scVBv&yG=r^+_&CVZnJQEw_LEJ+t2Of_IEqG#ll_OlELn7Uu3ro_jQj&4RD9M1KcUl%QL_o3*$Wl-I4A<"
    "cN{E(<**7WqP_S3`yh*VkUQEP<c^04un8)82DuYqGHi!Ep24_wusg*w#O((wyhGeQF+<&9?of9O%z>>?)iczc2D4$VXPCPZ8EYZ8"
    "cepzVvzr0iVWDTZyFX@xyV)J#*6@sQJ9tOAW8G2iEU4uf<=*#<cK3M4xOF^Z-F4`xi}=Dj);$_C-rbK`PK3jr32qDTM0YPnKIWO^"
    "7V}Par@52eL)d|-FdgQ>1<w?>n|F$PI%cYSCT5y@1X<5K)7-N$)7^71Gu@}|O!vBHru)-7)4dQg+kNPn<1WIAMtSGDuiUxrQ_o!Y"
    "vv<C`*q!e#aTmC+Jqz6HF$>+L?n3tjyzwk_-+30f?>$T0J!t*sUFuTbQuj{GGIs@bZ3EnkS>fJ~S&6l*a#zC|>`GbhI`?VJM(lTj"
    "yA5{0J~)V7*#*1ZE$#t$6SLLbiQWAVS$j}AhVL&ihuoXq!|v~xqwe3B<1URo;R>-QT^4)FJ>#Bo&%#Bx1UKL=+=tfQQ*IaN?mg|E"
    "b5FbX;2~5%y$y_tJ?(CWgRy7aTNvpvRP>&4dqN+O(7pvu#GZ9;<1SC2lJ~4D$DVgDxaZw#(BFIB9pSy;YO$Bx%b3AcnCQLa8mLc<"
    "z3fi%LhKdygL}oD?7iYngUP7hj=kny#|Tqnue)yS4fiHyzSVof-3JHZOYBYe5qyZf<sS3ia(~9&cJE+i7rpn~zp?jS9`^uidEmZr"
    "AGvqDkKF%tTn}J-9BmtbW25ix4tMm#wr$&Kng&f{r%f6(XwulWZ8x@U+qU1}zrO#N;~eemJ@?E$N!nYG$li;36ZJ6a5xj+a{==x}"
    "@Ct~16!qGF6cuG3M{)ZE-}+h9C;wSgG-&%G>YM*EDxG;16)SiZl^$&h`#LIvc^4HgcpvpO>U~sm`!VWs)W@h8-p8og_DfWB)R(9q"
    "5Yzh-Rm_WyDhciFkEn`X3@?@!+lvRW{Mg<Y8^;qE#rG0;2~o0mi9G5h_Of|NyzG$M!+*v3$vovH^XlU-LC=fw^#5w#_oNqi{e0pT"
    "^@#V6&%82T=oyf{^_*wD2&8}`#(H~f#7l{pO7Pi4yhApHcf_XhQhTYq^l-|i_GbC1z0)?Wm(EM;Wq^#Z$xrL;^wVLF3|=PK=V$iv"
    "BeMct9?#gk-VMK?cij~9p4lQ^1+R$r&@bUt_DXr>puAVrs}41w4%CJHa00Trs$Nc4&8vqMHQ{HhTJF{IYQudf<mz}&yoTPd&<Gks"
    "XY{&49KVtG#x(Ytcul<)(8~MWYYvAndTiQw-Mltl0oUH^fH%6J{N;7`dcqtqeh+W1*TY-t_4QVJ{k?Sl0582i(A($@@-q2@yp(RR"
    "x5*pgZH6rVP%kUA^M`p`z2V+WI0D)I;a(Geg!hL((%a#U^p3$P_zmMu{wQy!H_AH>XCN2Go&C|?E^oAV7ILHiyFb=j=#BOEz<J2)"
    "kN5U@<GuX;1aG1@!J7w{;e?ss<#Q9fQEsv~#hdEgfICpspX&AZr+LNv>D~fwy0-}KL2-=#^=Ejuy&2vEWLwgo>3uV^yi)!=Z!w~l"
    "^XGdny!l>vwB!5*-gtkp_tsm2yIA5agWPVZx58WLt@74*YhgWXz-?T?Z7lJ3du#kX-fLvN7VUn2ueZ+M?-g+ey~Ex~?-6d`v3J_L"
    "02kpY>Pt99ad*wT?%ncU`uDvz$m*^4&U+6Z;3GuCSD50z^De?w=;hvdL)?4si2uR64eQ)T?-R;h|C9IJefGY1pS>9VXYU@ofe%m^"
    "^J87K_YD!h`d_^t-ghsi|K0lmv4a?X+yH;t{8;`z6UUF|$MHjWXX5+G{DeM%qcF=P@)P@s{G{N+F}UO>@sq<m|0iGhp8o((-ulwl"
    "5F;?Y^^NZ!o3nljKeeCMPv>X!Gx?bzA1p#|v7g<~1<T=tpTl3_=k&|KN;riltNh&lYCpff-Y?)6g#50!U&1f$SAeH}Nxv*?a%KFA"
    "emTFgU&XKLSMw)Aw5jGVan=1Aer>-l%!aw9zCYh@;4k!l^P8cx@>~18;4l<*ZTyXXdw;Xv!QbL{_6NdtIPG`whx>o}Jzym4g3Eqa"
    "e<+NC^L{sf3|xR~{$KuHzo&o8|Jy(0_xAh1SeOJQ-BAC%Kg@rP(PV#$KNY6Iboc~$-Bf=DW>sXGA19dOFYxF1pK<b8ZY|Ef5%IRe"
    "E`N`|+dqhm@8GK(hvnw9{|p)3^soBg{Coa=DCO?^@q&l`Bma&65wqV>;sx=81Rz1d2G|RS;0T@!hmEk7B@7Y=2?GWe9E^bff<ys_"
    "lXxnEBtcT}AvL6d({KqkvSh)PAbIc;c#r|c!FAZo{2(jdngj_s3mzhqBt!@4v5QC21Zfc|Ge&7h`k)fe5M&851yy<WAV-ir$OZYJ"
    "0gS}lIG!VDjVGgc?x0bSH~0(s1o?vkLBU`tFB%jNiUu{HR!}Uc4O4?ML3wBj?SryG1*jR63+7_>cZ}u-6@wN*<)8}Ghi<Sas2Ws<"
    "?$8UCzy(BIj;QruB_gj1>IOf<Kv)B}F}jB=e}ROeanK}a8?=KS5Qnr45|9o-zo29AN6<eQ3`6i{1~M?nNCpL&$gtpkFf2$!Mg&X6"
    "$Y4}3GI$h>4h$I`tQTX0@hFpni9u#EHJE|S<C1y7!eCzT67?HoyABzxMHcHJk=z^X!xw&wFZ?Mu7My~wker+fVvy6p8GNx{<)z>*"
    "zM3MJf(W@BXh=b>2RHDw?gY<+7kK*z-rgp^1ku5l;Cm30_#`GdCKHjAgpe$R5kb<DbR-+e4mlw&<b#q>3YtKKW+O#ac9ILLN<e9-"
    "19jnNNI|ocOi)baAO%SdQWmPhZ;+DaAjMTqQVh|{K{MzBB~&g_QspLjNN!RHDnWB7rSgz}kVP4lkK{)tWmN%EffOJ$pf$v!1xR^S"
    "ko<z3+CY3-kW^5GNG(KZ2yJ07yrhLlMOB#mN(vLf3X@8z2q{C0kjknkDNc%#jxZcH)8eE(W~!+Yq%%(41;)S*T9VXIrAQUrLQPeg"
    ")KX<gby|khR%J;CoTMf#N9wBbq@Jok>Z{76J5F2;YQpdElvXFTNp;c#nKw~2Nhf634!70-ephu#J=|VnXs+s$mZ|}1ts0XKstIX|"
    "8*d36RWs5GH}V&0LAt8eq#I7(U3DPwSVz)Fbs~M$pJagQMh2=Lq$hSs$9j>!NiWhH`ojPi3S(d_3{!uTzF091extp~Agr7K<<ZZ|"
    "`jKg*A1O%tk<scOG6i2?I^<*n$pkfs<YR-$BsGK-U_;3WM4h6BlaXW;8I2N0jwKVZ!%Q-sOhRvgnvC}+lljnyP9}@g6tY;&AhXE~"
    "Qj5+Z3&=dORxKdw)k3m@EF>%86x@c3d?DGO7Llc75m^OK#A1>H{!>fIIkJo_hZnF#Ehqo6<z%Z`LGp+dWSd$^wyRZShgwZ`s<mXd"
    "T1R%U^<*PiPfqgn<Sgt}8^|WIft-f6bOY%NyVwSDjcp`GY$CJdCUQ`1CR<Q$KpVD|93)%GMYst8-AY2ZgZZa0m~SOxU;-Rb+sIC`"
    "jqHL$a2W2uLAH%NgQIFYIYPFRj&wWu6ArQM<Q_bS`C>acrgo6aWCuwic97$0CpnI2SKul<gi&-SdCPVZpYJ4&?;@k=E^?IZA}Qr="
    "G8)FfDYb{}C3{F0wuc;tk8CeF0iVS_V(C6|lI<g(;VaDL`^hn~pL}8a$v61U4v^>M06C2|8rF&fWCLsz2gwC>h&;ln&ay)!CO<?n"
    "KxTfJl$M9dC3S>!rANqlc7z<4N62M$lw4p(NnC!ER2E0c6?Ke!!cJdcB0WYfvSXw;KSoOM<Kz-MPOhnwWC}e=uCS9N5kE;@%TweG"
    "ehp{g9bDt5$W3*IRG?=_T5*QlRu{;9brE-Uk$C(fG5iv_MlO*6t%ir{DoG=+<NIAFFZm7fT-_wM@b#WS1A3E;VK+&7ev@Q^g|LX<"
    "A}`f#av#6GH&9UACa=^TlAYfnuhm`hmfR&d`CU>)-XoLPeezB{AbI!$k{8~qhh#c^NT#xf<b!%dKB~uLI(tH%k|*S|dQM96=VXU?"
    "PIihH<ePd)O7oZGyLyHDcuivHH>5m&Lt^T;B$j?hKI62p^?Ndpz9;wOdlE-~AXWJX@|*Zbs`D=-p^hfCc{E9+zmjj{EBOvTAU6F<"
    ";?Qp-iT;kio4%8z`Ui<YW6}gr4<7Sav^I@JqjVe^m&T#Kj!Od_pHiKS4&YJLr%{wc6=;L;Ans8@Jvs#KSXd~0I*AiHN>Z9yGdhEF"
    "npO*1hYC8I3%W)Knoft*(2$mtA<du_UBV4rDGkl6EzP1G&8j0bCB?rWIweg_)6le#9&+onv^Y&iGeQU0!_(0@A|1`E)6<ezQ3_8="
    "!!Q^sGt*o&Gc601pqt1{$3Y>Tg_fgPXl1Ad&7cJo)>&y`nw1uTqW^1kHd>x$ql0O7+7F8995g4&KTtyFqFoSumB>X)>fE$B%}q<`"
    "JhUdwOAA1MnvV{Ew>%#$tMlVN^V23!P8XyDX(9TB7ort)5n2qpHHL4z2(7G3(i*xn9Vg4sUbGCYt;^E($i5p`QI>Xx2~bCuqrc-s"
    "wP2{IL^nYLU75C|RcQ^JsFAKt8|xZ$i>yWChIMIkU5~cV^=TveGp#Rv!F~<tJZP(brR{VhIv+C~bW_?%H>ZPel0S6|+M2eaZBTmX"
    "wsgGcKs)2Mr=abvJJRW*BV7PXL}xk;Pe#fvG+K0_|L8wxclrnIuY1rTx;O2ETbl}_b$|LVZeyJOmyXwi=@8uLaG0cr(TQ>d9Z5&f"
    "@h}^v>ydN}W@bTkIf~Apqv-^g1e0Nw9z$o+v2-HL(c|b`J)X|f6X^myi7wPr=@LDY`r&Lk7tt2bIdrw2N7w2FbP-1D^+FmaTu3+Q"
    "MRYOBe|iaBPM6Ttum=8vZLkw=!vlB(kKq_!LeKN1bS+&<x5F;DLzmGNum_$&J-(c7LBze7y$|d8N_vp4q=(=Vyriq>M(lPJuE0C&"
    "x*m=p>PNZ`&(_iF$YK-3V*gPlHq)(iGyQ?63E4K96mp5}Gzr^IGl|`FAKgt$h&{BV*hkB;{Zz37RDxy)se!uU5Iv0DPoj>nBeV)T"
    "LC??=w23%N&(X8=JY0ou@Dn>rZ({xtJQe5YHLSQL&eMxnbprx+o>JJ4xmV%>Z7VL)nCv1wC@#^<INeuqg~pUu=}p|)LrBaX(6aI&"
    "eTCb50?*++e1K%^F^ytRXma*~CSosXG<{7&_7*vQqF?DJ+D(3;8Q2%vUB+UuSu7SGHpoQmfK0+9OU4NMiKT$6GKyIi#ZoelIY`YY"
    "<B*;SmJ!}cg*FvS!_u)#n9am8vn-GeazQaD0VSc5%)&~stgJB0&Wf@eEHC7TN>E?sU@c@WRuyk`6uDR@nU@v7ikk43EQogsvgNWE"
    "D~*U{;k+!*DzNgb27Hp$SS?nK)yAj}tIO&`BN)$qVGUs}>JFk2Ys`LUU08FLT()38!DQ2#^%8AaG1(TmwPiC*TejJ>W8GOh)&qvX"
    "SeO7*wqwPi8qCC+EpWiJXFXYaHWbFO4y>Q(z-F6{tT*e(hQl1wnT^Dbz1SaYp!gGQSJn;sz&vOpyRy@!D?4YpvA%dR2Nu9$jL(>!"
    "tc(1ctzdt%KhgdLD@`A^+Vo=sSU<Lq4Pq<gAoj=%!Cphy2-qrzu(ue0Fk{$cHipfDA7(6@hEv3_6WJs-g-wUMat2$*W@EqEY!y70"
    "bJ#aIj|n>;`!B?^MJ!&pge_%D*h<t%!euOJxSS<}C`f5nGZL<0>)9HXmTzQR*+#Y<O7YEX8{5ft!#SvFcd@+~CFQ$We!GtyX8Tzb"
    "Kfung11uXq$d0f>>=--6%JK`WioM8c@QaM1t!l5ZvEnMb#;&uQ><){;@3IH%E}JIqvqvbLKVrk|V<z}h7J`w_*n9SZ8UB)4{))Y0"
    "uUIU!u^|iO;ICO6$OWn78<v8<VX5UimXCj61t7ir%of`(EFS;DituQb2-b;c)=);XCH5;T#=o&f@;i&qzq2yX82wiA2P?;au>V9%"
    "UV+Etn?-CMhsWd9cp_dKddkE+2~W(EL1pf93XBUbdB_XH39EQ&Zh1;rD;-b89j}Nw4NQ<}c{-kfXN3Gb6VD2{Q3~*aybv$JYr$7p"
    "k;f0K^W<S2UYFP5^`Rkpjd(r&Gc@51_%BdKG~>VXX1qCchHktCZ^_&84$u+)f-IsfF96MLTRzRU<2`sgp3$}AIa~++H&&Gr9eIDz"
    "i6;<$^4|PUUK?#^+a3MCd2=y{59NdS0+=cW^I3c_-(!aG5tyAJ#`DR1JYOUx@QHi^p8`{19xR3&VhUfuXYkcxKCdDc@@0GxUk<;D"
    "rF<1%&0p{}e4p6BH}Va93+metQ*7cd`6hl8Z4<khZ|9qN9I=@ngPv{+KQ6X#F1PY{Vmm(tq1??6@!k9g-@}uNy*wFQfQa135Ac0F"
    "x!A`G+5P-5Mn@q^9OPHTA@0K#dxR5ljAw)l@&p&+1kVh&#Yx=RDIUUIC?QYtY~l=mz|U}vHapyhiRK)C#Lw}Z;v6p{&+{w%JkKxA"
    "^PKVme=IKWTxiS5i~JS8#IM6^$SW@KLXbyZ;uWB(yv$RH%RC=clvj9Bah1P-{PH?aC$967P+Q*Mh2%|MTHNGs#4Y|-+~MV*fxOE<"
    "^SivAeax$h$GjFal~4FL@r3^-pYjj<DX%V`@;cB=KEv8)yq<W*e?V*boPXiZd42JmH<vGXJNb&omaln7`3CFW@%Zu`|3kj#f69+M"
    "k^ICH%P%~sjOJf?H2)4|L^S_deCI!S3=vnv68&Xt5nsd>jbNO`A6>yjYGK7}nNp+|sYGK~AXACWGPTGc(u&10omc|<WOh+WWEV?J"
    "E^$iYc4R(rMHUc6L_tv;eu3+<h$xMj+p?UfAj*rTc;l6<ELw;vq9t~0jFKd5iheWkQ`l0Fu$5>nT8V?Qjp!oUigu#Ccp}@2?+`oe"
    "Bsz;u;!o6FMR(Ct^b-9<AMp<igW+&Q_7T_M7PPc|#8{Ya`-%~wulQH?6-VViVt^PZp31?9H$;rZoAJWoVhmO!2}g-!;RG>BOcAri"
    "bn(_r7qKJr#WFEptbh@6fmkUPi!HDfPRJ!<ES!|f#CX_lSBgn;jcDf9irr$ZSY+3UWRdk^yZBGMkz2(!u|w=ZA>m%}RvZ;4ps773"
    ";>oMxhPW-J$~)qNxFc%WyJEV$FCL2fVy1j7V#z1srFbIF$fx3&cq-1yH)5ImiaYrx62K4nT_l7U;SUi*{t!vvgNz}Q!bce&Z8Di$"
    "`m&#-Qot|L$l*}crIcx923a2_%lxviEChw+GFb$3#bgaxT&|KO<r-O9)`E4ig8Use$%^uvtSsBZ1zAO2gzK`ZydkT}I#3sOz-728"
    "tIK+@Q`VHb5oHfn?88h?c#K_smJQ@H*-*Zazsi@gv1|feQNNMR<a^mlevxft57`#$yFgdyCI5!RVLv%g4v>RjFvJT7$hLNXoM;Ei"
    "A##kIAjiri;as^0Cs+;paf)5YDq(m~9+C&;9eF}NLWU2JVXW|$e2AH(;a%kPTn1t6(1Re17bXc4p`RFSl8}VSAUV)b0R9&)G>{%L"
    "!BjW{7vXZq!VEAC`dA)DLLR1ptZ)D_S`kV_NekIv21e;1I~;<WVHhfKkOFc+Zny>aVX0MNO038US<#<wb!d^%9C!-LtqHSR7rsD*"
    "SBOvqs~5pr$YWE5sl!xZeu%G9g=cK0FkhGjduIuq$`anSIl@#bN0=Tms@!3rFmG4@a;UsvE|otl92N|VLIG7cEToEtMO3k{Y*;Mx"
    "UGcC?SUfBbZJ>KtA}j?Jp{y$vw#R5@SURkP)nmeP;aIGkhf(FQN>~+I!(xbXRl{aswXg;(MZG+%8LkLxg&o7%VH4;9f5WP<PS_NB"
    "hIPX(VZE>c`~fGz`eBRkm#`&l41Wz9!=12s*a{}XE_jI*ldxhBGHnmz;C<LG{1|o!yM~>^1nQ44vFZ`_!cKi*SlBxpj^4lFKQJ&H"
    "1e3$T;ZPVKj>h{F!YTL#OoO=~)YMR^X<?$stZ;rf3->uI%nW1P+;9O_EDV=~J8*)n;p%W3YzL{<h8x25VGOlCOrbV~TQIvD8SV}D"
    "h41jI`G8->r|@Wa9HLR5hUfUjorN0^OPvXSQfI^4n2C)xN}UVisPo|k{35TwV~DRVhD2QsumA5CiZ)c&!X)Z?_!=`w(MHsbFqyg;"
    "CRY!_Eb3wSCVUuXRZqg4>Lq?Vufl@rO;}jHLoV;aJnD1!1(|$<?~q1)4Syi}n2IT`gffr=bxM^=rEnQlCY4oXSH)CyRa{kps!#`h"
    "RV7smRZ5jsWmPLxLG@4-RZmq(O;(jv8|aOdRdh|&5Ub~_dg?b_U$s*|t6yM{YM_=PLQ~a9{R^v9W7Q0XpdN~-!*oa0S#?xh;7{lV"
    "|6t}1^!lm6YJ(o8hO1#}1dN2SFb-zIY?uROux7d*u0~<yEEuatt1)V{YN^Mn@pxke>TY_1TB9bYj(Uoks-~!EFdde|N+_?Vsu`GF"
    "u4k!ndbV1k=Bb6qe3@FUI_cGFqh6;L>-FkCy+LhKJJlYwTXola)jqXX?N<lY-}<OJp^mDPa1q|9W9mFSgg*M1>I(y4hCZPlW7Tza"
    "N=?<L)NFl5P0(jmv^uNG+H-1-KCf=z%^3Qsimz{~Tk58|gZeHaJw;inU#qw3wOXa$t2nSme^8&)S2bA2)(KEn=)~I7Np)qNOefc&"
    "*4pXx&`?Kob*Su8>Qp*|&IoOECf!bF)&q4GJxFKOopd&x6AD6U^m6IkIuGQ7;^<Y=1@uT=Sl5MLpfhxVuDYnM2Tfs=E~bCeCG;4W"
    "piAlIi1f2AgT2b@@w%d3j4Wy)LVaipf52a`3^Pk~1N}Svi|8x$ueu4eM%4L;(n+^Kt}S&(>^M#L(fy#m{zp&Llk{X*q-W^adM@HG"
    ")9dtVy+N=4e;f5Cy&1N`E;tI0F>?TJz#Vu39o!boZP5qe5X5j>^){5l5X)`XJM?ya7S6#7jBdkycnPE3PJKl0)TiJTcG(SkVIN$C"
    "XPCJJcl92<AI`uVNZ|JBdsvy=?9~a~0euS@tZ|3*BYjL?&?oe1M0|}M&%+hChTe5Vys9swy{u2VEBXgUr`>fO+uYD!5#a+ei$osl"
    "r#NLa>gVtgJ|T;@@DAC>Ffa9cWFFJJ(qFK{cRYCypRw{g-ukBFn7Ag6Nemt^5FlZqi(_`UxF#u9aIlfMCPgHkNnqlc05oiL@lD!D"
    "0uyBtnndsuI7k6gT|#rjB{pdgJx?T=IpaLzV;2HxA$!C(6f@}{RYaN)yBbJol(C3z5h((h;FNPFUnHeTWm22ck+deGNpCX4S(n9R"
    "Gg(Y_$PLXg$^rQxKm3d*1x!wp3s3W6wxB6wia-TZ*i=NXwkd8Jnv$j}w1hU$$dxjsO(|0jszG&V1#O`n%(11+ZO9raZJJ<ZYq;%7"
    "o5UC=kCZV@O&PPwl{Mu}S@Rp5x0OsyQ^|CN?xwP-13jQ8tg}^2T~oz)k!q#}cI$(>uBr9^2EbQa#|$*}Onqp8`WMp}dp0)BV6AOp"
    "en)2SZ9CH*nRSBB(ARV@T}(&l1l`PEFc7}jo~D=i+w?QNp|APZ^f!Z`LS(QRY6hEOFbd+@p=KOL!_5dY5`MB{%>*;iOhTDzW}2mD"
    "mYD}J?Hsep%rVa)v7K)gn1yBqcy@(ZW7e7ta1r%Jv&C$M?QjX6V6@ZhGOwVw+iPOj{aCl(#6p|P?KgSc0TbIEF!7)bbh8J|F>}yd"
    "hAR*s;{=d3a>yJvhs;&@2yyHolMvp!L*|P+Y(AO8W|2E;ZknU!3s!!G5AL|h6ggo|n$yO&XUr#e)^K~)lyv9KEpy&Td)|chg1K!j"
    "m~ZZ~NoFq_Yj2p;kQVYqZkYm+JLayrWA4Fy)DO%f^U^#v&v3G*@B-O<bze*x`_&YQ#I%8pW0TtiHmOZ$BQ}XG9r?*dS!UDO&?@U}"
    "8k@>ih@{0hz0ClbARAo7C^KBL8Er0`#pZ<E@Cr|J*t|9$6oAs`l|iqdEn<s7ai{>7ZBdMi+7eI_Dncb#0k`nv3T8{$a<(c|$CGO4"
    ")v&efU$&v$0V`ZnyVo|it!zts(6+TlZ9Cf?dfCqQ58K=Jh2^OKfwk^mJIMZP2it*m2uww9xf^EVM#k6!c9NY8$KWFT>84`uY4$2)"
    "cGK-OJKer=Gwc~V!(NA*5MWF}yP0;CooR2to&Ul3ftzK|*;#fD+Ieoa-DzjrU2xCNu@4}9WUjqn=h`HZd3L^?XUDktHfdy`U1OKp"
    ")$jsBx6Hn@%j{ct>{i;f*yX3lYP;X9u}|$fTOhLD`jHKGqupTtgH7-bqs{ObGtqXNeS%$g<5b7tFL%Z|cNY8J#P_*v@1sQ9M_BvJ"
    "KF3Z^+#CDFe!$#E`^|oW&+yGwjC{90>~|Z}eYbHT9t?-=E{5CXV!Jqy2o9r{*u``4T|%_U+)pmbc`k4a3~YAX39t}xDP1Z^jXJH%"
    "?6SD5?r)dPEpWNq7MI&Cc6nT0SHKm7-(68x3`)4tt_%!D{list)m(k|Gjw$gU1Mkttzawc#LQ~f#I?rkLDv%VEnQpJ-gSgdFbF2N"
    "4z4o<kxpnkxtXYGq^n!zdb)+Km+J#>TyGaf`naX8zncWN+yFNl=DH#7sT=C9yJ2nvY=d)f-VJxtVFv7SBitT0()|Z}-6%I2WuF`8"
    "?z!=98XSV7a1pM$iHJYZO>vX4X0khj6=@<f+$=Z8%||u~BkSA&>{K+e5zqc}#UtC?Ww*oahCOf$Cq99bo<-EN?g-)@cc+n&i=1;Q"
    "Bj?=(WR?YO-pB=4D00bN!H(D5ZC5IC$K7>zTxPU+Bln#jdEg$p2kw!3><UJnx{o-ei@b8L-8=UIqEVNLe0Jp{(eAtZ28kjfk|g3o"
    ";YjjGR3wa~j--vGi=>Zah-AiG)<|~90VN~ZBDo<il)!9$C>F^XDHzEWDFEg0v>=p?6pa+eiZYQ>k@A==k5VyG0sarpq$o)"
)


def up_tri(i, j):
    return ((i, j, 0), (i, j, 1), (i, j, 2))


def dn_tri(i, j):
    return ((i, j, 0), (i - 1, j, 1), (i, j - 1, 2))


def hex_tris(i, j):
    return (
        {(i, j), (i + 1, j - 1), (i, j - 1)},
        {(i + 1, j), (i + 1, j - 1), (i, j)},
    )


def verify_tiling(ups, dns, v1, v2):
    """Verify exact determinant-8 translational tiling of Kagome U- and D-triangles."""
    a1, a2 = v1
    b1, b2 = v2
    det = a1 * b2 - a2 * b1
    assert det == len(ups) == len(dns) == 8, f"Bad det={det}"
    for pts in (ups, dns):
        residues = {((b2 * i - b1 * j) % det, (-a2 * i + a1 * j) % det) for i, j in pts}
        assert len(residues) == det, "Tile is not a complete residue system!"


def exact_martini_crit_diff(s_num, r_num, den):
    """Exact integer numerator of (P_all(s, r) - P_none(s, r)) * den^6 for Martini-A."""
    qs = den - s_num
    qr = den - r_num
    t_all = s_num**3 + 3 * (s_num**2) * qs
    t_none = qs**3
    t_pair_sep = qs * (den**2 - s_num**2)
    p_all = (r_num**3) * t_all
    p_none = (
        (qr**3) * (den**3)
        + 3 * r_num * (qr**2) * (den**3)
        + 3 * (r_num**2) * qr * t_pair_sep
        + (r_num**3) * t_none
    )
    return p_all - p_none


def tri_weights(kind_shape, num, den):
    q = den - num
    if kind_shape == "tri":
        w_all = num**3 + 3 * (num**2) * q
        w_pair = num * (q**2)
        w_none = q**3
    else:
        w_all = num**3
        w_pair = (num**2) * q
        w_none = q**3 + 3 * num * (q**2)
    assert w_all + 3 * w_pair + w_none == den**3
    return (w_all, w_pair, w_none)


def canon_part(comp_map, k):
    seen = {}
    blocks = []
    for i in range(k):
        c = comp_map[i]
        idx = seen.get(c)
        if idx is None:
            seen[c] = len(blocks)
            blocks.append([i])
        else:
            blocks[idx].append(i)
    return tuple(tuple(b) for b in blocks)


def dp_triangles_exact(tri_list, terminals):
    k = len(terminals)
    term_set = set(terminals)
    last_use = {}
    for ti, ((a, b, c), _) in enumerate(tri_list):
        last_use[a] = ti
        last_use[b] = ti
        last_use[c] = ti

    active = []
    dist = {(): 1}
    for ti, ((a, b, c), (w_all, w_pair, w_none)) in enumerate(tri_list):
        new_active = list(active)
        for v in (a, b, c):
            if v not in new_active:
                new_active.append(v)
        keep = [w for w in new_active if (w in term_set) or (last_use[w] > ti)]
        new_pos = {w: idx for idx, w in enumerate(new_active)}
        keep_in_new = [new_pos[w] for w in keep]
        ia, ib, ic = new_pos[a], new_pos[b], new_pos[c]
        n_added = len(new_active) - len(active)

        next_dist = {}
        for st, val in dist.items():
            nxt_id = (max(st) + 1) if st else 0
            base = list(st)
            for _ in range(n_added):
                base.append(nxt_id)
                nxt_id += 1
            ca, cb, cc = base[ia], base[ib], base[ic]

            remap = {}
            c0 = 0
            st0 = []
            for idx in keep_in_new:
                x = base[idx]
                r = remap.get(x)
                if r is None:
                    r = c0
                    remap[x] = r
                    c0 += 1
                st0.append(r)
            t0 = tuple(st0)
            next_dist[t0] = next_dist.get(t0, 0) + val * w_none

            for x1, x2 in ((ca, cb), (cb, cc), (cc, ca)):
                if x1 == x2:
                    next_dist[t0] = next_dist.get(t0, 0) + val * w_pair
                else:
                    remap = {}
                    c0 = 0
                    stm = []
                    for idx in keep_in_new:
                        x = base[idx]
                        if x == x2:
                            x = x1
                        r = remap.get(x)
                        if r is None:
                            r = c0
                            remap[x] = r
                            c0 += 1
                        stm.append(r)
                    tm = tuple(stm)
                    next_dist[tm] = next_dist.get(tm, 0) + val * w_pair

            if ca == cb == cc:
                next_dist[t0] = next_dist.get(t0, 0) + val * w_all
            else:
                remap = {}
                c0 = 0
                stm = []
                for idx in keep_in_new:
                    x = base[idx]
                    if x == cb or x == cc:
                        x = ca
                    r = remap.get(x)
                    if r is None:
                        r = c0
                        remap[x] = r
                        c0 += 1
                    stm.append(r)
                tm = tuple(stm)
                next_dist[tm] = next_dist.get(tm, 0) + val * w_all

        active = keep
        dist = next_dist

    pos = {w: idx for idx, w in enumerate(active)}
    out = {}
    for st, val in dist.items():
        cp = canon_part([st[pos[t]] for t in terminals], k)
        out[cp] = out.get(cp, 0) + val
    return out


def gen_nc_partitions(n):
    res = []
    def bt(i, blocks):
        if i == n:
            res.append(tuple(tuple(b) for b in blocks))
            return
        for idx in range(len(blocks)):
            last = blocks[idx][-1]
            ok = True
            for j, ob in enumerate(blocks):
                if j == idx:
                    continue
                if ob[0] < last and ob[-1] > last:
                    ok = False
                    break
            if ok:
                blocks[idx].append(i)
                bt(i + 1, blocks)
                blocks[idx].pop()
        blocks.append([i])
        bt(i + 1, blocks)
        blocks.pop()
    bt(0, [])
    return res


def permute_part(pt, perm):
    blocks = [tuple(sorted(perm[x] for x in b)) for b in pt]
    blocks.sort(key=lambda b: b[0])
    return tuple(blocks)


def verify_forest_flow(label, b85_data, sup_int, valid_q_edges, n_orb):
    raw = zlib.decompress(base64.b85decode(b85_data.encode("ascii")))
    assert len(raw) % 4 == 0
    n_edges = len(raw) // 4
    edges = [struct.unpack_from("<HH", raw, 4 * i) for i in range(n_edges)]

    # Verify every edge is a valid directed covering edge of the quotient Hasse DAG (no duplicates)
    seen_e = set()
    f_adj = [[] for _ in range(n_orb)]
    deg = [0] * n_orb
    for ei, (u, v) in enumerate(edges):
        assert (u, v) in valid_q_edges, f"{label}: invalid Hasse edge ({u}, {v})"
        assert (u, v) not in seen_e, f"{label}: duplicate edge ({u}, {v})"
        seen_e.add((u, v))
        f_adj[u].append((v, ei, +1))
        f_adj[v].append((u, ei, -1))
        deg[u] += 1
        deg[v] += 1

    # Leaf-to-root exact integer peeling verifies simultaneously:
    # (1) acyclicity (every edge is peeled => pure forest),
    # (2) exact flow conservation at every orbit (rem[v] == 0 everywhere),
    # (3) nonnegativity f_e >= 0 on every directed covering edge!
    rem = list(sup_int)
    q = deque(i for i in range(n_orb) if deg[i] == 1)
    used = set()
    while q:
        u = q.popleft()
        if deg[u] != 1:
            continue
        for v, ei, sgn in f_adj[u]:
            if ei not in used:
                used.add(ei)
                fe = sgn * rem[u]
                assert fe >= 0, f"{label}: negative flow on edge {ei} ({edges[ei]})"
                rem[u] -= sgn * fe
                rem[v] += sgn * fe
                deg[u] -= 1
                deg[v] -= 1
                if deg[v] == 1:
                    q.append(v)
                break

    assert len(used) == n_edges, f"{label}: cycle detected (peeled {len(used)}/{n_edges})"
    assert all(r == 0 for r in rem), f"{label}: nonzero residual after peeling"


def main():
    # 1. Construct 4-hexagon diamond cell and verify exact translational tiling
    hexes = [(0, 0), (1, 0), (0, 1), (1, -1)]
    ups, dns = set(), set()
    for h in hexes:
        u, d = hex_tris(*h)
        ups |= u
        dns |= d
    verify_tiling(ups, dns, (-5, -2), (-1, -2))

    # Boundary vertices in cyclic CCW order (verified zero boundary shortcuts)
    v_cnt = {}
    for t in ups:
        for v in up_tri(*t):
            v_cnt[v] = v_cnt.get(v, 0) + 1
    for t in dns:
        for v in dn_tri(*t):
            v_cnt[v] = v_cnt.get(v, 0) + 1
    bndry_set = {v for v, c in v_cnt.items() if c == 1}
    assert len(bndry_set) == 10
    for t in ups:
        assert sum(1 for v in up_tri(*t) if v in bndry_set) <= 1
    for t in dns:
        assert sum(1 for v in dn_tri(*t) if v in bndry_set) <= 1

    # Exact cyclic CCW order of the 10 boundary vertices (verified via exact planar coords 4*x = 4i+2j+dx)
    bndry = [
        (0, -1, 0),
        (1, -2, 0),
        (2, -3, 2),
        (2, -2, 1),
        (2, -1, 1),
        (2, 0, 0),
        (1, 1, 0),
        (0, 1, 2),
        (-1, 1, 1),
        (-1, 0, 1),
    ]
    # Note: let's verify bndry matches bndry_set exactly!
    assert set(bndry) == bndry_set, f"Boundary mismatch: {set(bndry) ^ bndry_set}"

    # Exact integer DP sweep order (sorted by exact integer 4*x_sum = sum(4i + 2j + (0,2,1)[t]))
    def x4(v):
        i, j, t = v
        return 4 * i + 2 * j + (0, 2, 1)[t]

    all_tris = [("U", t) for t in sorted(ups)] + [("D", t) for t in sorted(dns)]
    all_tris.sort(key=lambda item: sum(x4(v) for v in (up_tri(*item[1]) if item[0] == "U" else dn_tri(*item[1]))))

    # 2. Build NC_10 and reflection quotient (order 2)
    syms = [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [4, 3, 2, 1, 0, 9, 8, 7, 6, 5]]
    nc10 = gen_nc_partitions(10)
    assert len(nc10) == 16796
    orb_id = {}
    orbits = []
    for pt in nc10:
        rep = min(permute_part(pt, perm) for perm in syms)
        oid = orb_id.get(rep)
        if oid is None:
            oid = len(orbits)
            orb_id[rep] = oid
            orbits.append(rep)
        orb_id[pt] = oid
    n_orb = len(orbits)
    assert n_orb == 8524

    valid_q_edges = set()
    for rep in orbits:
        j_orb = orb_id[rep]
        B = len(rep)
        for a in range(B):
            for b in range(a + 1, B):
                mb = tuple(sorted(rep[a] + rep[b]))
                nb = [rep[x] for x in range(B) if x != a and x != b] + [mb]
                nb.sort(key=lambda blk: blk[0])
                cand = tuple(nb)
                if cand in orb_id:
                    valid_q_edges.add((orb_id[cand], j_orb))

    total_mass = D**48

    def to_orb_checked(dist):
        assert sum(dist.values()) == total_mass
        for pt, val in dist.items():
            assert pt in orb_id, f"Non-planar partition {pt}"
            assert dist.get(permute_part(pt, syms[1]), 0) == val, "Symmetry violation!"
        v = [0] * n_orb
        for pt, val in dist.items():
            v[orb_id[pt]] += val
        return v

    # 3. Verify LOWER BOUND: Martini-A(s_lo, r_lo) strictly subcritical AND Martini-A >=_st Kagome(p_lo)
    p_lo, s_lo, r_lo = LB_PARAMS
    assert exact_martini_crit_diff(s_lo, r_lo, D) < 0, "Martini-A LB reference not subcritical!"
    w_klo = tri_weights("tri", p_lo, D)
    w_ulo = tri_weights("tri", s_lo, D)
    w_dlo = tri_weights("star", r_lo, D)
    dk_lo = dp_triangles_exact(
        [((up_tri(*t) if k == "U" else dn_tri(*t)), w_klo) for k, t in all_tris], bndry
    )
    dm_lo = dp_triangles_exact(
        [((up_tri(*t) if k == "U" else dn_tri(*t)), (w_ulo if k == "U" else w_dlo)) for k, t in all_tris], bndry
    )
    vk_lo = to_orb_checked(dk_lo)
    vm_lo = to_orb_checked(dm_lo)
    verify_forest_flow("LB", LB_FOREST_B85, [vm_lo[i] - vk_lo[i] for i in range(n_orb)], valid_q_edges, n_orb)

    # 4. Verify UPPER BOUND: Martini-A(s_hi, r_hi) strictly supercritical AND Kagome(p_hi) >=_st Martini-A
    p_hi, s_hi, r_hi = UB_PARAMS
    assert exact_martini_crit_diff(s_hi, r_hi, D) > 0, "Martini-A UB reference not supercritical!"
    w_khi = tri_weights("tri", p_hi, D)
    w_uhi = tri_weights("tri", s_hi, D)
    w_dhi = tri_weights("star", r_hi, D)
    dk_hi = dp_triangles_exact(
        [((up_tri(*t) if k == "U" else dn_tri(*t)), w_khi) for k, t in all_tris], bndry
    )
    dm_hi = dp_triangles_exact(
        [((up_tri(*t) if k == "U" else dn_tri(*t)), (w_uhi if k == "U" else w_dhi)) for k, t in all_tris], bndry
    )
    vk_hi = to_orb_checked(dk_hi)
    vm_hi = to_orb_checked(dm_hi)
    verify_forest_flow("UB", UB_FOREST_B85, [vk_hi[i] - vm_hi[i] for i in range(n_orb)], valid_q_edges, n_orb)

    lo_frac = Fraction(p_lo, D)
    hi_frac = Fraction(p_hi, D)
    print(json.dumps({"interval": [f"{lo_frac.numerator}/{lo_frac.denominator}", f"{hi_frac.numerator}/{hi_frac.denominator}"]}))


if __name__ == "__main__":
    main()

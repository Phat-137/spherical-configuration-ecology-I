import SphereWork.M342.Canon.Cert
open Sphere.Work.M341.Cert
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def b4_n0 : Box := setCoordL (rootBox 4) 4 (-12582912)
def b4_n1 : Box := setCoordR (rootBox 4) 4 (-12582912)
def b4_n2 : Box := setCoordL b4_n1 1 8388608
def b4_n3 : Box := setCoordR b4_n1 1 8388608
def b4_n4 : Box := setCoordL b4_n2 6 16777216
def b4_n5 : Box := setCoordR b4_n2 6 16777216
def b4_n6 : Box := setCoordL b4_n4 9 (-12582912)
def b4_n7 : Box := setCoordR b4_n4 9 (-12582912)
def b4_n8 : Box := setCoordL b4_n7 4 6291456
def b4_n9 : Box := setCoordR b4_n7 4 6291456
def b4_n10 : Box := setCoordL b4_n8 9 15728640
def b4_n11 : Box := setCoordR b4_n8 9 15728640
def b4_n12 : Box := setCoordL b4_n10 5 20971520
def b4_n13 : Box := setCoordR b4_n10 5 20971520
def b4_n14 : Box := setCoordL b4_n12 10 20971520
def b4_n15 : Box := setCoordR b4_n12 10 20971520
def b4_n16 : Box := setCoordL b4_n14 2 12582912
def b4_n17 : Box := setCoordR b4_n14 2 12582912
def b4_n18 : Box := setCoordL b4_n16 7 25165824
def b4_n19 : Box := setCoordR b4_n16 7 25165824
def b4_n20 : Box := setCoordL b4_n18 9 (-5505024)
def b4_n21 : Box := setCoordR b4_n18 9 (-5505024)
def b4_n22 : Box := setCoordL b4_n21 9 10420224
def b4_n23 : Box := setCoordR b4_n21 9 10420224
def b4_n24 : Box := setCoordL b4_n22 6 8388608
def b4_n25 : Box := setCoordR b4_n22 6 8388608
def b4_n26 : Box := setCoordL b4_n24 4 (-7864320)
def b4_n27 : Box := setCoordR b4_n24 4 (-7864320)
def b4_n28 : Box := setCoordL b4_n27 3 4194304
def b4_n29 : Box := setCoordR b4_n27 3 4194304
def b4_n30 : Box := setCoordL b4_n28 8 4194304
def b4_n31 : Box := setCoordR b4_n28 8 4194304
def b4_n32 : Box := setCoordL b4_n30 9 6438912
def b4_n33 : Box := setCoordR b4_n30 9 6438912
def b4_n34 : Box := setCoordL b4_n32 4 (-4325376)
def b4_n35 : Box := setCoordR b4_n32 4 (-4325376)
def b4_n36 : Box := setCoordL b4_n35 5 15728640
def b4_n37 : Box := setCoordR b4_n35 5 15728640
def b4_n38 : Box := setCoordL b4_n36 10 5242880
def b4_n39 : Box := setCoordR b4_n36 10 5242880
def b4_n40 : Box := setCoordL b4_n39 7 12582912
def b4_n41 : Box := setCoordR b4_n39 7 12582912
def b4_n42 : Box := setCoordL b4_n40 4 3637248
def b4_n43 : Box := setCoordR b4_n40 4 3637248
def b4_n44 : Box := setCoordL b4_n42 1 4194304
def b4_n45 : Box := setCoordR b4_n42 1 4194304
def b4_n46 : Box := setCoordL b4_n44 6 6291456
def b4_n47 : Box := setCoordR b4_n44 6 6291456
def b4_n48 : Box := setCoordL b4_n46 5 3932160
def b4_n49 : Box := setCoordR b4_n46 5 3932160
def b4_n50 : Box := setCoordL b4_n49 10 9175040
def b4_n51 : Box := setCoordR b4_n49 10 9175040
def b4_n52 : Box := setCoordL b4_n51 6 4718592
def b4_n53 : Box := setCoordR b4_n51 6 4718592
def b4_n54 : Box := setCoordL b4_n52 5 6881280
def b4_n55 : Box := setCoordR b4_n52 5 6881280
def b4_n56 : Box := setCoordL b4_n55 10 12124160
def b4_n57 : Box := setCoordR b4_n55 10 12124160
def b4_n58 : Box := setCoordL b4_n57 2 6291456
def b4_n59 : Box := setCoordR b4_n57 2 6291456
def b4_n60 : Box := setCoordL b4_n58 7 6291456
def b4_n61 : Box := setCoordR b4_n58 7 6291456
def b4_n62 : Box := setCoordL b4_n60 5 9093120
def b4_n63 : Box := setCoordR b4_n60 5 9093120
def b4_n64 : Box := setCoordL b4_n63 10 18759680
def b4_n65 : Box := setCoordR b4_n63 10 18759680
def b4_n66 : Box := setCoordL b4_n64 3 2097152
def b4_n67 : Box := setCoordR b4_n64 3 2097152
def b4_n68 : Box := setCoordL b4_n66 8 2097152
def b4_n69 : Box := setCoordR b4_n66 8 2097152
def b4_n70 : Box := setCoordL b4_n68 2 1572864
def b4_n71 : Box := setCoordR b4_n68 2 1572864
def b4_n72 : Box := setCoordL b4_n71 10 17100800
def b4_n73 : Box := setCoordR b4_n71 10 17100800
def b4_n74 : Box := setCoordL b4_n72 7 1572864
def b4_n75 : Box := setCoordR b4_n72 7 1572864
def b4_n76 : Box := setCoordL b4_n75 2 3932160
def b4_n77 : Box := setCoordR b4_n75 2 3932160
def b4_n78 : Box := setCoordL b4_n76 7 5111808
def b4_n79 : Box := setCoordR b4_n76 7 5111808
def b4_n80 : Box := setCoordL b4_n78 7 2457600
def b4_n81 : Box := setCoordR b4_n78 7 2457600
def b4_n82 : Box := setCoordL b4_n81 5 10752000
def b4_n83 : Box := setCoordR b4_n81 5 10752000
def b4_n84 : Box := setCoordL b4_n83 7 4448256
def b4_n85 : Box := setCoordR b4_n83 7 4448256
def b4_n86 : Box := setCoordL b4_n84 10 15856640
def b4_n87 : Box := setCoordR b4_n84 10 15856640
def b4_n88 : Box := setCoordL b4_n86 9 (-2519040)
def b4_n89 : Box := setCoordR b4_n86 9 (-2519040)
def b4_n90 : Box := setCoordL b4_n88 6 3538944
def b4_n91 : Box := setCoordR b4_n88 6 3538944
def b4_n92 : Box := setCoordL b4_n90 6 2654208
def b4_n93 : Box := setCoordR b4_n90 6 2654208
def b4_n94 : Box := setCoordL b4_n92 9 (-4758528)
def b4_n95 : Box := setCoordR b4_n92 9 (-4758528)
def b4_n96 : Box := setCoordL b4_n95 9 (-4198656)
def b4_n97 : Box := setCoordR b4_n95 9 (-4198656)
def b4_n98 : Box := setCoordL b4_n97 8 1572864
def b4_n99 : Box := setCoordR b4_n97 8 1572864
def b4_n100 : Box := setCoordL b4_n98 9 (-3778752)
def b4_n101 : Box := setCoordR b4_n98 9 (-3778752)
def b4_n102 : Box := setCoordL b4_n101 8 1179648
def b4_n103 : Box := setCoordR b4_n101 8 1179648
def b4_n104 : Box := setCoordL b4_n102 2 2162688
def b4_n105 : Box := setCoordR b4_n102 2 2162688
def b4_n106 : Box := setCoordL b4_n105 7 3950592
def b4_n107 : Box := setCoordR b4_n105 7 3950592
def b4_n108 : Box := setCoordL b4_n106 3 1572864
def b4_n109 : Box := setCoordR b4_n106 3 1572864
def b4_n110 : Box := setCoordL b4_n108 4 (-2334720)
def b4_n111 : Box := setCoordR b4_n108 4 (-2334720)
def b4_n112 : Box := setCoordL b4_n110 1 2097152
def b4_n113 : Box := setCoordR b4_n110 1 2097152
def b4_n114 : Box := setCoordL b4_n112 6 1327104
def b4_n115 : Box := setCoordR b4_n112 6 1327104
def b4_n116 : Box := setCoordL b4_n114 5 11996160
def b4_n117 : Box := setCoordR b4_n114 5 11996160
def b4_n118 : Box := setCoordL b4_n117 1 1572864
def b4_n119 : Box := setCoordR b4_n117 1 1572864
def b4_n120 : Box := setCoordL b4_n118 5 14795520
def b4_n121 : Box := setCoordR b4_n118 5 14795520
def b4_n122 : Box := setCoordL b4_n120 10 13057280
def b4_n123 : Box := setCoordR b4_n120 10 13057280
def b4_n124 : Box := setCoordL b4_n123 4 (-3827712)
def b4_n125 : Box := setCoordR b4_n123 4 (-3827712)
def b4_n126 : Box := setCoordL b4_n125 5 14095680
def b4_n127 : Box := setCoordR b4_n125 5 14095680
def b4_n128 : Box := setCoordL b4_n126 10 13757120
def b4_n129 : Box := setCoordR b4_n126 10 13757120
def b4_n130 : Box := setCoordL b4_n129 9 (-3148896)
def b4_n131 : Box := setCoordR b4_n129 9 (-3148896)
def b4_n132 : Box := setCoordL b4_n111 4 (-841728)
def b4_n133 : Box := setCoordR b4_n111 4 (-841728)
def b4_n134 : Box := setCoordL b4_n132 1 3145728
def b4_n135 : Box := setCoordR b4_n132 1 3145728
def b4_n136 : Box := setCoordL b4_n134 6 1990656
def b4_n137 : Box := setCoordR b4_n134 6 1990656
def b4_n138 : Box := setCoordL b4_n136 5 11996160
def b4_n139 : Box := setCoordR b4_n136 5 11996160
def b4_n140 : Box := setCoordL b4_n139 5 14795520
def b4_n141 : Box := setCoordR b4_n139 5 14795520
def b4_n142 : Box := setCoordL b4_n140 3 1179648
def b4_n143 : Box := setCoordR b4_n140 3 1179648
def b4_n144 : Box := setCoordL b4_n142 4 (-1588224)
def b4_n145 : Box := setCoordR b4_n142 4 (-1588224)
def b4_n146 : Box := setCoordL b4_n144 6 1492992
def b4_n147 : Box := setCoordR b4_n144 6 1492992
def b4_n148 : Box := setCoordL b4_n146 9 (-3463824)
def b4_n149 : Box := setCoordR b4_n146 9 (-3463824)
def b4_n150 : Box := setCoordL b4_n149 3 589824
def b4_n151 : Box := setCoordR b4_n149 3 589824
def b4_n152 : Box := setCoordL b4_n150 8 589824
def b4_n153 : Box := setCoordR b4_n150 8 589824
def b4_n154 : Box := setCoordL b4_n152 9 (-3227628)
def b4_n155 : Box := setCoordR b4_n152 9 (-3227628)
def b4_n156 : Box := setCoordL b4_n155 2 3489792
def b4_n157 : Box := setCoordR b4_n155 2 3489792
def b4_n158 : Box := setCoordL b4_n156 4 (-1961472)
def b4_n159 : Box := setCoordR b4_n156 4 (-1961472)
def b4_n160 : Box := setCoordL b4_n158 1 2359296
def b4_n161 : Box := setCoordR b4_n158 1 2359296
def b4_n162 : Box := setCoordL b4_n160 10 13057280
def b4_n163 : Box := setCoordR b4_n160 10 13057280
def b4_n164 : Box := setCoordL b4_n163 1 1769472
def b4_n165 : Box := setCoordR b4_n163 1 1769472
def b4_n166 : Box := setCoordL b4_n164 6 1119744
def b4_n167 : Box := setCoordR b4_n164 6 1119744
def b4_n168 : Box := setCoordL b4_n166 9 (-2873334)
def b4_n169 : Box := setCoordR b4_n166 9 (-2873334)
def b4_n170 : Box := setCoordL b4_n133 1 3145728
def b4_n171 : Box := setCoordR b4_n133 1 3145728
def b4_n172 : Box := setCoordL b4_n170 4 278016
def b4_n173 : Box := setCoordR b4_n170 4 278016
def b4_n174 : Box := setCoordL b4_n172 4 (-561792)
def b4_n175 : Box := setCoordR b4_n172 4 (-561792)
def b4_n176 : Box := setCoordL b4_n173 4 1117824
def b4_n177 : Box := setCoordR b4_n173 4 1117824
def b4_n178 : Box := setCoordL b4_n177 4 1747680
def b4_n179 : Box := setCoordR b4_n177 4 1747680
def b4_n180 : Box := setCoordL b4_n179 3 1179648
def b4_n181 : Box := setCoordR b4_n179 3 1179648
def b4_n182 : Box := setCoordL b4_n180 1 2359296
def b4_n183 : Box := setCoordR b4_n180 1 2359296
def b4_n184 : Box := setCoordL b4_n182 6 1990656
def b4_n185 : Box := setCoordR b4_n182 6 1990656
def b4_n186 : Box := setCoordL b4_n184 8 884736
def b4_n187 : Box := setCoordR b4_n184 8 884736
def b4_n188 : Box := setCoordL b4_n186 4 3164856
def b4_n189 : Box := setCoordR b4_n186 4 3164856
def b4_n190 : Box := setCoordL b4_n188 9 (-3463824)
def b4_n191 : Box := setCoordR b4_n188 9 (-3463824)
def b4_n192 : Box := setCoordL b4_n191 5 11996160
def b4_n193 : Box := setCoordR b4_n191 5 11996160
def b4_n194 : Box := setCoordL b4_n193 5 14795520
def b4_n195 : Box := setCoordR b4_n193 5 14795520
def b4_n196 : Box := setCoordL b4_n194 4 2101974
def b4_n197 : Box := setCoordR b4_n194 4 2101974
def b4_n198 : Box := setCoordL b4_n197 0 2852126
def b4_n199 : Box := setCoordR b4_n197 0 2852126
def b4_n200 : Box := setCoordL b4_n199 10 13057280
def b4_n201 : Box := setCoordR b4_n199 10 13057280
def b4_n202 : Box := setCoordL b4_n201 10 15156800
def b4_n203 : Box := setCoordR b4_n201 10 15156800
def b4_n204 : Box := setCoordL b4_n202 3 884736
def b4_n205 : Box := setCoordR b4_n202 3 884736
def b4_n206 : Box := setCoordL b4_n204 2 2605056
def b4_n207 : Box := setCoordR b4_n204 2 2605056
def b4_n208 : Box := setCoordL b4_n207 5 12696000
def b4_n209 : Box := setCoordR b4_n207 5 12696000
def b4_n210 : Box := setCoordL b4_n209 8 663552
def b4_n211 : Box := setCoordR b4_n209 8 663552
def b4_n212 : Box := setCoordL b4_n210 6 1492992
def b4_n213 : Box := setCoordR b4_n210 6 1492992
def b4_n214 : Box := setCoordL b4_n212 1 1769472
def b4_n215 : Box := setCoordR b4_n212 1 1769472
def b4_n216 : Box := setCoordL b4_n214 1 1327104
def b4_n217 : Box := setCoordR b4_n214 1 1327104
def b4_n218 : Box := setCoordL b4_n216 0 3103785
def b4_n219 : Box := setCoordR b4_n216 0 3103785
def b4_n220 : Box := setCoordL b4_n89 9 4199424
def b4_n221 : Box := setCoordR b4_n89 9 4199424
def b4_n222 : Box := setCoordL b4_n220 4 (-2334720)
def b4_n223 : Box := setCoordR b4_n220 4 (-2334720)
def b4_n224 : Box := setCoordL b4_n222 1 2097152
def b4_n225 : Box := setCoordR b4_n222 1 2097152
def b4_n226 : Box := setCoordL b4_n224 3 1048576
def b4_n227 : Box := setCoordR b4_n224 3 1048576
def b4_n228 : Box := setCoordL b4_n226 4 (-3827712)
def b4_n229 : Box := setCoordR b4_n226 4 (-3827712)
def b4_n230 : Box := setCoordL b4_n229 4 (-3454464)
def b4_n231 : Box := setCoordR b4_n229 4 (-3454464)
def b4_n232 : Box := setCoordL b4_n231 9 (-839424)
def b4_n233 : Box := setCoordR b4_n231 9 (-839424)
def b4_n234 : Box := setCoordL b4_n232 6 3538944
def b4_n235 : Box := setCoordR b4_n232 6 3538944
def b4_n236 : Box := setCoordL b4_n234 5 11996160
def b4_n237 : Box := setCoordR b4_n234 5 11996160
def b4_n238 : Box := setCoordL b4_n237 5 14795520
def b4_n239 : Box := setCoordR b4_n237 5 14795520
def b4_n240 : Box := setCoordL b4_n238 8 1048576
def b4_n241 : Box := setCoordR b4_n238 8 1048576
def b4_n242 : Box := setCoordL b4_n240 9 (-1259328)
def b4_n243 : Box := setCoordR b4_n240 9 (-1259328)
def b4_n244 : Box := setCoordL b4_n242 6 2654208
def b4_n245 : Box := setCoordR b4_n242 6 2654208
def b4_n246 : Box := setCoordL b4_n244 1 1572864
def b4_n247 : Box := setCoordR b4_n244 1 1572864
def b4_n248 : Box := setCoordL b4_n246 5 14095680
def b4_n249 : Box := setCoordR b4_n246 5 14095680
def b4_n250 : Box := setCoordL b4_n248 9 (-2204112)
def b4_n251 : Box := setCoordR b4_n248 9 (-2204112)
def b4_n252 : Box := setCoordL b4_n251 9 (-1967916)
def b4_n253 : Box := setCoordR b4_n251 9 (-1967916)
def b4_n254 : Box := setCoordL b4_n233 6 1179648
def b4_n255 : Box := setCoordR b4_n233 6 1179648
def b4_n256 : Box := setCoordL b4_n254 9 420288
def b4_n257 : Box := setCoordR b4_n254 9 420288
def b4_n258 : Box := setCoordL b4_n257 9 1365072
def b4_n259 : Box := setCoordR b4_n257 9 1365072
def b4_n260 : Box := setCoordL b4_n259 8 1048576
def b4_n261 : Box := setCoordR b4_n259 8 1048576
def b4_n262 : Box := setCoordL b4_n260 8 786432
def b4_n263 : Box := setCoordR b4_n260 8 786432
def b4_n264 : Box := setCoordL b4_n262 2 2162688
def b4_n265 : Box := setCoordR b4_n262 2 2162688
def b4_n266 : Box := setCoordL b4_n265 2 3489792
def b4_n267 : Box := setCoordR b4_n265 2 3489792
def b4_n268 : Box := setCoordL b4_n266 5 11996160
def b4_n269 : Box := setCoordR b4_n266 5 11996160
def b4_n270 : Box := setCoordL b4_n269 9 3490836
def b4_n271 : Box := setCoordR b4_n269 9 3490836
def b4_n272 : Box := setCoordL b4_n270 5 14795520
def b4_n273 : Box := setCoordR b4_n270 5 14795520
def b4_n274 : Box := setCoordL b4_n272 3 786432
def b4_n275 : Box := setCoordR b4_n272 3 786432
def b4_n276 : Box := setCoordL b4_n274 0 2852126
def b4_n277 : Box := setCoordR b4_n274 0 2852126
def b4_n278 : Box := setCoordL b4_n277 1 1572864
def b4_n279 : Box := setCoordR b4_n277 1 1572864
def b4_n280 : Box := setCoordL b4_n278 10 13057280
def b4_n281 : Box := setCoordR b4_n278 10 13057280
def b4_n282 : Box := setCoordL b4_n281 4 (-3174528)
def b4_n283 : Box := setCoordR b4_n281 4 (-3174528)
def b4_n284 : Box := setCoordL b4_n283 0 2977955
def b4_n285 : Box := setCoordR b4_n283 0 2977955
def b4_n286 : Box := setCoordL b4_n285 1 1179648
def b4_n287 : Box := setCoordR b4_n285 1 1179648
def b4_n288 : Box := setCoordL b4_n286 2 2826240
def b4_n289 : Box := setCoordR b4_n286 2 2826240
def b4_n290 : Box := setCoordL b4_n255 6 3833856
def b4_n291 : Box := setCoordR b4_n255 6 3833856
def b4_n292 : Box := setCoordL b4_n290 2 2162688
def b4_n293 : Box := setCoordR b4_n290 2 2162688
def b4_n294 : Box := setCoordL b4_n293 2 3489792
def b4_n295 : Box := setCoordR b4_n293 2 3489792
def b4_n296 : Box := setCoordL b4_n294 9 2939712
def b4_n297 : Box := setCoordR b4_n294 9 2939712
def b4_n298 : Box := setCoordL b4_n296 0 2852126
def b4_n299 : Box := setCoordR b4_n296 0 2852126
def b4_n300 : Box := setCoordL b4_n299 5 11996160
def b4_n301 : Box := setCoordR b4_n299 5 11996160
def b4_n302 : Box := setCoordL b4_n301 9 105360
def b4_n303 : Box := setCoordR b4_n301 9 105360
def b4_n304 : Box := setCoordL b4_n303 5 14795520
def b4_n305 : Box := setCoordR b4_n303 5 14795520
def b4_n306 : Box := setCoordL b4_n304 10 13057280
def b4_n307 : Box := setCoordR b4_n304 10 13057280
def b4_n308 : Box := setCoordL b4_n307 8 1572864
def b4_n309 : Box := setCoordR b4_n307 8 1572864
def b4_n310 : Box := setCoordL b4_n308 9 813948
def b4_n311 : Box := setCoordR b4_n308 9 813948
def b4_n312 : Box := setCoordL b4_n311 9 1345389
def b4_n313 : Box := setCoordR b4_n311 9 1345389
def b4_n314 : Box := setCoordL b4_n313 7 3950592
def b4_n315 : Box := setCoordR b4_n313 7 3950592
def b4_n316 : Box := setCoordL b4_n314 7 2830848
def b4_n317 : Box := setCoordR b4_n314 7 2830848
def b4_n318 : Box := setCoordL b4_n317 0 2977955
def b4_n319 : Box := setCoordR b4_n317 0 2977955
def b4_n320 : Box := setCoordL b4_n319 2 2494464
def b4_n321 : Box := setCoordR b4_n319 2 2494464
def b4_n322 : Box := setCoordL b4_n321 1 1572864
def b4_n323 : Box := setCoordR b4_n321 1 1572864
def b4_n324 : Box := setCoordL b4_n322 6 3170304
def b4_n325 : Box := setCoordR b4_n322 6 3170304
def b4_n326 : Box := setCoordL b4_n324 6 2672640
def b4_n327 : Box := setCoordR b4_n324 6 2672640
def b4_n328 : Box := setCoordL b4_n326 0 3166699
def b4_n329 : Box := setCoordR b4_n326 0 3166699
def b4_n330 : Box := setCoordL b4_n223 9 (-839424)
def b4_n331 : Box := setCoordR b4_n223 9 (-839424)
def b4_n332 : Box := setCoordL b4_n330 2 2162688
def b4_n333 : Box := setCoordR b4_n330 2 2162688
def b4_n334 : Box := setCoordL b4_n333 7 3950592
def b4_n335 : Box := setCoordR b4_n333 7 3950592
def b4_n336 : Box := setCoordL b4_n334 4 (-841728)
def b4_n337 : Box := setCoordR b4_n334 4 (-841728)
def b4_n338 : Box := setCoordL b4_n336 3 1572864
def b4_n339 : Box := setCoordR b4_n336 3 1572864
def b4_n340 : Box := setCoordL b4_n338 5 11996160
def b4_n341 : Box := setCoordR b4_n338 5 11996160
def b4_n342 : Box := setCoordL b4_n341 5 14795520
def b4_n343 : Box := setCoordR b4_n341 5 14795520
def b4_n344 : Box := setCoordL b4_n342 8 1572864
def b4_n345 : Box := setCoordR b4_n342 8 1572864
def b4_n346 : Box := setCoordL b4_n344 3 1179648
def b4_n347 : Box := setCoordR b4_n344 3 1179648
def b4_n348 : Box := setCoordL b4_n346 8 1179648
def b4_n349 : Box := setCoordR b4_n346 8 1179648
def b4_n350 : Box := setCoordL b4_n348 2 3489792
def b4_n351 : Box := setCoordR b4_n348 2 3489792
def b4_n352 : Box := setCoordL b4_n350 6 3538944
def b4_n353 : Box := setCoordR b4_n350 6 3538944
def b4_n354 : Box := setCoordL b4_n352 1 1048576
def b4_n355 : Box := setCoordR b4_n352 1 1048576
def b4_n356 : Box := setCoordL b4_n354 3 589824
def b4_n357 : Box := setCoordR b4_n354 3 589824
def b4_n358 : Box := setCoordL b4_n356 6 884736
def b4_n359 : Box := setCoordR b4_n356 6 884736
def b4_n360 : Box := setCoordL b4_n358 0 3019899
def b4_n361 : Box := setCoordR b4_n358 0 3019899
def b4_n362 : Box := setCoordL b4_n359 0 3187671
def b4_n363 : Box := setCoordR b4_n359 0 3187671
def b4_n364 : Box := setCoordL b4_n362 6 2875392
def b4_n365 : Box := setCoordR b4_n362 6 2875392
def b4_n366 : Box := setCoordL b4_n364 8 884736
def b4_n367 : Box := setCoordR b4_n364 8 884736
def b4_n368 : Box := setCoordL b4_n366 5 14095680
def b4_n369 : Box := setCoordR b4_n366 5 14095680
def b4_n370 : Box := setCoordL b4_n368 10 13057280
def b4_n371 : Box := setCoordR b4_n368 10 13057280
def b4_n372 : Box := setCoordL b4_n371 6 2377728
def b4_n373 : Box := setCoordR b4_n371 6 2377728
def b4_n374 : Box := setCoordL b4_n372 0 2936012
def b4_n375 : Box := setCoordR b4_n372 0 2936012
def b4_n376 : Box := setCoordL b4_n355 1 3407872
def b4_n377 : Box := setCoordR b4_n355 1 3407872
def b4_n378 : Box := setCoordL b4_n376 8 884736
def b4_n379 : Box := setCoordR b4_n376 8 884736
def b4_n380 : Box := setCoordL b4_n378 3 884736
def b4_n381 : Box := setCoordR b4_n378 3 884736
def b4_n382 : Box := setCoordL b4_n380 6 884736
def b4_n383 : Box := setCoordR b4_n380 6 884736
def b4_n384 : Box := setCoordL b4_n382 8 663552
def b4_n385 : Box := setCoordR b4_n382 8 663552
def b4_n386 : Box := setCoordL b4_n384 0 3187671
def b4_n387 : Box := setCoordR b4_n384 0 3187671
def b4_n388 : Box := setCoordL b4_n386 0 2936012
def b4_n389 : Box := setCoordR b4_n386 0 2936012
def b4_n390 : Box := setCoordL b4_n383 6 1548288
def b4_n391 : Box := setCoordR b4_n383 6 1548288
def b4_n392 : Box := setCoordL b4_n390 0 3187671
def b4_n393 : Box := setCoordR b4_n390 0 3187671
def b4_n394 : Box := setCoordL b4_n392 0 2936012
def b4_n395 : Box := setCoordR b4_n392 0 2936012
def b4_n396 : Box := setCoordL b4_n391 10 13057280
def b4_n397 : Box := setCoordR b4_n391 10 13057280
def b4_n398 : Box := setCoordL b4_n397 10 15156800
def b4_n399 : Box := setCoordR b4_n397 10 15156800
def b4_n400 : Box := setCoordL b4_n398 3 663552
def b4_n401 : Box := setCoordR b4_n398 3 663552
def b4_n402 : Box := setCoordL b4_n400 0 2852126
def b4_n403 : Box := setCoordR b4_n400 0 2852126
def b4_n404 : Box := setCoordL b4_n403 1 2818048
def b4_n405 : Box := setCoordR b4_n403 1 2818048
def b4_n406 : Box := setCoordL b4_n404 6 3041280
def b4_n407 : Box := setCoordR b4_n404 6 3041280
def b4_n408 : Box := setCoordL b4_n406 0 3103785
def b4_n409 : Box := setCoordR b4_n406 0 3103785
def b4_n410 : Box := setCoordL b4_n337 6 1179648
def b4_n411 : Box := setCoordR b4_n337 6 1179648
def b4_n412 : Box := setCoordL b4_n410 8 1048576
def b4_n413 : Box := setCoordR b4_n410 8 1048576
def b4_n414 : Box := setCoordL b4_n412 8 786432
def b4_n415 : Box := setCoordR b4_n412 8 786432
def b4_n416 : Box := setCoordL b4_n414 1 3145728
def b4_n417 : Box := setCoordR b4_n414 1 3145728
def b4_n418 : Box := setCoordL b4_n416 5 11996160
def b4_n419 : Box := setCoordR b4_n416 5 11996160
def b4_n420 : Box := setCoordL b4_n419 5 14795520
def b4_n421 : Box := setCoordR b4_n419 5 14795520
def b4_n422 : Box := setCoordL b4_n420 3 1572864
def b4_n423 : Box := setCoordR b4_n420 3 1572864
def b4_n424 : Box := setCoordL b4_n422 4 278016
def b4_n425 : Box := setCoordR b4_n422 4 278016
def b4_n426 : Box := setCoordL b4_n424 2 3489792
def b4_n427 : Box := setCoordR b4_n424 2 3489792
def b4_n428 : Box := setCoordL b4_n426 1 786432
def b4_n429 : Box := setCoordR b4_n426 1 786432
def b4_n430 : Box := setCoordL b4_n428 0 3019899
def b4_n431 : Box := setCoordR b4_n428 0 3019899
def b4_n432 : Box := setCoordL b4_n429 0 2852126
def b4_n433 : Box := setCoordR b4_n429 0 2852126
def b4_n434 : Box := setCoordL b4_n433 1 2555904
def b4_n435 : Box := setCoordR b4_n433 1 2555904
def b4_n436 : Box := setCoordL b4_n434 0 3103785
def b4_n437 : Box := setCoordR b4_n434 0 3103785
def b4_n438 : Box := setCoordL b4_n425 1 786432
def b4_n439 : Box := setCoordR b4_n425 1 786432
def b4_n440 : Box := setCoordL b4_n438 10 13057280
def b4_n441 : Box := setCoordR b4_n438 10 13057280
def b4_n442 : Box := setCoordL b4_n441 0 3019899
def b4_n443 : Box := setCoordR b4_n441 0 3019899
def b4_n444 : Box := setCoordL b4_n439 4 2797440
def b4_n445 : Box := setCoordR b4_n439 4 2797440
def b4_n446 : Box := setCoordL b4_n444 0 3187671
def b4_n447 : Box := setCoordR b4_n444 0 3187671
def b4_n448 : Box := setCoordL b4_n446 2 3489792
def b4_n449 : Box := setCoordR b4_n446 2 3489792
def b4_n450 : Box := setCoordL b4_n448 10 14923520
def b4_n451 : Box := setCoordR b4_n448 10 14923520
def b4_n452 : Box := setCoordL b4_n450 1 2555904
def b4_n453 : Box := setCoordR b4_n450 1 2555904
def b4_n454 : Box := setCoordL b4_n452 1 2113536
def b4_n455 : Box := setCoordR b4_n452 1 2113536
def b4_n456 : Box := setCoordL b4_n454 0 2936012
def b4_n457 : Box := setCoordR b4_n454 0 2936012
def b4_n458 : Box := setCoordL b4_n411 6 3833856
def b4_n459 : Box := setCoordR b4_n411 6 3833856
def b4_n460 : Box := setCoordL b4_n458 3 1572864
def b4_n461 : Box := setCoordR b4_n458 3 1572864
def b4_n462 : Box := setCoordL b4_n460 1 3145728
def b4_n463 : Box := setCoordR b4_n460 1 3145728
def b4_n464 : Box := setCoordL b4_n462 4 278016
def b4_n465 : Box := setCoordR b4_n462 4 278016
def b4_n466 : Box := setCoordL b4_n464 5 11996160
def b4_n467 : Box := setCoordR b4_n464 5 11996160
def b4_n468 : Box := setCoordL b4_n467 5 14795520
def b4_n469 : Box := setCoordR b4_n467 5 14795520
def b4_n470 : Box := setCoordL b4_n468 8 1572864
def b4_n471 : Box := setCoordR b4_n468 8 1572864
def b4_n472 : Box := setCoordL b4_n470 9 (-2099136)
def b4_n473 : Box := setCoordR b4_n470 9 (-2099136)
def b4_n474 : Box := setCoordL b4_n473 3 1179648
def b4_n475 : Box := setCoordR b4_n473 3 1179648
def b4_n476 : Box := setCoordL b4_n474 8 1179648
def b4_n477 : Box := setCoordR b4_n474 8 1179648
def b4_n478 : Box := setCoordL b4_n476 9 (-1784208)
def b4_n479 : Box := setCoordR b4_n476 9 (-1784208)
def b4_n480 : Box := setCoordL b4_n479 3 884736
def b4_n481 : Box := setCoordR b4_n479 3 884736
def b4_n482 : Box := setCoordL b4_n480 4 (-1920)
def b4_n483 : Box := setCoordR b4_n480 4 (-1920)
def b4_n484 : Box := setCoordL b4_n482 8 884736
def b4_n485 : Box := setCoordR b4_n482 8 884736
def b4_n486 : Box := setCoordL b4_n484 9 (-1548012)
def b4_n487 : Box := setCoordR b4_n484 9 (-1548012)
def b4_n488 : Box := setCoordL b4_n487 5 12696000
def b4_n489 : Box := setCoordR b4_n487 5 12696000
def b4_n490 : Box := setCoordL b4_n489 3 663552
def b4_n491 : Box := setCoordR b4_n489 3 663552
def b4_n492 : Box := setCoordL b4_n490 4 (-421824)
def b4_n493 : Box := setCoordR b4_n490 4 (-421824)
def b4_n494 : Box := setCoordL b4_n492 8 663552
def b4_n495 : Box := setCoordR b4_n492 8 663552
def b4_n496 : Box := setCoordL b4_n494 2 3489792
def b4_n497 : Box := setCoordR b4_n494 2 3489792
def b4_n498 : Box := setCoordL b4_n496 9 (-1370865)
def b4_n499 : Box := setCoordR b4_n496 9 (-1370865)
def b4_n500 : Box := setCoordL b4_n499 3 331776
def b4_n501 : Box := setCoordR b4_n499 3 331776
def b4_n502 : Box := setCoordL b4_n500 8 497664
def b4_n503 : Box := setCoordR b4_n500 8 497664
def b4_n504 : Box := setCoordL b4_n502 2 2494464
def b4_n505 : Box := setCoordR b4_n502 2 2494464
def b4_n506 : Box := setCoordL b4_n505 9 (-1238005)
def b4_n507 : Box := setCoordR b4_n505 9 (-1238005)
def b4_n508 : Box := setCoordL b4_n507 8 373248
def b4_n509 : Box := setCoordR b4_n507 8 373248
def b4_n510 : Box := setCoordL b4_n508 4 (-526800)
def b4_n511 : Box := setCoordR b4_n508 4 (-526800)
def b4_n512 : Box := setCoordL b4_n510 9 (-1138360)
def b4_n513 : Box := setCoordR b4_n510 9 (-1138360)
def b4_n514 : Box := setCoordL b4_n513 1 2359296
def b4_n515 : Box := setCoordR b4_n513 1 2359296
def b4_n516 : Box := setCoordL b4_n514 6 3170304
def b4_n517 : Box := setCoordR b4_n514 6 3170304
def b4_n518 : Box := setCoordL b4_n516 1 1769472
def b4_n519 : Box := setCoordR b4_n516 1 1769472
def b4_n520 : Box := setCoordL b4_n518 10 13057280
def b4_n521 : Box := setCoordR b4_n518 10 13057280
def b4_n522 : Box := setCoordL b4_n521 10 15156800
def b4_n523 : Box := setCoordR b4_n521 10 15156800
def b4_n524 : Box := setCoordL b4_n522 9 (-988892)
def b4_n525 : Box := setCoordR b4_n522 9 (-988892)
def b4_n526 : Box := setCoordL b4_n465 1 786432
def b4_n527 : Box := setCoordR b4_n465 1 786432
def b4_n528 : Box := setCoordL b4_n526 5 11996160
def b4_n529 : Box := setCoordR b4_n526 5 11996160
def b4_n530 : Box := setCoordL b4_n529 5 14795520
def b4_n531 : Box := setCoordR b4_n529 5 14795520
def b4_n532 : Box := setCoordL b4_n530 8 1572864
def b4_n533 : Box := setCoordR b4_n530 8 1572864
def b4_n534 : Box := setCoordL b4_n532 3 786432
def b4_n535 : Box := setCoordR b4_n532 3 786432
def b4_n536 : Box := setCoordL b4_n534 3 589824
def b4_n537 : Box := setCoordR b4_n534 3 589824
def b4_n538 : Box := setCoordL b4_n536 2 3489792
def b4_n539 : Box := setCoordR b4_n536 2 3489792
def b4_n540 : Box := setCoordL b4_n538 3 442368
def b4_n541 : Box := setCoordR b4_n538 3 442368
def b4_n542 : Box := setCoordL b4_n540 0 2852126
def b4_n543 : Box := setCoordR b4_n540 0 2852126
def b4_n544 : Box := setCoordL b4_n543 6 3170304
def b4_n545 : Box := setCoordR b4_n543 6 3170304
def b4_n546 : Box := setCoordL b4_n544 6 1677312
def b4_n547 : Box := setCoordR b4_n544 6 1677312
def b4_n548 : Box := setCoordL b4_n547 0 3103785
def b4_n549 : Box := setCoordR b4_n547 0 3103785
def b4_n550 : Box := setCoordL b4_n527 5 11996160
def b4_n551 : Box := setCoordR b4_n527 5 11996160
def b4_n552 : Box := setCoordL b4_n551 5 14795520
def b4_n553 : Box := setCoordR b4_n551 5 14795520
def b4_n554 : Box := setCoordL b4_n552 4 1117824
def b4_n555 : Box := setCoordR b4_n552 4 1117824
def b4_n556 : Box := setCoordL b4_n554 8 1048576
def b4_n557 : Box := setCoordR b4_n554 8 1048576
def b4_n558 : Box := setCoordL b4_n556 9 (-2099136)
def b4_n559 : Box := setCoordR b4_n556 9 (-2099136)
def b4_n560 : Box := setCoordL b4_n559 2 3489792
def b4_n561 : Box := setCoordR b4_n559 2 3489792
def b4_n562 : Box := setCoordL b4_n560 9 (-1784208)
def b4_n563 : Box := setCoordR b4_n560 9 (-1784208)
def b4_n564 : Box := setCoordL b4_n563 9 (-1548012)
def b4_n565 : Box := setCoordR b4_n563 9 (-1548012)
def b4_n566 : Box := setCoordL b4_n565 2 2494464
def b4_n567 : Box := setCoordR b4_n565 2 2494464
def b4_n568 : Box := setCoordL b4_n567 4 487968
def b4_n569 : Box := setCoordR b4_n567 4 487968
def b4_n570 : Box := setCoordL b4_n569 0 2852126
def b4_n571 : Box := setCoordR b4_n569 0 2852126
def b4_n572 : Box := setCoordL b4_n571 10 13057280
def b4_n573 : Box := setCoordR b4_n571 10 13057280
def b4_n574 : Box := setCoordL b4_n573 5 12696000
def b4_n575 : Box := setCoordR b4_n573 5 12696000
def b4_n576 : Box := setCoordL b4_n575 6 3170304
def b4_n577 : Box := setCoordR b4_n575 6 3170304
def b4_n578 : Box := setCoordL b4_n576 8 786432
def b4_n579 : Box := setCoordR b4_n576 8 786432
def b4_n580 : Box := setCoordL b4_n578 9 (-1370865)
def b4_n581 : Box := setCoordR b4_n578 9 (-1370865)
def b4_n582 : Box := setCoordL b4_n581 7 2830848
def b4_n583 : Box := setCoordR b4_n581 7 2830848
def b4_n584 : Box := setCoordL b4_n583 4 645432
def b4_n585 : Box := setCoordR b4_n583 4 645432
def b4_n586 : Box := setCoordL b4_n585 9 (-1238005)
def b4_n587 : Box := setCoordR b4_n585 9 (-1238005)
def b4_n588 : Box := setCoordL b4_n587 7 3670656
def b4_n589 : Box := setCoordR b4_n587 7 3670656
def b4_n590 : Box := setCoordL b4_n588 1 1376256
def b4_n591 : Box := setCoordR b4_n588 1 1376256
def b4_n592 : Box := setCoordL b4_n591 0 3103785
def b4_n593 : Box := setCoordR b4_n591 0 3103785
def b4_n594 : Box := setCoordL b4_n555 4 3007392
def b4_n595 : Box := setCoordR b4_n555 4 3007392
def b4_n596 : Box := setCoordL b4_n594 6 1843200
def b4_n597 : Box := setCoordR b4_n594 6 1843200
def b4_n598 : Box := setCoordL b4_n596 8 1048576
def b4_n599 : Box := setCoordR b4_n596 8 1048576
def b4_n600 : Box := setCoordL b4_n598 0 3187671
def b4_n601 : Box := setCoordR b4_n598 0 3187671
def b4_n602 : Box := setCoordL b4_n600 1 2555904
def b4_n603 : Box := setCoordR b4_n600 1 2555904
def b4_n604 : Box := setCoordL b4_n602 0 2936012
def b4_n605 : Box := setCoordR b4_n602 0 2936012
def b4_n606 : Box := setCoordL b4_n597 0 2852126
def b4_n607 : Box := setCoordR b4_n597 0 2852126
def b4_n608 : Box := setCoordL b4_n607 10 13057280
def b4_n609 : Box := setCoordR b4_n607 10 13057280
def b4_n610 : Box := setCoordL b4_n609 1 2555904
def b4_n611 : Box := setCoordR b4_n609 1 2555904
def b4_n612 : Box := setCoordL b4_n610 6 3336192
def b4_n613 : Box := setCoordR b4_n610 6 3336192
def b4_n614 : Box := setCoordL b4_n612 3 1179648
def b4_n615 : Box := setCoordR b4_n612 3 1179648
def b4_n616 : Box := setCoordL b4_n614 2 2605056
def b4_n617 : Box := setCoordR b4_n614 2 2605056
def b4_n618 : Box := setCoordL b4_n617 5 12696000
def b4_n619 : Box := setCoordR b4_n617 5 12696000
def b4_n620 : Box := setCoordL b4_n619 0 3103785
def b4_n621 : Box := setCoordR b4_n619 0 3103785
def b4_n622 : Box := setCoordL b4_n331 4 (-841728)
def b4_n623 : Box := setCoordR b4_n331 4 (-841728)
def b4_n624 : Box := setCoordL b4_n622 6 1179648
def b4_n625 : Box := setCoordR b4_n622 6 1179648
def b4_n626 : Box := setCoordL b4_n624 8 1048576
def b4_n627 : Box := setCoordR b4_n624 8 1048576
def b4_n628 : Box := setCoordL b4_n626 8 786432
def b4_n629 : Box := setCoordR b4_n626 8 786432
def b4_n630 : Box := setCoordL b4_n628 2 2162688
def b4_n631 : Box := setCoordR b4_n628 2 2162688
def b4_n632 : Box := setCoordL b4_n631 2 3489792
def b4_n633 : Box := setCoordR b4_n631 2 3489792
def b4_n634 : Box := setCoordL b4_n632 1 3145728
def b4_n635 : Box := setCoordR b4_n632 1 3145728
def b4_n636 : Box := setCoordL b4_n634 3 1572864
def b4_n637 : Box := setCoordR b4_n634 3 1572864
def b4_n638 : Box := setCoordL b4_n636 7 3950592
def b4_n639 : Box := setCoordR b4_n636 7 3950592
def b4_n640 : Box := setCoordL b4_n638 9 420288
def b4_n641 : Box := setCoordR b4_n638 9 420288
def b4_n642 : Box := setCoordL b4_n640 5 11996160
def b4_n643 : Box := setCoordR b4_n640 5 11996160
def b4_n644 : Box := setCoordL b4_n643 5 14795520
def b4_n645 : Box := setCoordR b4_n643 5 14795520
def b4_n646 : Box := setCoordL b4_n644 3 786432
def b4_n647 : Box := setCoordR b4_n644 3 786432
def b4_n648 : Box := setCoordL b4_n646 4 (-1961472)
def b4_n649 : Box := setCoordR b4_n646 4 (-1961472)
def b4_n650 : Box := setCoordL b4_n649 5 12696000
def b4_n651 : Box := setCoordR b4_n649 5 12696000
def b4_n652 : Box := setCoordL b4_n651 3 589824
def b4_n653 : Box := setCoordR b4_n651 3 589824
def b4_n654 : Box := setCoordL b4_n652 8 589824
def b4_n655 : Box := setCoordR b4_n652 8 589824
def b4_n656 : Box := setCoordL b4_n654 3 442368
def b4_n657 : Box := setCoordR b4_n654 3 442368
def b4_n658 : Box := setCoordL b4_n656 2 2494464
def b4_n659 : Box := setCoordR b4_n656 2 2494464
def b4_n660 : Box := setCoordL b4_n659 10 14923520
def b4_n661 : Box := setCoordR b4_n659 10 14923520
def b4_n662 : Box := setCoordL b4_n660 1 2359296
def b4_n663 : Box := setCoordR b4_n660 1 2359296
def b4_n664 : Box := setCoordL b4_n662 1 589824
def b4_n665 : Box := setCoordR b4_n662 1 589824
def b4_n666 : Box := setCoordL b4_n665 0 3019899
def b4_n667 : Box := setCoordR b4_n665 0 3019899
def b4_n668 : Box := setCoordL b4_n641 9 1365072
def b4_n669 : Box := setCoordR b4_n641 9 1365072
def b4_n670 : Box := setCoordL b4_n668 5 11996160
def b4_n671 : Box := setCoordR b4_n668 5 11996160
def b4_n672 : Box := setCoordL b4_n671 5 14795520
def b4_n673 : Box := setCoordR b4_n671 5 14795520
def b4_n674 : Box := setCoordL b4_n672 3 1179648
def b4_n675 : Box := setCoordR b4_n672 3 1179648
def b4_n676 : Box := setCoordL b4_n674 4 (-1961472)
def b4_n677 : Box := setCoordR b4_n674 4 (-1961472)
def b4_n678 : Box := setCoordL b4_n677 3 884736
def b4_n679 : Box := setCoordR b4_n677 3 884736
def b4_n680 : Box := setCoordL b4_n678 2 2494464
def b4_n681 : Box := setCoordR b4_n678 2 2494464
def b4_n682 : Box := setCoordL b4_n681 7 3577344
def b4_n683 : Box := setCoordR b4_n681 7 3577344
def b4_n684 : Box := setCoordL b4_n682 0 3187671
def b4_n685 : Box := setCoordR b4_n682 0 3187671
def b4_n686 : Box := setCoordL b4_n684 1 2359296
def b4_n687 : Box := setCoordR b4_n684 1 2359296
def b4_n688 : Box := setCoordL b4_n686 1 589824
def b4_n689 : Box := setCoordR b4_n686 1 589824
def b4_n690 : Box := setCoordL b4_n689 0 2936012
def b4_n691 : Box := setCoordR b4_n689 0 2936012
def b4_n692 : Box := setCoordL b4_n669 5 11996160
def b4_n693 : Box := setCoordR b4_n669 5 11996160
def b4_n694 : Box := setCoordL b4_n693 9 3490836
def b4_n695 : Box := setCoordR b4_n693 9 3490836
def b4_n696 : Box := setCoordL b4_n694 5 14795520
def b4_n697 : Box := setCoordR b4_n694 5 14795520
def b4_n698 : Box := setCoordL b4_n696 1 786432
def b4_n699 : Box := setCoordR b4_n696 1 786432
def b4_n700 : Box := setCoordL b4_n698 10 13057280
def b4_n701 : Box := setCoordR b4_n698 10 13057280
def b4_n702 : Box := setCoordL b4_n701 0 3019899
def b4_n703 : Box := setCoordR b4_n701 0 3019899
def b4_n704 : Box := setCoordL b4_n699 0 3187671
def b4_n705 : Box := setCoordR b4_n699 0 3187671
def b4_n706 : Box := setCoordL b4_n704 10 14923520
def b4_n707 : Box := setCoordR b4_n704 10 14923520
def b4_n708 : Box := setCoordL b4_n706 10 12824000
def b4_n709 : Box := setCoordR b4_n706 10 12824000
def b4_n710 : Box := setCoordL b4_n709 0 2810183
def b4_n711 : Box := setCoordR b4_n709 0 2810183
def b4_n712 : Box := setCoordL b4_n711 1 1376256
def b4_n713 : Box := setCoordR b4_n711 1 1376256
def b4_n714 : Box := setCoordL b4_n713 1 2260992
def b4_n715 : Box := setCoordR b4_n713 1 2260992
def b4_n716 : Box := setCoordL b4_n625 6 3833856
def b4_n717 : Box := setCoordR b4_n625 6 3833856
def b4_n718 : Box := setCoordL b4_n716 3 1572864
def b4_n719 : Box := setCoordR b4_n716 3 1572864
def b4_n720 : Box := setCoordL b4_n718 2 2162688
def b4_n721 : Box := setCoordR b4_n718 2 2162688
def b4_n722 : Box := setCoordL b4_n721 2 3489792
def b4_n723 : Box := setCoordR b4_n721 2 3489792
def b4_n724 : Box := setCoordL b4_n722 9 420288
def b4_n725 : Box := setCoordR b4_n722 9 420288
def b4_n726 : Box := setCoordL b4_n724 5 11996160
def b4_n727 : Box := setCoordR b4_n724 5 11996160
def b4_n728 : Box := setCoordL b4_n727 5 14795520
def b4_n729 : Box := setCoordR b4_n727 5 14795520
def b4_n730 : Box := setCoordL b4_n728 3 786432
def b4_n731 : Box := setCoordR b4_n728 3 786432
def b4_n732 : Box := setCoordL b4_n730 7 3950592
def b4_n733 : Box := setCoordR b4_n730 7 3950592
def b4_n734 : Box := setCoordL b4_n732 1 3145728
def b4_n735 : Box := setCoordR b4_n732 1 3145728
def b4_n736 : Box := setCoordL b4_n734 3 589824
def b4_n737 : Box := setCoordR b4_n734 3 589824
def b4_n738 : Box := setCoordL b4_n736 1 786432
def b4_n739 : Box := setCoordR b4_n736 1 786432
def b4_n740 : Box := setCoordL b4_n738 8 1572864
def b4_n741 : Box := setCoordR b4_n738 8 1572864
def b4_n742 : Box := setCoordL b4_n740 0 3187671
def b4_n743 : Box := setCoordR b4_n740 0 3187671
def b4_n744 : Box := setCoordL b4_n742 6 3170304
def b4_n745 : Box := setCoordR b4_n742 6 3170304
def b4_n746 : Box := setCoordL b4_n744 0 2936012
def b4_n747 : Box := setCoordR b4_n744 0 2936012
def b4_n748 : Box := setCoordL b4_n739 8 1572864
def b4_n749 : Box := setCoordR b4_n739 8 1572864
def b4_n750 : Box := setCoordL b4_n748 8 1179648
def b4_n751 : Box := setCoordR b4_n748 8 1179648
def b4_n752 : Box := setCoordL b4_n750 2 2494464
def b4_n753 : Box := setCoordR b4_n750 2 2494464
def b4_n754 : Box := setCoordL b4_n753 8 589824
def b4_n755 : Box := setCoordR b4_n753 8 589824
def b4_n756 : Box := setCoordL b4_n754 5 12696000
def b4_n757 : Box := setCoordR b4_n754 5 12696000
def b4_n758 : Box := setCoordL b4_n757 4 (-1961472)
def b4_n759 : Box := setCoordR b4_n757 4 (-1961472)
def b4_n760 : Box := setCoordL b4_n759 9 (-524496)
def b4_n761 : Box := setCoordR b4_n759 9 (-524496)
def b4_n762 : Box := setCoordL b4_n761 9 (-52104)
def b4_n763 : Box := setCoordR b4_n761 9 (-52104)
def b4_n764 : Box := setCoordL b4_n725 9 3254640
def b4_n765 : Box := setCoordR b4_n725 9 3254640
def b4_n766 : Box := setCoordL b4_n764 1 1048576
def b4_n767 : Box := setCoordR b4_n764 1 1048576
def b4_n768 : Box := setCoordL b4_n766 3 786432
def b4_n769 : Box := setCoordR b4_n766 3 786432
def b4_n770 : Box := setCoordL b4_n768 3 589824
def b4_n771 : Box := setCoordR b4_n768 3 589824
def b4_n772 : Box := setCoordL b4_n770 0 2852126
def b4_n773 : Box := setCoordR b4_n770 0 2852126
def b4_n774 : Box := setCoordL b4_n773 5 11996160
def b4_n775 : Box := setCoordR b4_n773 5 11996160
def b4_n776 : Box := setCoordL b4_n775 5 14795520
def b4_n777 : Box := setCoordR b4_n775 5 14795520
def b4_n778 : Box := setCoordL b4_n776 10 13057280
def b4_n779 : Box := setCoordR b4_n776 10 13057280
def b4_n780 : Box := setCoordL b4_n779 8 1572864
def b4_n781 : Box := setCoordR b4_n779 8 1572864
def b4_n782 : Box := setCoordL b4_n780 6 3170304
def b4_n783 : Box := setCoordR b4_n780 6 3170304
def b4_n784 : Box := setCoordL b4_n782 6 2672640
def b4_n785 : Box := setCoordR b4_n782 6 2672640
def b4_n786 : Box := setCoordL b4_n784 6 2299392
def b4_n787 : Box := setCoordR b4_n784 6 2299392
def b4_n788 : Box := setCoordL b4_n786 0 3103785
def b4_n789 : Box := setCoordR b4_n786 0 3103785
def b4_n790 : Box := setCoordL b4_n767 1 3407872
def b4_n791 : Box := setCoordR b4_n767 1 3407872
def b4_n792 : Box := setCoordL b4_n790 6 1843200
def b4_n793 : Box := setCoordR b4_n790 6 1843200
def b4_n794 : Box := setCoordL b4_n792 5 11996160
def b4_n795 : Box := setCoordR b4_n792 5 11996160
def b4_n796 : Box := setCoordL b4_n795 5 14795520
def b4_n797 : Box := setCoordR b4_n795 5 14795520
def b4_n798 : Box := setCoordL b4_n796 8 1048576
def b4_n799 : Box := setCoordR b4_n796 8 1048576
def b4_n800 : Box := setCoordL b4_n798 7 3950592
def b4_n801 : Box := setCoordR b4_n798 7 3950592
def b4_n802 : Box := setCoordL b4_n800 0 3187671
def b4_n803 : Box := setCoordR b4_n800 0 3187671
def b4_n804 : Box := setCoordL b4_n802 0 2936012
def b4_n805 : Box := setCoordR b4_n802 0 2936012
def b4_n806 : Box := setCoordL b4_n793 10 13057280
def b4_n807 : Box := setCoordR b4_n793 10 13057280
def b4_n808 : Box := setCoordL b4_n807 0 2852126
def b4_n809 : Box := setCoordR b4_n807 0 2852126
def b4_n810 : Box := setCoordL b4_n809 5 11996160
def b4_n811 : Box := setCoordR b4_n809 5 11996160
def b4_n812 : Box := setCoordL b4_n811 5 14795520
def b4_n813 : Box := setCoordR b4_n811 5 14795520
def b4_n814 : Box := setCoordL b4_n812 7 2955264
def b4_n815 : Box := setCoordR b4_n812 7 2955264
def b4_n816 : Box := setCoordL b4_n815 6 3336192
def b4_n817 : Box := setCoordR b4_n815 6 3336192
def b4_n818 : Box := setCoordL b4_n816 1 2818048
def b4_n819 : Box := setCoordR b4_n816 1 2818048
def b4_n820 : Box := setCoordL b4_n818 10 13757120
def b4_n821 : Box := setCoordR b4_n818 10 13757120
def b4_n822 : Box := setCoordL b4_n821 8 1572864
def b4_n823 : Box := setCoordR b4_n821 8 1572864
def b4_n824 : Box := setCoordL b4_n822 5 14095680
def b4_n825 : Box := setCoordR b4_n822 5 14095680
def b4_n826 : Box := setCoordL b4_n824 1 1490944
def b4_n827 : Box := setCoordR b4_n824 1 1490944
def b4_n828 : Box := setCoordL b4_n827 6 2589696
def b4_n829 : Box := setCoordR b4_n827 6 2589696
def b4_n830 : Box := setCoordL b4_n623 6 1179648
def b4_n831 : Box := setCoordR b4_n623 6 1179648
def b4_n832 : Box := setCoordL b4_n830 8 1048576
def b4_n833 : Box := setCoordR b4_n830 8 1048576
def b4_n834 : Box := setCoordL b4_n832 8 786432
def b4_n835 : Box := setCoordR b4_n832 8 786432
def b4_n836 : Box := setCoordL b4_n834 2 2162688
def b4_n837 : Box := setCoordR b4_n834 2 2162688
def b4_n838 : Box := setCoordL b4_n837 1 3145728
def b4_n839 : Box := setCoordR b4_n837 1 3145728
def b4_n840 : Box := setCoordL b4_n838 3 1572864
def b4_n841 : Box := setCoordR b4_n838 3 1572864
def b4_n842 : Box := setCoordL b4_n840 9 420288
def b4_n843 : Box := setCoordR b4_n840 9 420288
def b4_n844 : Box := setCoordL b4_n842 4 2517504
def b4_n845 : Box := setCoordR b4_n842 4 2517504
def b4_n846 : Box := setCoordL b4_n844 5 11996160
def b4_n847 : Box := setCoordR b4_n844 5 11996160
def b4_n848 : Box := setCoordL b4_n847 5 14795520
def b4_n849 : Box := setCoordR b4_n847 5 14795520
def b4_n850 : Box := setCoordL b4_n848 7 3950592
def b4_n851 : Box := setCoordR b4_n848 7 3950592
def b4_n852 : Box := setCoordL b4_n850 1 786432
def b4_n853 : Box := setCoordR b4_n850 1 786432
def b4_n854 : Box := setCoordL b4_n852 0 3019899
def b4_n855 : Box := setCoordR b4_n852 0 3019899
def b4_n856 : Box := setCoordL b4_n853 0 3187671
def b4_n857 : Box := setCoordR b4_n853 0 3187671
def b4_n858 : Box := setCoordL b4_n856 10 13057280
def b4_n859 : Box := setCoordR b4_n856 10 13057280
def b4_n860 : Box := setCoordL b4_n859 10 15156800
def b4_n861 : Box := setCoordR b4_n859 10 15156800
def b4_n862 : Box := setCoordL b4_n860 1 1376256
def b4_n863 : Box := setCoordR b4_n860 1 1376256
def b4_n864 : Box := setCoordL b4_n863 0 2936012
def b4_n865 : Box := setCoordR b4_n863 0 2936012
def b4_n866 : Box := setCoordL b4_n843 4 278016
def b4_n867 : Box := setCoordR b4_n843 4 278016
def b4_n868 : Box := setCoordL b4_n866 9 3254640
def b4_n869 : Box := setCoordR b4_n866 9 3254640
def b4_n870 : Box := setCoordL b4_n868 5 11996160
def b4_n871 : Box := setCoordR b4_n868 5 11996160
def b4_n872 : Box := setCoordL b4_n871 5 14795520
def b4_n873 : Box := setCoordR b4_n871 5 14795520
def b4_n874 : Box := setCoordL b4_n872 2 3489792
def b4_n875 : Box := setCoordR b4_n872 2 3489792
def b4_n876 : Box := setCoordL b4_n874 7 3950592
def b4_n877 : Box := setCoordR b4_n874 7 3950592
def b4_n878 : Box := setCoordL b4_n876 1 786432
def b4_n879 : Box := setCoordR b4_n876 1 786432
def b4_n880 : Box := setCoordL b4_n878 0 3019899
def b4_n881 : Box := setCoordR b4_n878 0 3019899
def b4_n882 : Box := setCoordL b4_n879 0 3187671
def b4_n883 : Box := setCoordR b4_n879 0 3187671
def b4_n884 : Box := setCoordL b4_n882 10 14923520
def b4_n885 : Box := setCoordR b4_n882 10 14923520
def b4_n886 : Box := setCoordL b4_n884 1 2555904
def b4_n887 : Box := setCoordR b4_n884 1 2555904
def b4_n888 : Box := setCoordL b4_n886 9 2546052
def b4_n889 : Box := setCoordR b4_n886 9 2546052
def b4_n890 : Box := setCoordL b4_n888 0 2936012
def b4_n891 : Box := setCoordR b4_n888 0 2936012
def b4_n892 : Box := setCoordL b4_n867 9 1365072
def b4_n893 : Box := setCoordR b4_n867 9 1365072
def b4_n894 : Box := setCoordL b4_n892 4 2797440
def b4_n895 : Box := setCoordR b4_n892 4 2797440
def b4_n896 : Box := setCoordL b4_n894 5 11996160
def b4_n897 : Box := setCoordR b4_n894 5 11996160
def b4_n898 : Box := setCoordL b4_n897 5 14795520
def b4_n899 : Box := setCoordR b4_n897 5 14795520
def b4_n900 : Box := setCoordL b4_n898 7 3950592
def b4_n901 : Box := setCoordR b4_n898 7 3950592
def b4_n902 : Box := setCoordL b4_n900 1 786432
def b4_n903 : Box := setCoordR b4_n900 1 786432
def b4_n904 : Box := setCoordL b4_n902 0 3019899
def b4_n905 : Box := setCoordR b4_n902 0 3019899
def b4_n906 : Box := setCoordL b4_n903 0 3187671
def b4_n907 : Box := setCoordR b4_n903 0 3187671
def b4_n908 : Box := setCoordL b4_n906 4 2167584
def b4_n909 : Box := setCoordR b4_n906 4 2167584
def b4_n910 : Box := setCoordL b4_n908 2 3489792
def b4_n911 : Box := setCoordR b4_n908 2 3489792
def b4_n912 : Box := setCoordL b4_n910 7 3577344
def b4_n913 : Box := setCoordR b4_n910 7 3577344
def b4_n914 : Box := setCoordL b4_n912 1 1376256
def b4_n915 : Box := setCoordR b4_n912 1 1376256
def b4_n916 : Box := setCoordL b4_n915 0 2936012
def b4_n917 : Box := setCoordR b4_n915 0 2936012
def b4_n918 : Box := setCoordL b4_n893 1 786432
def b4_n919 : Box := setCoordR b4_n893 1 786432
def b4_n920 : Box := setCoordL b4_n918 5 14484480
def b4_n921 : Box := setCoordR b4_n918 5 14484480
def b4_n922 : Box := setCoordL b4_n920 5 11685120
def b4_n923 : Box := setCoordR b4_n920 5 11685120
def b4_n924 : Box := setCoordL b4_n923 3 786432
def b4_n925 : Box := setCoordR b4_n923 3 786432
def b4_n926 : Box := setCoordL b4_n924 3 589824
def b4_n927 : Box := setCoordR b4_n924 3 589824
def b4_n928 : Box := setCoordL b4_n926 0 3187671
def b4_n929 : Box := setCoordR b4_n926 0 3187671
def b4_n930 : Box := setCoordL b4_n928 9 3490836
def b4_n931 : Box := setCoordR b4_n928 9 3490836
def b4_n932 : Box := setCoordL b4_n930 10 13057280
def b4_n933 : Box := setCoordR b4_n930 10 13057280
def b4_n934 : Box := setCoordL b4_n933 5 13784640
def b4_n935 : Box := setCoordR b4_n933 5 13784640
def b4_n936 : Box := setCoordL b4_n934 0 2936012
def b4_n937 : Box := setCoordR b4_n934 0 2936012
def b4_n938 : Box := setCoordL b4_n919 9 3490836
def b4_n939 : Box := setCoordR b4_n919 9 3490836
def b4_n940 : Box := setCoordL b4_n938 5 11996160
def b4_n941 : Box := setCoordR b4_n938 5 11996160
def b4_n942 : Box := setCoordL b4_n941 5 14795520
def b4_n943 : Box := setCoordR b4_n941 5 14795520
def b4_n944 : Box := setCoordL b4_n942 7 3950592
def b4_n945 : Box := setCoordR b4_n942 7 3950592
def b4_n946 : Box := setCoordL b4_n944 0 3187671
def b4_n947 : Box := setCoordR b4_n944 0 3187671
def b4_n948 : Box := setCoordL b4_n946 4 2797440
def b4_n949 : Box := setCoordR b4_n946 4 2797440
def b4_n950 : Box := setCoordL b4_n948 2 3489792
def b4_n951 : Box := setCoordR b4_n948 2 3489792
def b4_n952 : Box := setCoordL b4_n950 10 14923520
def b4_n953 : Box := setCoordR b4_n950 10 14923520
def b4_n954 : Box := setCoordL b4_n952 10 12824000
def b4_n955 : Box := setCoordR b4_n952 10 12824000
def b4_n956 : Box := setCoordL b4_n955 0 2810183
def b4_n957 : Box := setCoordR b4_n955 0 2810183
def b4_n958 : Box := setCoordL b4_n957 1 1376256
def b4_n959 : Box := setCoordR b4_n957 1 1376256
def b4_n960 : Box := setCoordL b4_n959 1 2260992
def b4_n961 : Box := setCoordR b4_n959 1 2260992
def b4_n962 : Box := setCoordL b4_n831 6 3833856
def b4_n963 : Box := setCoordR b4_n831 6 3833856
def b4_n964 : Box := setCoordL b4_n962 9 420288
def b4_n965 : Box := setCoordR b4_n962 9 420288
def b4_n966 : Box := setCoordL b4_n964 2 2162688
def b4_n967 : Box := setCoordR b4_n964 2 2162688
def b4_n968 : Box := setCoordL b4_n967 1 3145728
def b4_n969 : Box := setCoordR b4_n967 1 3145728
def b4_n970 : Box := setCoordL b4_n968 5 11996160
def b4_n971 : Box := setCoordR b4_n968 5 11996160
def b4_n972 : Box := setCoordL b4_n971 5 14795520
def b4_n973 : Box := setCoordR b4_n971 5 14795520
def b4_n974 : Box := setCoordL b4_n972 3 1572864
def b4_n975 : Box := setCoordR b4_n972 3 1572864
def b4_n976 : Box := setCoordL b4_n974 7 3950592
def b4_n977 : Box := setCoordR b4_n974 7 3950592
def b4_n978 : Box := setCoordL b4_n976 4 278016
def b4_n979 : Box := setCoordR b4_n976 4 278016
def b4_n980 : Box := setCoordL b4_n978 2 3489792
def b4_n981 : Box := setCoordR b4_n978 2 3489792
def b4_n982 : Box := setCoordL b4_n980 1 786432
def b4_n983 : Box := setCoordR b4_n980 1 786432
def b4_n984 : Box := setCoordL b4_n982 6 3170304
def b4_n985 : Box := setCoordR b4_n982 6 3170304
def b4_n986 : Box := setCoordL b4_n984 10 13057280
def b4_n987 : Box := setCoordR b4_n984 10 13057280
def b4_n988 : Box := setCoordL b4_n987 8 1572864
def b4_n989 : Box := setCoordR b4_n987 8 1572864
def b4_n990 : Box := setCoordL b4_n988 5 12696000
def b4_n991 : Box := setCoordR b4_n988 5 12696000
def b4_n992 : Box := setCoordL b4_n991 0 3019899
def b4_n993 : Box := setCoordR b4_n991 0 3019899
def b4_n994 : Box := setCoordL b4_n983 2 2494464
def b4_n995 : Box := setCoordR b4_n983 2 2494464
def b4_n996 : Box := setCoordL b4_n995 0 2852126
def b4_n997 : Box := setCoordR b4_n995 0 2852126
def b4_n998 : Box := setCoordL b4_n997 10 13057280
def b4_n999 : Box := setCoordR b4_n997 10 13057280
def b4_n1000 : Box := setCoordL b4_n999 5 12696000
def b4_n1001 : Box := setCoordR b4_n999 5 12696000
def b4_n1002 : Box := setCoordL b4_n1001 6 3170304
def b4_n1003 : Box := setCoordR b4_n1001 6 3170304
def b4_n1004 : Box := setCoordL b4_n1002 8 1572864
def b4_n1005 : Box := setCoordR b4_n1002 8 1572864
def b4_n1006 : Box := setCoordL b4_n1004 7 2830848
def b4_n1007 : Box := setCoordR b4_n1004 7 2830848
def b4_n1008 : Box := setCoordL b4_n1007 1 2555904
def b4_n1009 : Box := setCoordR b4_n1007 1 2555904
def b4_n1010 : Box := setCoordL b4_n1008 6 1677312
def b4_n1011 : Box := setCoordR b4_n1008 6 1677312
def b4_n1012 : Box := setCoordL b4_n1011 0 3103785
def b4_n1013 : Box := setCoordR b4_n1011 0 3103785
def b4_n1014 : Box := setCoordL b4_n979 1 786432
def b4_n1015 : Box := setCoordR b4_n979 1 786432
def b4_n1016 : Box := setCoordL b4_n1014 8 1572864
def b4_n1017 : Box := setCoordR b4_n1014 8 1572864
def b4_n1018 : Box := setCoordL b4_n1016 3 786432
def b4_n1019 : Box := setCoordR b4_n1016 3 786432
def b4_n1020 : Box := setCoordL b4_n1018 3 589824
def b4_n1021 : Box := setCoordR b4_n1018 3 589824
def b4_n1022 : Box := setCoordL b4_n1020 2 3489792
def b4_n1023 : Box := setCoordR b4_n1020 2 3489792
def b4_n1024 : Box := setCoordL b4_n1022 3 442368
def b4_n1025 : Box := setCoordR b4_n1022 3 442368
def b4_n1026 : Box := setCoordL b4_n1024 4 2797440
def b4_n1027 : Box := setCoordR b4_n1024 4 2797440
def b4_n1028 : Box := setCoordL b4_n1026 6 3170304
def b4_n1029 : Box := setCoordR b4_n1026 6 3170304
def b4_n1030 : Box := setCoordL b4_n1028 0 2852126
def b4_n1031 : Box := setCoordR b4_n1028 0 2852126
def b4_n1032 : Box := setCoordL b4_n1031 0 3103785
def b4_n1033 : Box := setCoordR b4_n1031 0 3103785
def b4_n1034 : Box := setCoordL b4_n1015 4 2797440
def b4_n1035 : Box := setCoordR b4_n1015 4 2797440
def b4_n1036 : Box := setCoordL b4_n1034 6 1843200
def b4_n1037 : Box := setCoordR b4_n1034 6 1843200
def b4_n1038 : Box := setCoordL b4_n1036 8 1048576
def b4_n1039 : Box := setCoordR b4_n1036 8 1048576
def b4_n1040 : Box := setCoordL b4_n1038 0 3187671
def b4_n1041 : Box := setCoordR b4_n1038 0 3187671
def b4_n1042 : Box := setCoordL b4_n1040 0 2936012
def b4_n1043 : Box := setCoordR b4_n1040 0 2936012
def b4_n1044 : Box := setCoordL b4_n1037 10 13057280
def b4_n1045 : Box := setCoordR b4_n1037 10 13057280
def b4_n1046 : Box := setCoordL b4_n1045 0 2852126
def b4_n1047 : Box := setCoordR b4_n1045 0 2852126
def b4_n1048 : Box := setCoordL b4_n1047 1 2555904
def b4_n1049 : Box := setCoordR b4_n1047 1 2555904
def b4_n1050 : Box := setCoordL b4_n1048 6 3336192
def b4_n1051 : Box := setCoordR b4_n1048 6 3336192
def b4_n1052 : Box := setCoordL b4_n1050 5 12696000
def b4_n1053 : Box := setCoordR b4_n1050 5 12696000
def b4_n1054 : Box := setCoordL b4_n1053 0 3103785
def b4_n1055 : Box := setCoordR b4_n1053 0 3103785
def b4_n1056 : Box := setCoordL b4_n965 9 3254640
def b4_n1057 : Box := setCoordR b4_n965 9 3254640
def b4_n1058 : Box := setCoordL b4_n1056 1 1048576
def b4_n1059 : Box := setCoordR b4_n1056 1 1048576
def b4_n1060 : Box := setCoordL b4_n1058 3 1048576
def b4_n1061 : Box := setCoordR b4_n1058 3 1048576
def b4_n1062 : Box := setCoordL b4_n1060 3 786432
def b4_n1063 : Box := setCoordR b4_n1060 3 786432
def b4_n1064 : Box := setCoordL b4_n1062 2 2162688
def b4_n1065 : Box := setCoordR b4_n1062 2 2162688
def b4_n1066 : Box := setCoordL b4_n1065 3 589824
def b4_n1067 : Box := setCoordR b4_n1065 3 589824
def b4_n1068 : Box := setCoordL b4_n1066 2 3489792
def b4_n1069 : Box := setCoordR b4_n1066 2 3489792
def b4_n1070 : Box := setCoordL b4_n1068 4 278016
def b4_n1071 : Box := setCoordR b4_n1068 4 278016
def b4_n1072 : Box := setCoordL b4_n1070 9 2546052
def b4_n1073 : Box := setCoordR b4_n1070 9 2546052
def b4_n1074 : Box := setCoordL b4_n1072 5 11996160
def b4_n1075 : Box := setCoordR b4_n1072 5 11996160
def b4_n1076 : Box := setCoordL b4_n1075 5 14795520
def b4_n1077 : Box := setCoordR b4_n1075 5 14795520
def b4_n1078 : Box := setCoordL b4_n1076 7 3950592
def b4_n1079 : Box := setCoordR b4_n1076 7 3950592
def b4_n1080 : Box := setCoordL b4_n1078 0 2852126
def b4_n1081 : Box := setCoordR b4_n1078 0 2852126
def b4_n1082 : Box := setCoordL b4_n1081 6 3170304
def b4_n1083 : Box := setCoordR b4_n1081 6 3170304
def b4_n1084 : Box := setCoordL b4_n1082 6 1677312
def b4_n1085 : Box := setCoordR b4_n1082 6 1677312
def b4_n1086 : Box := setCoordL b4_n1085 0 2977955
def b4_n1087 : Box := setCoordR b4_n1085 0 2977955
def b4_n1088 : Box := setCoordL b4_n1071 4 1117824
def b4_n1089 : Box := setCoordR b4_n1071 4 1117824
def b4_n1090 : Box := setCoordL b4_n1088 9 2546052
def b4_n1091 : Box := setCoordR b4_n1088 9 2546052
def b4_n1092 : Box := setCoordL b4_n1090 5 11996160
def b4_n1093 : Box := setCoordR b4_n1090 5 11996160
def b4_n1094 : Box := setCoordL b4_n1093 5 14795520
def b4_n1095 : Box := setCoordR b4_n1093 5 14795520
def b4_n1096 : Box := setCoordL b4_n1094 7 3950592
def b4_n1097 : Box := setCoordR b4_n1094 7 3950592
def b4_n1098 : Box := setCoordL b4_n1096 0 3187671
def b4_n1099 : Box := setCoordR b4_n1096 0 3187671
def b4_n1100 : Box := setCoordL b4_n1098 6 3170304
def b4_n1101 : Box := setCoordR b4_n1098 6 3170304
def b4_n1102 : Box := setCoordL b4_n1100 8 1572864
def b4_n1103 : Box := setCoordR b4_n1100 8 1572864
def b4_n1104 : Box := setCoordL b4_n1102 0 3061841
def b4_n1105 : Box := setCoordR b4_n1102 0 3061841
def b4_n1106 : Box := setCoordL b4_n1104 6 2174976
def b4_n1107 : Box := setCoordR b4_n1104 6 2174976
def b4_n1108 : Box := setCoordL b4_n1089 6 1843200
def b4_n1109 : Box := setCoordR b4_n1089 6 1843200
def b4_n1110 : Box := setCoordL b4_n1108 5 11996160
def b4_n1111 : Box := setCoordR b4_n1108 5 11996160
def b4_n1112 : Box := setCoordL b4_n1111 0 3019899
def b4_n1113 : Box := setCoordR b4_n1111 0 3019899
def b4_n1114 : Box := setCoordL b4_n1109 10 13057280
def b4_n1115 : Box := setCoordR b4_n1109 10 13057280
def b4_n1116 : Box := setCoordL b4_n1115 0 2852126
def b4_n1117 : Box := setCoordR b4_n1115 0 2852126
def b4_n1118 : Box := setCoordL b4_n1117 5 11996160
def b4_n1119 : Box := setCoordR b4_n1117 5 11996160
def b4_n1120 : Box := setCoordL b4_n1119 9 2546052
def b4_n1121 : Box := setCoordR b4_n1119 9 2546052
def b4_n1122 : Box := setCoordL b4_n1120 6 3336192
def b4_n1123 : Box := setCoordR b4_n1120 6 3336192
def b4_n1124 : Box := setCoordL b4_n1122 5 14795520
def b4_n1125 : Box := setCoordR b4_n1122 5 14795520
def b4_n1126 : Box := setCoordL b4_n1124 8 1572864
def b4_n1127 : Box := setCoordR b4_n1124 8 1572864
def b4_n1128 : Box := setCoordL b4_n1126 5 12696000
def b4_n1129 : Box := setCoordR b4_n1126 5 12696000
def b4_n1130 : Box := setCoordL b4_n1129 0 3103785
def b4_n1131 : Box := setCoordR b4_n1129 0 3103785
def b4_n1132 : Box := setCoordL b4_n1059 1 3407872
def b4_n1133 : Box := setCoordR b4_n1059 1 3407872
def b4_n1134 : Box := setCoordL b4_n1132 2 2162688
def b4_n1135 : Box := setCoordR b4_n1132 2 2162688
def b4_n1136 : Box := setCoordL b4_n1135 4 278016
def b4_n1137 : Box := setCoordR b4_n1135 4 278016
def b4_n1138 : Box := setCoordL b4_n1136 2 3489792
def b4_n1139 : Box := setCoordR b4_n1136 2 3489792
def b4_n1140 : Box := setCoordL b4_n1138 5 11996160
def b4_n1141 : Box := setCoordR b4_n1138 5 11996160
def b4_n1142 : Box := setCoordL b4_n1141 5 14795520
def b4_n1143 : Box := setCoordR b4_n1141 5 14795520
def b4_n1144 : Box := setCoordL b4_n1142 9 2546052
def b4_n1145 : Box := setCoordR b4_n1142 9 2546052
def b4_n1146 : Box := setCoordL b4_n1144 3 1572864
def b4_n1147 : Box := setCoordR b4_n1144 3 1572864
def b4_n1148 : Box := setCoordL b4_n1146 7 3950592
def b4_n1149 : Box := setCoordR b4_n1146 7 3950592
def b4_n1150 : Box := setCoordL b4_n1148 0 2852126
def b4_n1151 : Box := setCoordR b4_n1148 0 2852126
def b4_n1152 : Box := setCoordL b4_n1151 10 13057280
def b4_n1153 : Box := setCoordR b4_n1151 10 13057280
def b4_n1154 : Box := setCoordL b4_n1153 2 2494464
def b4_n1155 : Box := setCoordR b4_n1153 2 2494464
def b4_n1156 : Box := setCoordL b4_n1155 6 3170304
def b4_n1157 : Box := setCoordR b4_n1155 6 3170304
def b4_n1158 : Box := setCoordL b4_n1156 8 1572864
def b4_n1159 : Box := setCoordR b4_n1156 8 1572864
def b4_n1160 : Box := setCoordL b4_n1158 5 12696000
def b4_n1161 : Box := setCoordR b4_n1158 5 12696000
def b4_n1162 : Box := setCoordL b4_n1161 7 2830848
def b4_n1163 : Box := setCoordR b4_n1161 7 2830848
def b4_n1164 : Box := setCoordL b4_n1163 1 2818048
def b4_n1165 : Box := setCoordR b4_n1163 1 2818048
def b4_n1166 : Box := setCoordL b4_n1164 0 3229614
def b4_n1167 : Box := setCoordR b4_n1164 0 3229614
def b4_n1168 : Box := setCoordL b4_n1166 6 1677312
def b4_n1169 : Box := setCoordR b4_n1166 6 1677312
def b4_n1170 : Box := setCoordL b4_n1169 0 3040870
def b4_n1171 : Box := setCoordR b4_n1169 0 3040870
def b4_n1172 : Box := setCoordL b4_n1137 4 1117824
def b4_n1173 : Box := setCoordR b4_n1137 4 1117824
def b4_n1174 : Box := setCoordL b4_n1172 2 3489792
def b4_n1175 : Box := setCoordR b4_n1172 2 3489792
def b4_n1176 : Box := setCoordL b4_n1174 9 2546052
def b4_n1177 : Box := setCoordR b4_n1174 9 2546052
def b4_n1178 : Box := setCoordL b4_n1176 5 11996160
def b4_n1179 : Box := setCoordR b4_n1176 5 11996160
def b4_n1180 : Box := setCoordL b4_n1179 5 14795520
def b4_n1181 : Box := setCoordR b4_n1179 5 14795520
def b4_n1182 : Box := setCoordL b4_n1180 7 3950592
def b4_n1183 : Box := setCoordR b4_n1180 7 3950592
def b4_n1184 : Box := setCoordL b4_n1182 3 1572864
def b4_n1185 : Box := setCoordR b4_n1182 3 1572864
def b4_n1186 : Box := setCoordL b4_n1184 0 2852126
def b4_n1187 : Box := setCoordR b4_n1184 0 2852126
def b4_n1188 : Box := setCoordL b4_n1187 10 13057280
def b4_n1189 : Box := setCoordR b4_n1187 10 13057280
def b4_n1190 : Box := setCoordL b4_n1189 2 2494464
def b4_n1191 : Box := setCoordR b4_n1189 2 2494464
def b4_n1192 : Box := setCoordL b4_n1191 6 3170304
def b4_n1193 : Box := setCoordR b4_n1191 6 3170304
def b4_n1194 : Box := setCoordL b4_n1192 8 1572864
def b4_n1195 : Box := setCoordR b4_n1192 8 1572864
def b4_n1196 : Box := setCoordL b4_n1194 5 12696000
def b4_n1197 : Box := setCoordR b4_n1194 5 12696000
def b4_n1198 : Box := setCoordL b4_n1197 7 2830848
def b4_n1199 : Box := setCoordR b4_n1197 7 2830848
def b4_n1200 : Box := setCoordL b4_n1199 1 2818048
def b4_n1201 : Box := setCoordR b4_n1199 1 2818048
def b4_n1202 : Box := setCoordL b4_n1200 0 3229614
def b4_n1203 : Box := setCoordR b4_n1200 0 3229614
def b4_n1204 : Box := setCoordL b4_n1202 6 1677312
def b4_n1205 : Box := setCoordR b4_n1202 6 1677312
def b4_n1206 : Box := setCoordL b4_n1205 1 1933312
def b4_n1207 : Box := setCoordR b4_n1205 1 1933312
def b4_n1208 : Box := setCoordL b4_n1173 4 3007392
def b4_n1209 : Box := setCoordR b4_n1173 4 3007392
def b4_n1210 : Box := setCoordL b4_n1208 6 1843200
def b4_n1211 : Box := setCoordR b4_n1208 6 1843200
def b4_n1212 : Box := setCoordL b4_n1210 3 1572864
def b4_n1213 : Box := setCoordR b4_n1210 3 1572864
def b4_n1214 : Box := setCoordL b4_n1212 5 11996160
def b4_n1215 : Box := setCoordR b4_n1212 5 11996160
def b4_n1216 : Box := setCoordL b4_n1215 5 14795520
def b4_n1217 : Box := setCoordR b4_n1215 5 14795520
def b4_n1218 : Box := setCoordL b4_n1216 8 1048576
def b4_n1219 : Box := setCoordR b4_n1216 8 1048576
def b4_n1220 : Box := setCoordL b4_n1218 7 3950592
def b4_n1221 : Box := setCoordR b4_n1218 7 3950592
def b4_n1222 : Box := setCoordL b4_n1220 0 2852126
def b4_n1223 : Box := setCoordR b4_n1220 0 2852126
def b4_n1224 : Box := setCoordL b4_n1223 1 1638400
def b4_n1225 : Box := setCoordR b4_n1223 1 1638400
def b4_n1226 : Box := setCoordL b4_n1225 1 2523136
def b4_n1227 : Box := setCoordR b4_n1225 1 2523136
def b4_n1228 : Box := setCoordL b4_n1211 3 1572864
def b4_n1229 : Box := setCoordR b4_n1211 3 1572864
def b4_n1230 : Box := setCoordL b4_n1228 10 13057280
def b4_n1231 : Box := setCoordR b4_n1228 10 13057280
def b4_n1232 : Box := setCoordL b4_n1231 0 2852126
def b4_n1233 : Box := setCoordR b4_n1231 0 2852126
def b4_n1234 : Box := setCoordL b4_n1233 5 11996160
def b4_n1235 : Box := setCoordR b4_n1233 5 11996160
def b4_n1236 : Box := setCoordL b4_n1235 5 14795520
def b4_n1237 : Box := setCoordR b4_n1235 5 14795520
def b4_n1238 : Box := setCoordL b4_n1236 7 2955264
def b4_n1239 : Box := setCoordR b4_n1236 7 2955264
def b4_n1240 : Box := setCoordL b4_n1239 7 4075008
def b4_n1241 : Box := setCoordR b4_n1239 7 4075008
def b4_n1242 : Box := setCoordL b4_n1240 1 2818048
def b4_n1243 : Box := setCoordR b4_n1240 1 2818048
def b4_n1244 : Box := setCoordL b4_n1242 6 3336192
def b4_n1245 : Box := setCoordR b4_n1242 6 3336192
def b4_n1246 : Box := setCoordL b4_n1244 2 2605056
def b4_n1247 : Box := setCoordR b4_n1244 2 2605056
def b4_n1248 : Box := setCoordL b4_n1247 5 12696000
def b4_n1249 : Box := setCoordR b4_n1247 5 12696000
def b4_n1250 : Box := setCoordL b4_n1249 9 2546052
def b4_n1251 : Box := setCoordR b4_n1249 9 2546052
def b4_n1252 : Box := setCoordL b4_n1250 8 1572864
def b4_n1253 : Box := setCoordR b4_n1250 8 1572864
def b4_n1254 : Box := setCoordL b4_n1252 1 2375680
def b4_n1255 : Box := setCoordR b4_n1252 1 2375680
def b4_n1256 : Box := setCoordL b4_n1254 0 3103785
def b4_n1257 : Box := setCoordR b4_n1254 0 3103785

def ch4_0 : List (Box × Nat) :=
  [
    (b4_n0, 1),
    (b4_n6, 1),
    (b4_n20, 1),
    (b4_n26, 1),
    (b4_n34, 1),
    (b4_n38, 1),
    (b4_n48, 1),
    (b4_n50, 1),
    (b4_n54, 1),
    (b4_n56, 1),
    (b4_n62, 1),
    (b4_n70, 1),
    (b4_n74, 1),
    (b4_n80, 1),
    (b4_n82, 2),
    (b4_n94, 1)
  ]
def ch4_1 : List (Box × Nat) :=
  [
    (b4_n96, 1),
    (b4_n100, 1),
    (b4_n104, 2),
    (b4_n116, 1),
    (b4_n122, 1),
    (b4_n124, 1),
    (b4_n128, 1),
    (b4_n130, 1),
    (b4_n131, 1),
    (b4_n127, 1),
    (b4_n121, 1),
    (b4_n119, 1),
    (b4_n115, 1),
    (b4_n113, 1),
    (b4_n138, 1),
    (b4_n148, 1)
  ]
def ch4_2 : List (Box × Nat) :=
  [
    (b4_n154, 1),
    (b4_n162, 1),
    (b4_n168, 1),
    (b4_n169, 2),
    (b4_n167, 1),
    (b4_n165, 1),
    (b4_n161, 1),
    (b4_n159, 1),
    (b4_n157, 1),
    (b4_n153, 1),
    (b4_n151, 1),
    (b4_n147, 1),
    (b4_n145, 1),
    (b4_n143, 1),
    (b4_n141, 1),
    (b4_n137, 1)
  ]
def ch4_3 : List (Box × Nat) :=
  [
    (b4_n135, 1),
    (b4_n174, 1),
    (b4_n175, 2),
    (b4_n176, 1),
    (b4_n178, 1),
    (b4_n190, 1),
    (b4_n192, 1),
    (b4_n196, 1),
    (b4_n198, 2),
    (b4_n200, 1),
    (b4_n206, 1),
    (b4_n208, 1),
    (b4_n218, 2),
    (b4_n219, 1),
    (b4_n217, 1),
    (b4_n215, 1)
  ]
def ch4_4 : List (Box × Nat) :=
  [
    (b4_n213, 1),
    (b4_n211, 1),
    (b4_n205, 1),
    (b4_n203, 2),
    (b4_n195, 1),
    (b4_n189, 3),
    (b4_n187, 2),
    (b4_n185, 2),
    (b4_n183, 2),
    (b4_n181, 1),
    (b4_n171, 1),
    (b4_n109, 3),
    (b4_n107, 2),
    (b4_n103, 1),
    (b4_n99, 1),
    (b4_n93, 1)
  ]
def ch4_5 : List (Box × Nat) :=
  [
    (b4_n91, 1),
    (b4_n228, 1),
    (b4_n230, 1),
    (b4_n236, 1),
    (b4_n250, 1),
    (b4_n252, 1),
    (b4_n253, 1),
    (b4_n249, 1),
    (b4_n247, 1),
    (b4_n245, 1),
    (b4_n243, 1),
    (b4_n241, 1),
    (b4_n239, 1),
    (b4_n235, 1),
    (b4_n256, 1),
    (b4_n258, 1)
  ]
def ch4_6 : List (Box × Nat) :=
  [
    (b4_n264, 1),
    (b4_n268, 2),
    (b4_n276, 1),
    (b4_n280, 1),
    (b4_n282, 1),
    (b4_n284, 1),
    (b4_n288, 1),
    (b4_n289, 2),
    (b4_n287, 1),
    (b4_n279, 1),
    (b4_n275, 1),
    (b4_n273, 1),
    (b4_n271, 1),
    (b4_n267, 1),
    (b4_n263, 1),
    (b4_n261, 1)
  ]
def ch4_7 : List (Box × Nat) :=
  [
    (b4_n292, 1),
    (b4_n298, 3),
    (b4_n300, 1),
    (b4_n302, 1),
    (b4_n306, 1),
    (b4_n310, 1),
    (b4_n312, 1),
    (b4_n316, 1),
    (b4_n318, 3),
    (b4_n320, 1),
    (b4_n328, 2),
    (b4_n329, 2),
    (b4_n327, 1),
    (b4_n325, 1),
    (b4_n323, 2),
    (b4_n315, 2)
  ]
def ch4_8 : List (Box × Nat) :=
  [
    (b4_n309, 1),
    (b4_n305, 1),
    (b4_n297, 3),
    (b4_n295, 1),
    (b4_n291, 1),
    (b4_n227, 1),
    (b4_n225, 1),
    (b4_n332, 1),
    (b4_n340, 1),
    (b4_n360, 2),
    (b4_n361, 1),
    (b4_n370, 1),
    (b4_n374, 2),
    (b4_n375, 2),
    (b4_n373, 1),
    (b4_n369, 1)
  ]
def ch4_9 : List (Box × Nat) :=
  [
    (b4_n367, 1),
    (b4_n365, 2),
    (b4_n363, 2),
    (b4_n357, 1),
    (b4_n388, 2),
    (b4_n389, 2),
    (b4_n387, 1),
    (b4_n385, 1),
    (b4_n394, 2),
    (b4_n395, 2),
    (b4_n393, 1),
    (b4_n396, 2),
    (b4_n402, 2),
    (b4_n408, 3),
    (b4_n409, 1),
    (b4_n407, 1)
  ]
def ch4_10 : List (Box × Nat) :=
  [
    (b4_n405, 1),
    (b4_n401, 1),
    (b4_n399, 2),
    (b4_n381, 2),
    (b4_n379, 2),
    (b4_n377, 1),
    (b4_n353, 2),
    (b4_n351, 1),
    (b4_n349, 1),
    (b4_n347, 1),
    (b4_n345, 1),
    (b4_n343, 1),
    (b4_n339, 1),
    (b4_n418, 1),
    (b4_n430, 2),
    (b4_n431, 1)
  ]
def ch4_11 : List (Box × Nat) :=
  [
    (b4_n432, 2),
    (b4_n436, 2),
    (b4_n437, 2),
    (b4_n435, 1),
    (b4_n427, 1),
    (b4_n440, 1),
    (b4_n442, 2),
    (b4_n443, 2),
    (b4_n456, 2),
    (b4_n457, 1),
    (b4_n455, 1),
    (b4_n453, 1),
    (b4_n451, 2),
    (b4_n449, 1),
    (b4_n447, 2),
    (b4_n445, 2)
  ]
def ch4_12 : List (Box × Nat) :=
  [
    (b4_n423, 1),
    (b4_n421, 1),
    (b4_n417, 2),
    (b4_n415, 1),
    (b4_n413, 1),
    (b4_n466, 1),
    (b4_n472, 1),
    (b4_n478, 1),
    (b4_n486, 1),
    (b4_n488, 1),
    (b4_n498, 1),
    (b4_n504, 1),
    (b4_n506, 1),
    (b4_n512, 1),
    (b4_n520, 1),
    (b4_n524, 1)
  ]
def ch4_13 : List (Box × Nat) :=
  [
    (b4_n525, 1),
    (b4_n523, 1),
    (b4_n519, 1),
    (b4_n517, 1),
    (b4_n515, 1),
    (b4_n511, 1),
    (b4_n509, 1),
    (b4_n503, 1),
    (b4_n501, 1),
    (b4_n497, 1),
    (b4_n495, 1),
    (b4_n493, 1),
    (b4_n491, 1),
    (b4_n485, 1),
    (b4_n483, 1),
    (b4_n481, 1)
  ]
def ch4_14 : List (Box × Nat) :=
  [
    (b4_n477, 1),
    (b4_n475, 1),
    (b4_n471, 1),
    (b4_n469, 1),
    (b4_n528, 1),
    (b4_n542, 2),
    (b4_n546, 1),
    (b4_n548, 2),
    (b4_n549, 1),
    (b4_n545, 1),
    (b4_n541, 1),
    (b4_n539, 1),
    (b4_n537, 1),
    (b4_n535, 1),
    (b4_n533, 1),
    (b4_n531, 1)
  ]
def ch4_15 : List (Box × Nat) :=
  [
    (b4_n550, 1),
    (b4_n558, 1),
    (b4_n562, 2),
    (b4_n564, 2),
    (b4_n566, 1),
    (b4_n568, 2),
    (b4_n570, 2),
    (b4_n572, 1),
    (b4_n574, 1),
    (b4_n580, 1),
    (b4_n582, 1),
    (b4_n584, 1),
    (b4_n586, 1),
    (b4_n590, 1),
    (b4_n592, 2),
    (b4_n593, 1)
  ]
def ch4_16 : List (Box × Nat) :=
  [
    (b4_n589, 1),
    (b4_n579, 1),
    (b4_n577, 1),
    (b4_n561, 1),
    (b4_n557, 1),
    (b4_n604, 2),
    (b4_n605, 2),
    (b4_n603, 1),
    (b4_n601, 1),
    (b4_n599, 1),
    (b4_n606, 2),
    (b4_n608, 1),
    (b4_n616, 1),
    (b4_n618, 1),
    (b4_n620, 2),
    (b4_n621, 2)
  ]
def ch4_17 : List (Box × Nat) :=
  [
    (b4_n615, 1),
    (b4_n613, 1),
    (b4_n611, 2),
    (b4_n595, 1),
    (b4_n553, 1),
    (b4_n463, 3),
    (b4_n461, 2),
    (b4_n459, 1),
    (b4_n335, 2),
    (b4_n630, 1),
    (b4_n642, 1),
    (b4_n648, 1),
    (b4_n650, 1),
    (b4_n658, 1),
    (b4_n664, 1),
    (b4_n666, 2)
  ]
def ch4_18 : List (Box × Nat) :=
  [
    (b4_n667, 1),
    (b4_n663, 1),
    (b4_n661, 2),
    (b4_n657, 1),
    (b4_n655, 1),
    (b4_n653, 1),
    (b4_n647, 1),
    (b4_n645, 1),
    (b4_n670, 1),
    (b4_n676, 1),
    (b4_n680, 1),
    (b4_n688, 1),
    (b4_n690, 1),
    (b4_n691, 1),
    (b4_n687, 1),
    (b4_n685, 2)
  ]
def ch4_19 : List (Box × Nat) :=
  [
    (b4_n683, 2),
    (b4_n679, 1),
    (b4_n675, 1),
    (b4_n673, 1),
    (b4_n692, 1),
    (b4_n700, 1),
    (b4_n702, 2),
    (b4_n703, 2),
    (b4_n708, 2),
    (b4_n710, 2),
    (b4_n712, 1),
    (b4_n714, 1),
    (b4_n715, 1),
    (b4_n707, 2),
    (b4_n705, 3),
    (b4_n697, 1)
  ]
def ch4_20 : List (Box × Nat) :=
  [
    (b4_n695, 1),
    (b4_n639, 2),
    (b4_n637, 1),
    (b4_n635, 2),
    (b4_n633, 1),
    (b4_n629, 1),
    (b4_n627, 1),
    (b4_n720, 3),
    (b4_n726, 1),
    (b4_n746, 2),
    (b4_n747, 2),
    (b4_n745, 1),
    (b4_n743, 1),
    (b4_n741, 1),
    (b4_n752, 1),
    (b4_n756, 1)
  ]
def ch4_21 : List (Box × Nat) :=
  [
    (b4_n758, 1),
    (b4_n760, 1),
    (b4_n762, 1),
    (b4_n763, 2),
    (b4_n755, 2),
    (b4_n751, 2),
    (b4_n749, 1),
    (b4_n737, 3),
    (b4_n735, 2),
    (b4_n733, 1),
    (b4_n731, 1),
    (b4_n729, 1),
    (b4_n772, 3),
    (b4_n774, 1),
    (b4_n778, 1),
    (b4_n788, 2)
  ]
def ch4_22 : List (Box × Nat) :=
  [
    (b4_n789, 1),
    (b4_n787, 1),
    (b4_n785, 2),
    (b4_n783, 2),
    (b4_n781, 2),
    (b4_n777, 1),
    (b4_n771, 1),
    (b4_n769, 1),
    (b4_n794, 1),
    (b4_n804, 2),
    (b4_n805, 2),
    (b4_n803, 1),
    (b4_n801, 2),
    (b4_n799, 1),
    (b4_n797, 1),
    (b4_n806, 2)
  ]
def ch4_23 : List (Box × Nat) :=
  [
    (b4_n808, 2),
    (b4_n810, 1),
    (b4_n814, 1),
    (b4_n820, 1),
    (b4_n826, 1),
    (b4_n828, 2),
    (b4_n829, 1),
    (b4_n825, 1),
    (b4_n823, 1),
    (b4_n819, 2),
    (b4_n817, 2),
    (b4_n813, 1),
    (b4_n791, 1),
    (b4_n765, 1),
    (b4_n723, 1),
    (b4_n719, 3)
  ]
def ch4_24 : List (Box × Nat) :=
  [
    (b4_n717, 1),
    (b4_n836, 2),
    (b4_n846, 1),
    (b4_n854, 2),
    (b4_n855, 1),
    (b4_n858, 1),
    (b4_n862, 1),
    (b4_n864, 2),
    (b4_n865, 1),
    (b4_n861, 1),
    (b4_n857, 2),
    (b4_n851, 1),
    (b4_n849, 1),
    (b4_n845, 1),
    (b4_n870, 1),
    (b4_n880, 3)
  ]
def ch4_25 : List (Box × Nat) :=
  [
    (b4_n881, 1),
    (b4_n890, 3),
    (b4_n891, 1),
    (b4_n889, 1),
    (b4_n887, 1),
    (b4_n885, 2),
    (b4_n883, 2),
    (b4_n877, 2),
    (b4_n875, 1),
    (b4_n873, 1),
    (b4_n869, 1),
    (b4_n896, 1),
    (b4_n904, 2),
    (b4_n905, 1),
    (b4_n914, 1),
    (b4_n916, 2)
  ]
def ch4_26 : List (Box × Nat) :=
  [
    (b4_n917, 1),
    (b4_n913, 1),
    (b4_n911, 1),
    (b4_n909, 1),
    (b4_n907, 2),
    (b4_n901, 1),
    (b4_n899, 1),
    (b4_n895, 1),
    (b4_n922, 1),
    (b4_n932, 1),
    (b4_n936, 2),
    (b4_n937, 2),
    (b4_n935, 1),
    (b4_n931, 1),
    (b4_n929, 1),
    (b4_n927, 1)
  ]
def ch4_27 : List (Box × Nat) :=
  [
    (b4_n925, 1),
    (b4_n921, 1),
    (b4_n940, 2),
    (b4_n954, 2),
    (b4_n956, 3),
    (b4_n958, 1),
    (b4_n960, 3),
    (b4_n961, 1),
    (b4_n953, 2),
    (b4_n951, 1),
    (b4_n949, 1),
    (b4_n947, 3),
    (b4_n945, 2),
    (b4_n943, 1),
    (b4_n939, 2),
    (b4_n841, 2)
  ]
def ch4_28 : List (Box × Nat) :=
  [
    (b4_n839, 3),
    (b4_n835, 1),
    (b4_n833, 1),
    (b4_n966, 1),
    (b4_n970, 1),
    (b4_n986, 1),
    (b4_n990, 1),
    (b4_n992, 1),
    (b4_n993, 1),
    (b4_n989, 1),
    (b4_n985, 1),
    (b4_n994, 2),
    (b4_n996, 2),
    (b4_n998, 1),
    (b4_n1000, 1),
    (b4_n1006, 1)
  ]
def ch4_29 : List (Box × Nat) :=
  [
    (b4_n1010, 1),
    (b4_n1012, 1),
    (b4_n1013, 1),
    (b4_n1009, 2),
    (b4_n1005, 1),
    (b4_n1003, 1),
    (b4_n981, 1),
    (b4_n1030, 1),
    (b4_n1032, 2),
    (b4_n1033, 1),
    (b4_n1029, 2),
    (b4_n1027, 2),
    (b4_n1025, 1),
    (b4_n1023, 1),
    (b4_n1021, 1),
    (b4_n1019, 1)
  ]
def ch4_30 : List (Box × Nat) :=
  [
    (b4_n1017, 1),
    (b4_n1042, 2),
    (b4_n1043, 2),
    (b4_n1041, 1),
    (b4_n1039, 1),
    (b4_n1044, 2),
    (b4_n1046, 2),
    (b4_n1052, 1),
    (b4_n1054, 2),
    (b4_n1055, 1),
    (b4_n1051, 1),
    (b4_n1049, 1),
    (b4_n1035, 2),
    (b4_n977, 2),
    (b4_n975, 2),
    (b4_n973, 1)
  ]
def ch4_31 : List (Box × Nat) :=
  [
    (b4_n969, 2),
    (b4_n1064, 1),
    (b4_n1074, 1),
    (b4_n1080, 2),
    (b4_n1084, 1),
    (b4_n1086, 1),
    (b4_n1087, 2),
    (b4_n1083, 1),
    (b4_n1079, 2),
    (b4_n1077, 1),
    (b4_n1073, 1),
    (b4_n1092, 1),
    (b4_n1106, 2),
    (b4_n1107, 2),
    (b4_n1105, 1),
    (b4_n1103, 1)
  ]
def ch4_32 : List (Box × Nat) :=
  [
    (b4_n1101, 1),
    (b4_n1099, 2),
    (b4_n1097, 2),
    (b4_n1095, 1),
    (b4_n1091, 1),
    (b4_n1110, 1),
    (b4_n1112, 2),
    (b4_n1113, 1),
    (b4_n1114, 2),
    (b4_n1116, 2),
    (b4_n1118, 1),
    (b4_n1128, 1),
    (b4_n1130, 1),
    (b4_n1131, 1),
    (b4_n1127, 1),
    (b4_n1125, 1)
  ]
def ch4_33 : List (Box × Nat) :=
  [
    (b4_n1123, 1),
    (b4_n1121, 1),
    (b4_n1069, 1),
    (b4_n1067, 1),
    (b4_n1063, 1),
    (b4_n1061, 1),
    (b4_n1134, 1),
    (b4_n1140, 2),
    (b4_n1150, 3),
    (b4_n1152, 1),
    (b4_n1154, 1),
    (b4_n1160, 1),
    (b4_n1162, 1),
    (b4_n1168, 1),
    (b4_n1170, 1),
    (b4_n1171, 1)
  ]
def ch4_34 : List (Box × Nat) :=
  [
    (b4_n1167, 1),
    (b4_n1165, 2),
    (b4_n1159, 1),
    (b4_n1157, 2),
    (b4_n1149, 2),
    (b4_n1147, 2),
    (b4_n1145, 3),
    (b4_n1143, 1),
    (b4_n1139, 1),
    (b4_n1178, 1),
    (b4_n1186, 3),
    (b4_n1188, 1),
    (b4_n1190, 1),
    (b4_n1196, 1),
    (b4_n1198, 1),
    (b4_n1204, 1)
  ]
def ch4_35 : List (Box × Nat) :=
  [
    (b4_n1206, 2),
    (b4_n1207, 1),
    (b4_n1203, 1),
    (b4_n1201, 2),
    (b4_n1195, 1),
    (b4_n1193, 2),
    (b4_n1185, 2),
    (b4_n1183, 2),
    (b4_n1181, 1),
    (b4_n1177, 2),
    (b4_n1175, 1),
    (b4_n1214, 1),
    (b4_n1222, 2),
    (b4_n1224, 1),
    (b4_n1226, 2),
    (b4_n1227, 1)
  ]
def ch4_36 : List (Box × Nat) :=
  [
    (b4_n1221, 2),
    (b4_n1219, 1),
    (b4_n1217, 1),
    (b4_n1213, 1),
    (b4_n1230, 2),
    (b4_n1232, 2),
    (b4_n1234, 1),
    (b4_n1238, 2),
    (b4_n1246, 1),
    (b4_n1248, 1),
    (b4_n1256, 2),
    (b4_n1257, 1),
    (b4_n1255, 1),
    (b4_n1253, 1),
    (b4_n1251, 1),
    (b4_n1245, 1)
  ]
def ch4_37 : List (Box × Nat) :=
  [
    (b4_n1243, 2),
    (b4_n1241, 2),
    (b4_n1237, 1),
    (b4_n1229, 1),
    (b4_n1209, 1),
    (b4_n1133, 1),
    (b4_n1057, 1),
    (b4_n963, 1),
    (b4_n221, 1),
    (b4_n87, 2),
    (b4_n85, 3),
    (b4_n79, 1),
    (b4_n77, 1),
    (b4_n73, 1),
    (b4_n69, 1),
    (b4_n67, 1)
  ]
def ch4_38 : List (Box × Nat) :=
  [
    (b4_n65, 1),
    (b4_n61, 1),
    (b4_n59, 1),
    (b4_n53, 1),
    (b4_n47, 1),
    (b4_n45, 1),
    (b4_n43, 1),
    (b4_n41, 1),
    (b4_n37, 1),
    (b4_n33, 1),
    (b4_n31, 1),
    (b4_n29, 1),
    (b4_n25, 1),
    (b4_n23, 1),
    (b4_n19, 1),
    (b4_n17, 1)
  ]
def ch4_39 : List (Box × Nat) :=
  [
    (b4_n15, 1),
    (b4_n13, 1),
    (b4_n11, 1),
    (b4_n9, 1),
    (b4_n5, 1),
    (b4_n3, 1)
  ]
def greedyLeaves4 : List (Box × Nat) :=
  ch4_0 ++ ch4_1 ++ ch4_2 ++ ch4_3 ++ ch4_4 ++ ch4_5 ++ ch4_6 ++ ch4_7 ++ ch4_8 ++ ch4_9 ++ ch4_10 ++ ch4_11 ++ ch4_12 ++ ch4_13 ++ ch4_14 ++ ch4_15 ++ ch4_16 ++ ch4_17 ++ ch4_18 ++ ch4_19 ++ ch4_20 ++ ch4_21 ++ ch4_22 ++ ch4_23 ++ ch4_24 ++ ch4_25 ++ ch4_26 ++ ch4_27 ++ ch4_28 ++ ch4_29 ++ ch4_30 ++ ch4_31 ++ ch4_32 ++ ch4_33 ++ ch4_34 ++ ch4_35 ++ ch4_36 ++ ch4_37 ++ ch4_38 ++ ch4_39

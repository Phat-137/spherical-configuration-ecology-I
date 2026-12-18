import SphereWork.M342.Canon.Cert
open Sphere.Work.M341.Cert
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def b2_n0 : Box := setCoordL (rootBox 2) 4 (-12582912)
def b2_n1 : Box := setCoordR (rootBox 2) 4 (-12582912)
def b2_n2 : Box := setCoordL b2_n1 9 (-12582912)
def b2_n3 : Box := setCoordR b2_n1 9 (-12582912)
def b2_n4 : Box := setCoordL b2_n3 1 8388608
def b2_n5 : Box := setCoordR b2_n3 1 8388608
def b2_n6 : Box := setCoordL b2_n4 6 8388608
def b2_n7 : Box := setCoordR b2_n4 6 8388608
def b2_n8 : Box := setCoordL b2_n6 4 (-3145728)
def b2_n9 : Box := setCoordR b2_n6 4 (-3145728)
def b2_n10 : Box := setCoordL b2_n9 9 (-3145728)
def b2_n11 : Box := setCoordR b2_n9 9 (-3145728)
def b2_n12 : Box := setCoordL b2_n11 4 3932160
def b2_n13 : Box := setCoordR b2_n11 4 3932160
def b2_n14 : Box := setCoordL b2_n12 9 11010048
def b2_n15 : Box := setCoordR b2_n12 9 11010048
def b2_n16 : Box := setCoordL b2_n14 5 20971520
def b2_n17 : Box := setCoordR b2_n14 5 20971520
def b2_n18 : Box := setCoordL b2_n16 10 20971520
def b2_n19 : Box := setCoordR b2_n16 10 20971520
def b2_n20 : Box := setCoordL b2_n18 2 12582912
def b2_n21 : Box := setCoordR b2_n18 2 12582912
def b2_n22 : Box := setCoordL b2_n20 7 12582912
def b2_n23 : Box := setCoordR b2_n20 7 12582912
def b2_n24 : Box := setCoordL b2_n22 3 4194304
def b2_n25 : Box := setCoordR b2_n22 3 4194304
def b2_n26 : Box := setCoordL b2_n24 8 4194304
def b2_n27 : Box := setCoordR b2_n24 8 4194304
def b2_n28 : Box := setCoordL b2_n26 9 3932160
def b2_n29 : Box := setCoordR b2_n26 9 3932160
def b2_n30 : Box := setCoordL b2_n28 5 5242880
def b2_n31 : Box := setCoordR b2_n28 5 5242880
def b2_n32 : Box := setCoordL b2_n31 10 5242880
def b2_n33 : Box := setCoordR b2_n31 10 5242880
def b2_n34 : Box := setCoordL b2_n33 1 2097152
def b2_n35 : Box := setCoordR b2_n33 1 2097152
def b2_n36 : Box := setCoordL b2_n34 6 4194304
def b2_n37 : Box := setCoordR b2_n34 6 4194304
def b2_n38 : Box := setCoordL b2_n36 5 13107200
def b2_n39 : Box := setCoordR b2_n36 5 13107200
def b2_n40 : Box := setCoordL b2_n38 10 17039360
def b2_n41 : Box := setCoordR b2_n38 10 17039360
def b2_n42 : Box := setCoordL b2_n40 4 2162688
def b2_n43 : Box := setCoordR b2_n40 4 2162688
def b2_n44 : Box := setCoordL b2_n42 10 8192000
def b2_n45 : Box := setCoordR b2_n42 10 8192000
def b2_n46 : Box := setCoordL b2_n45 2 3145728
def b2_n47 : Box := setCoordR b2_n45 2 3145728
def b2_n48 : Box := setCoordL b2_n46 7 3145728
def b2_n49 : Box := setCoordR b2_n46 7 3145728
def b2_n50 : Box := setCoordL b2_n48 10 14827520
def b2_n51 : Box := setCoordR b2_n48 10 14827520
def b2_n52 : Box := setCoordL b2_n50 6 3145728
def b2_n53 : Box := setCoordR b2_n50 6 3145728
def b2_n54 : Box := setCoordL b2_n52 5 7208960
def b2_n55 : Box := setCoordR b2_n52 5 7208960
def b2_n56 : Box := setCoordL b2_n55 3 1048576
def b2_n57 : Box := setCoordR b2_n55 3 1048576
def b2_n58 : Box := setCoordL b2_n56 8 2097152
def b2_n59 : Box := setCoordR b2_n56 8 2097152
def b2_n60 : Box := setCoordL b2_n58 10 13168640
def b2_n61 : Box := setCoordR b2_n58 10 13168640
def b2_n62 : Box := setCoordL b2_n60 6 2359296
def b2_n63 : Box := setCoordR b2_n60 6 2359296
def b2_n64 : Box := setCoordL b2_n62 5 11632640
def b2_n65 : Box := setCoordR b2_n62 5 11632640
def b2_n66 : Box := setCoordL b2_n64 5 8314880
def b2_n67 : Box := setCoordR b2_n64 5 8314880
def b2_n68 : Box := setCoordL b2_n67 8 1572864
def b2_n69 : Box := setCoordR b2_n67 8 1572864
def b2_n70 : Box := setCoordL b2_n68 8 1179648
def b2_n71 : Box := setCoordR b2_n68 8 1179648
def b2_n72 : Box := setCoordL b2_n70 2 786432
def b2_n73 : Box := setCoordR b2_n70 2 786432
def b2_n74 : Box := setCoordL b2_n73 7 786432
def b2_n75 : Box := setCoordR b2_n73 7 786432
def b2_n76 : Box := setCoordL b2_n75 2 2555904
def b2_n77 : Box := setCoordR b2_n75 2 2555904
def b2_n78 : Box := setCoordL b2_n76 2 2113536
def b2_n79 : Box := setCoordR b2_n76 2 2113536
def b2_n80 : Box := setCoordL b2_n78 9 2162688
def b2_n81 : Box := setCoordR b2_n78 9 2162688
def b2_n82 : Box := setCoordL b2_n80 7 2555904
def b2_n83 : Box := setCoordR b2_n80 7 2555904
def b2_n84 : Box := setCoordL b2_n82 7 1228800
def b2_n85 : Box := setCoordR b2_n82 7 1228800
def b2_n86 : Box := setCoordL b2_n85 2 1118208
def b2_n87 : Box := setCoordR b2_n85 2 1118208
def b2_n88 : Box := setCoordL b2_n87 4 (-1818624)
def b2_n89 : Box := setCoordR b2_n87 4 (-1818624)
def b2_n90 : Box := setCoordL b2_n88 9 (-1818624)
def b2_n91 : Box := setCoordR b2_n88 9 (-1818624)
def b2_n92 : Box := setCoordL b2_n91 10 9436160
def b2_n93 : Box := setCoordR b2_n91 10 9436160
def b2_n94 : Box := setCoordL b2_n93 1 524288
def b2_n95 : Box := setCoordR b2_n93 1 524288
def b2_n96 : Box := setCoordL b2_n94 10 12235520
def b2_n97 : Box := setCoordR b2_n94 10 12235520
def b2_n98 : Box := setCoordL b2_n96 5 9144320
def b2_n99 : Box := setCoordR b2_n96 5 9144320
def b2_n100 : Box := setCoordL b2_n99 5 9766400
def b2_n101 : Box := setCoordR b2_n99 5 9766400
def b2_n102 : Box := setCoordL b2_n101 4 (-2813952)
def b2_n103 : Box := setCoordR b2_n101 4 (-2813952)
def b2_n104 : Box := setCoordL b2_n103 3 262144
def b2_n105 : Box := setCoordR b2_n103 3 262144
def b2_n106 : Box := setCoordL b2_n104 4 (-2565120)
def b2_n107 : Box := setCoordR b2_n104 4 (-2565120)
def b2_n108 : Box := setCoordL b2_n107 0 1509949
def b2_n109 : Box := setCoordR b2_n107 0 1509949
def b2_n110 : Box := setCoordL b2_n109 4 (-2378496)
def b2_n111 : Box := setCoordR b2_n109 4 (-2378496)
def b2_n112 : Box := setCoordL b2_n111 0 1635778
def b2_n113 : Box := setCoordR b2_n111 0 1635778
def b2_n114 : Box := setCoordL b2_n113 6 1769472
def b2_n115 : Box := setCoordR b2_n113 6 1769472
def b2_n116 : Box := setCoordL b2_n114 6 1327104
def b2_n117 : Box := setCoordR b2_n114 6 1327104
def b2_n118 : Box := setCoordL b2_n116 0 1824522
def b2_n119 : Box := setCoordR b2_n116 0 1824522
def b2_n120 : Box := setCoordL b2_n89 9 (-1818624)
def b2_n121 : Box := setCoordR b2_n89 9 (-1818624)
def b2_n122 : Box := setCoordL b2_n120 10 9436160
def b2_n123 : Box := setCoordR b2_n120 10 9436160
def b2_n124 : Box := setCoordL b2_n123 6 1179648
def b2_n125 : Box := setCoordR b2_n123 6 1179648
def b2_n126 : Box := setCoordL b2_n124 1 1572864
def b2_n127 : Box := setCoordR b2_n124 1 1572864
def b2_n128 : Box := setCoordL b2_n126 10 12235520
def b2_n129 : Box := setCoordR b2_n126 10 12235520
def b2_n130 : Box := setCoordL b2_n128 5 9144320
def b2_n131 : Box := setCoordR b2_n128 5 9144320
def b2_n132 : Box := setCoordL b2_n131 6 884736
def b2_n133 : Box := setCoordR b2_n131 6 884736
def b2_n134 : Box := setCoordL b2_n132 9 (-2813952)
def b2_n135 : Box := setCoordR b2_n132 9 (-2813952)
def b2_n136 : Box := setCoordL b2_n135 8 589824
def b2_n137 : Box := setCoordR b2_n135 8 589824
def b2_n138 : Box := setCoordL b2_n136 3 786432
def b2_n139 : Box := setCoordR b2_n136 3 786432
def b2_n140 : Box := setCoordL b2_n138 6 663552
def b2_n141 : Box := setCoordR b2_n138 6 663552
def b2_n142 : Box := setCoordL b2_n140 9 (-2565120)
def b2_n143 : Box := setCoordR b2_n140 9 (-2565120)
def b2_n144 : Box := setCoordL b2_n143 0 1509949
def b2_n145 : Box := setCoordR b2_n143 0 1509949
def b2_n146 : Box := setCoordL b2_n145 9 (-2378496)
def b2_n147 : Box := setCoordR b2_n145 9 (-2378496)
def b2_n148 : Box := setCoordL b2_n147 8 442368
def b2_n149 : Box := setCoordR b2_n147 8 442368
def b2_n150 : Box := setCoordL b2_n148 0 1635778
def b2_n151 : Box := setCoordR b2_n148 0 1635778
def b2_n152 : Box := setCoordL b2_n151 1 1179648
def b2_n153 : Box := setCoordR b2_n151 1 1179648
def b2_n154 : Box := setCoordL b2_n152 10 10136000
def b2_n155 : Box := setCoordR b2_n152 10 10136000
def b2_n156 : Box := setCoordL b2_n155 5 9766400
def b2_n157 : Box := setCoordR b2_n155 5 9766400
def b2_n158 : Box := setCoordL b2_n157 10 10660880
def b2_n159 : Box := setCoordR b2_n157 10 10660880
def b2_n160 : Box := setCoordL b2_n159 3 589824
def b2_n161 : Box := setCoordR b2_n159 3 589824
def b2_n162 : Box := setCoordL b2_n160 7 1560576
def b2_n163 : Box := setCoordR b2_n160 7 1560576
def b2_n164 : Box := setCoordL b2_n163 9 (-2238528)
def b2_n165 : Box := setCoordR b2_n163 9 (-2238528)
def b2_n166 : Box := setCoordL b2_n165 8 331776
def b2_n167 : Box := setCoordR b2_n165 8 331776
def b2_n168 : Box := setCoordL b2_n166 0 1730150
def b2_n169 : Box := setCoordR b2_n166 0 1730150
def b2_n170 : Box := setCoordL b2_n169 0 1871708
def b2_n171 : Box := setCoordR b2_n169 0 1871708
def b2_n172 : Box := setCoordL b2_n121 4 (-823296)
def b2_n173 : Box := setCoordR b2_n121 4 (-823296)
def b2_n174 : Box := setCoordL b2_n172 10 11924480
def b2_n175 : Box := setCoordR b2_n172 10 11924480
def b2_n176 : Box := setCoordL b2_n174 10 9125120
def b2_n177 : Box := setCoordR b2_n174 10 9125120
def b2_n178 : Box := setCoordL b2_n177 9 (-823296)
def b2_n179 : Box := setCoordR b2_n177 9 (-823296)
def b2_n180 : Box := setCoordL b2_n178 8 589824
def b2_n181 : Box := setCoordR b2_n178 8 589824
def b2_n182 : Box := setCoordL b2_n180 3 524288
def b2_n183 : Box := setCoordR b2_n180 3 524288
def b2_n184 : Box := setCoordL b2_n182 7 2224128
def b2_n185 : Box := setCoordR b2_n182 7 2224128
def b2_n186 : Box := setCoordL b2_n184 6 589824
def b2_n187 : Box := setCoordR b2_n184 6 589824
def b2_n188 : Box := setCoordL b2_n186 8 442368
def b2_n189 : Box := setCoordR b2_n186 8 442368
def b2_n190 : Box := setCoordL b2_n188 8 331776
def b2_n191 : Box := setCoordR b2_n188 8 331776
def b2_n192 : Box := setCoordL b2_n190 1 524288
def b2_n193 : Box := setCoordR b2_n190 1 524288
def b2_n194 : Box := setCoordL b2_n192 0 1845493
def b2_n195 : Box := setCoordR b2_n192 0 1845493
def b2_n196 : Box := setCoordL b2_n194 3 393216
def b2_n197 : Box := setCoordR b2_n194 3 393216
def b2_n198 : Box := setCoordL b2_n196 2 1864704
def b2_n199 : Box := setCoordR b2_n196 2 1864704
def b2_n200 : Box := setCoordL b2_n198 3 294912
def b2_n201 : Box := setCoordR b2_n198 3 294912
def b2_n202 : Box := setCoordL b2_n200 10 11224640
def b2_n203 : Box := setCoordR b2_n200 10 11224640
def b2_n204 : Box := setCoordL b2_n202 0 1719664
def b2_n205 : Box := setCoordR b2_n202 0 1719664
def b2_n206 : Box := setCoordL b2_n204 5 10803200
def b2_n207 : Box := setCoordR b2_n204 5 10803200
def b2_n208 : Box := setCoordL b2_n206 5 8936960
def b2_n209 : Box := setCoordR b2_n206 5 8936960
def b2_n210 : Box := setCoordL b2_n209 0 1530920
def b2_n211 : Box := setCoordR b2_n209 0 1530920
def b2_n212 : Box := setCoordL b2_n193 0 1845493
def b2_n213 : Box := setCoordR b2_n193 0 1845493
def b2_n214 : Box := setCoordL b2_n212 4 (-1569792)
def b2_n215 : Box := setCoordR b2_n212 4 (-1569792)
def b2_n216 : Box := setCoordL b2_n215 3 393216
def b2_n217 : Box := setCoordR b2_n215 3 393216
def b2_n218 : Box := setCoordL b2_n216 2 1864704
def b2_n219 : Box := setCoordR b2_n216 2 1864704
def b2_n220 : Box := setCoordL b2_n218 10 11224640
def b2_n221 : Box := setCoordR b2_n218 10 11224640
def b2_n222 : Box := setCoordL b2_n220 8 248832
def b2_n223 : Box := setCoordR b2_n220 8 248832
def b2_n224 : Box := setCoordL b2_n222 0 1468006
def b2_n225 : Box := setCoordR b2_n222 0 1468006
def b2_n226 : Box := setCoordL b2_n225 5 9144320
def b2_n227 : Box := setCoordR b2_n225 5 9144320
def b2_n228 : Box := setCoordL b2_n227 1 1703936
def b2_n229 : Box := setCoordR b2_n227 1 1703936
def b2_n230 : Box := setCoordL b2_n228 5 11010560
def b2_n231 : Box := setCoordR b2_n228 5 11010560
def b2_n232 : Box := setCoordL b2_n230 1 1409024
def b2_n233 : Box := setCoordR b2_n230 1 1409024
def b2_n234 : Box := setCoordL b2_n232 0 1656749
def b2_n235 : Box := setCoordR b2_n232 0 1656749
def b2_n236 : Box := setCoordL b2_n187 6 1916928
def b2_n237 : Box := setCoordR b2_n187 6 1916928
def b2_n238 : Box := setCoordL b2_n236 8 442368
def b2_n239 : Box := setCoordR b2_n236 8 442368
def b2_n240 : Box := setCoordL b2_n238 3 393216
def b2_n241 : Box := setCoordR b2_n238 3 393216
def b2_n242 : Box := setCoordL b2_n240 1 524288
def b2_n243 : Box := setCoordR b2_n240 1 524288
def b2_n244 : Box := setCoordL b2_n242 3 294912
def b2_n245 : Box := setCoordR b2_n242 3 294912
def b2_n246 : Box := setCoordL b2_n244 0 1845493
def b2_n247 : Box := setCoordR b2_n244 0 1845493
def b2_n248 : Box := setCoordL b2_n246 9 (-1569792)
def b2_n249 : Box := setCoordR b2_n246 9 (-1569792)
def b2_n250 : Box := setCoordL b2_n249 8 331776
def b2_n251 : Box := setCoordR b2_n249 8 331776
def b2_n252 : Box := setCoordL b2_n250 2 1864704
def b2_n253 : Box := setCoordR b2_n250 2 1864704
def b2_n254 : Box := setCoordL b2_n252 3 221184
def b2_n255 : Box := setCoordR b2_n252 3 221184
def b2_n256 : Box := setCoordL b2_n254 10 11224640
def b2_n257 : Box := setCoordR b2_n254 10 11224640
def b2_n258 : Box := setCoordL b2_n256 6 1585152
def b2_n259 : Box := setCoordR b2_n256 6 1585152
def b2_n260 : Box := setCoordL b2_n258 4 (-1569792)
def b2_n261 : Box := setCoordR b2_n258 4 (-1569792)
def b2_n262 : Box := setCoordL b2_n261 9 (-1009920)
def b2_n263 : Box := setCoordR b2_n261 9 (-1009920)
def b2_n264 : Box := setCoordL b2_n262 6 1336320
def b2_n265 : Box := setCoordR b2_n262 6 1336320
def b2_n266 : Box := setCoordL b2_n264 0 1468006
def b2_n267 : Box := setCoordR b2_n264 0 1468006
def b2_n268 : Box := setCoordL b2_n267 0 1656749
def b2_n269 : Box := setCoordR b2_n267 0 1656749
def b2_n270 : Box := setCoordL b2_n243 0 1509949
def b2_n271 : Box := setCoordR b2_n243 0 1509949
def b2_n272 : Box := setCoordL b2_n271 5 9144320
def b2_n273 : Box := setCoordR b2_n271 5 9144320
def b2_n274 : Box := setCoordL b2_n273 10 9824960
def b2_n275 : Box := setCoordR b2_n273 10 9824960
def b2_n276 : Box := setCoordL b2_n275 4 (-1569792)
def b2_n277 : Box := setCoordR b2_n275 4 (-1569792)
def b2_n278 : Box := setCoordL b2_n277 9 (-1569792)
def b2_n279 : Box := setCoordR b2_n277 9 (-1569792)
def b2_n280 : Box := setCoordL b2_n279 9 (-1009920)
def b2_n281 : Box := setCoordR b2_n279 9 (-1009920)
def b2_n282 : Box := setCoordL b2_n280 1 1703936
def b2_n283 : Box := setCoordR b2_n280 1 1703936
def b2_n284 : Box := setCoordL b2_n282 6 1585152
def b2_n285 : Box := setCoordR b2_n282 6 1585152
def b2_n286 : Box := setCoordL b2_n284 4 (-1383168)
def b2_n287 : Box := setCoordR b2_n284 4 (-1383168)
def b2_n288 : Box := setCoordL b2_n287 6 1336320
def b2_n289 : Box := setCoordR b2_n287 6 1336320
def b2_n290 : Box := setCoordL b2_n288 0 1635778
def b2_n291 : Box := setCoordR b2_n288 0 1635778
def b2_n292 : Box := setCoordL b2_n291 9 (-1289856)
def b2_n293 : Box := setCoordR b2_n291 9 (-1289856)
def b2_n294 : Box := setCoordL b2_n179 9 (-76800)
def b2_n295 : Box := setCoordR b2_n179 9 (-76800)
def b2_n296 : Box := setCoordL b2_n294 8 589824
def b2_n297 : Box := setCoordR b2_n294 8 589824
def b2_n298 : Box := setCoordL b2_n296 3 262144
def b2_n299 : Box := setCoordR b2_n296 3 262144
def b2_n300 : Box := setCoordL b2_n298 4 (-1569792)
def b2_n301 : Box := setCoordR b2_n298 4 (-1569792)
def b2_n302 : Box := setCoordL b2_n301 9 (-263424)
def b2_n303 : Box := setCoordR b2_n301 9 (-263424)
def b2_n304 : Box := setCoordL b2_n302 8 294912
def b2_n305 : Box := setCoordR b2_n302 8 294912
def b2_n306 : Box := setCoordL b2_n304 4 (-1383168)
def b2_n307 : Box := setCoordR b2_n304 4 (-1383168)
def b2_n308 : Box := setCoordL b2_n307 7 2224128
def b2_n309 : Box := setCoordR b2_n307 7 2224128
def b2_n310 : Box := setCoordL b2_n308 9 (-403392)
def b2_n311 : Box := setCoordR b2_n308 9 (-403392)
def b2_n312 : Box := setCoordL b2_n310 9 (-508368)
def b2_n313 : Box := setCoordR b2_n310 9 (-508368)
def b2_n314 : Box := setCoordL b2_n312 6 1769472
def b2_n315 : Box := setCoordR b2_n312 6 1769472
def b2_n316 : Box := setCoordL b2_n314 1 1572864
def b2_n317 : Box := setCoordR b2_n314 1 1572864
def b2_n318 : Box := setCoordL b2_n316 5 10803200
def b2_n319 : Box := setCoordR b2_n316 5 10803200
def b2_n320 : Box := setCoordL b2_n318 6 1327104
def b2_n321 : Box := setCoordR b2_n318 6 1327104
def b2_n322 : Box := setCoordL b2_n320 1 1179648
def b2_n323 : Box := setCoordR b2_n320 1 1179648
def b2_n324 : Box := setCoordL b2_n322 10 11224640
def b2_n325 : Box := setCoordR b2_n322 10 11224640
def b2_n326 : Box := setCoordL b2_n324 9 (-665832)
def b2_n327 : Box := setCoordR b2_n324 9 (-665832)
def b2_n328 : Box := setCoordL b2_n295 6 589824
def b2_n329 : Box := setCoordR b2_n295 6 589824
def b2_n330 : Box := setCoordL b2_n328 9 483072
def b2_n331 : Box := setCoordR b2_n328 9 483072
def b2_n332 : Box := setCoordL b2_n331 8 589824
def b2_n333 : Box := setCoordR b2_n331 8 589824
def b2_n334 : Box := setCoordL b2_n332 3 786432
def b2_n335 : Box := setCoordR b2_n332 3 786432
def b2_n336 : Box := setCoordL b2_n334 8 442368
def b2_n337 : Box := setCoordR b2_n334 8 442368
def b2_n338 : Box := setCoordL b2_n336 8 331776
def b2_n339 : Box := setCoordR b2_n336 8 331776
def b2_n340 : Box := setCoordL b2_n338 7 2224128
def b2_n341 : Box := setCoordR b2_n338 7 2224128
def b2_n342 : Box := setCoordL b2_n340 1 524288
def b2_n343 : Box := setCoordR b2_n340 1 524288
def b2_n344 : Box := setCoordL b2_n342 3 393216
def b2_n345 : Box := setCoordR b2_n342 3 393216
def b2_n346 : Box := setCoordL b2_n344 3 294912
def b2_n347 : Box := setCoordR b2_n344 3 294912
def b2_n348 : Box := setCoordL b2_n346 0 1845493
def b2_n349 : Box := setCoordR b2_n346 0 1845493
def b2_n350 : Box := setCoordL b2_n348 2 1864704
def b2_n351 : Box := setCoordR b2_n348 2 1864704
def b2_n352 : Box := setCoordL b2_n350 0 1468006
def b2_n353 : Box := setCoordR b2_n350 0 1468006
def b2_n354 : Box := setCoordL b2_n353 5 9144320
def b2_n355 : Box := setCoordR b2_n353 5 9144320
def b2_n356 : Box := setCoordL b2_n355 0 1656749
def b2_n357 : Box := setCoordR b2_n355 0 1656749
def b2_n358 : Box := setCoordL b2_n343 0 1845493
def b2_n359 : Box := setCoordR b2_n343 0 1845493
def b2_n360 : Box := setCoordL b2_n358 4 (-1569792)
def b2_n361 : Box := setCoordR b2_n358 4 (-1569792)
def b2_n362 : Box := setCoordL b2_n361 10 11224640
def b2_n363 : Box := setCoordR b2_n361 10 11224640
def b2_n364 : Box := setCoordL b2_n362 0 1468006
def b2_n365 : Box := setCoordR b2_n362 0 1468006
def b2_n366 : Box := setCoordL b2_n365 5 9144320
def b2_n367 : Box := setCoordR b2_n365 5 9144320
def b2_n368 : Box := setCoordL b2_n367 1 1703936
def b2_n369 : Box := setCoordR b2_n367 1 1703936
def b2_n370 : Box := setCoordL b2_n368 5 11010560
def b2_n371 : Box := setCoordR b2_n368 5 11010560
def b2_n372 : Box := setCoordL b2_n370 10 9650000
def b2_n373 : Box := setCoordR b2_n370 10 9650000
def b2_n374 : Box := setCoordL b2_n373 3 589824
def b2_n375 : Box := setCoordR b2_n373 3 589824
def b2_n376 : Box := setCoordL b2_n374 0 1562377
def b2_n377 : Box := setCoordR b2_n374 0 1562377
def b2_n378 : Box := setCoordL b2_n377 1 1114112
def b2_n379 : Box := setCoordR b2_n377 1 1114112
def b2_n380 : Box := setCoordL b2_n329 1 524288
def b2_n381 : Box := setCoordR b2_n329 1 524288
def b2_n382 : Box := setCoordL b2_n380 3 524288
def b2_n383 : Box := setCoordR b2_n380 3 524288
def b2_n384 : Box := setCoordL b2_n382 3 393216
def b2_n385 : Box := setCoordR b2_n382 3 393216
def b2_n386 : Box := setCoordL b2_n384 3 294912
def b2_n387 : Box := setCoordR b2_n384 3 294912
def b2_n388 : Box := setCoordL b2_n386 9 483072
def b2_n389 : Box := setCoordR b2_n386 9 483072
def b2_n390 : Box := setCoordL b2_n388 6 1032192
def b2_n391 : Box := setCoordR b2_n388 6 1032192
def b2_n392 : Box := setCoordL b2_n391 6 2027520
def b2_n393 : Box := setCoordR b2_n391 6 2027520
def b2_n394 : Box := setCoordL b2_n392 5 9144320
def b2_n395 : Box := setCoordR b2_n392 5 9144320
def b2_n396 : Box := setCoordL b2_n395 0 1677721
def b2_n397 : Box := setCoordR b2_n395 0 1677721
def b2_n398 : Box := setCoordL b2_n389 7 2224128
def b2_n399 : Box := setCoordR b2_n389 7 2224128
def b2_n400 : Box := setCoordL b2_n398 0 1845493
def b2_n401 : Box := setCoordR b2_n398 0 1845493
def b2_n402 : Box := setCoordL b2_n400 9 1742784
def b2_n403 : Box := setCoordR b2_n400 9 1742784
def b2_n404 : Box := setCoordL b2_n402 2 1864704
def b2_n405 : Box := setCoordR b2_n402 2 1864704
def b2_n406 : Box := setCoordL b2_n404 6 1916928
def b2_n407 : Box := setCoordR b2_n404 6 1916928
def b2_n408 : Box := setCoordL b2_n406 0 1468006
def b2_n409 : Box := setCoordR b2_n406 0 1468006
def b2_n410 : Box := setCoordL b2_n409 5 9144320
def b2_n411 : Box := setCoordR b2_n409 5 9144320
def b2_n412 : Box := setCoordL b2_n411 5 11010560
def b2_n413 : Box := setCoordR b2_n411 5 11010560
def b2_n414 : Box := setCoordL b2_n412 8 884736
def b2_n415 : Box := setCoordR b2_n412 8 884736
def b2_n416 : Box := setCoordL b2_n414 2 1304832
def b2_n417 : Box := setCoordR b2_n414 2 1304832
def b2_n418 : Box := setCoordL b2_n417 0 1562377
def b2_n419 : Box := setCoordR b2_n417 0 1562377
def b2_n420 : Box := setCoordL b2_n419 10 9824960
def b2_n421 : Box := setCoordR b2_n419 10 9824960
def b2_n422 : Box := setCoordL b2_n421 6 1585152
def b2_n423 : Box := setCoordR b2_n421 6 1585152
def b2_n424 : Box := setCoordL b2_n422 0 1703935
def b2_n425 : Box := setCoordR b2_n422 0 1703935
def b2_n426 : Box := setCoordL b2_n381 7 2224128
def b2_n427 : Box := setCoordR b2_n381 7 2224128
def b2_n428 : Box := setCoordL b2_n426 9 483072
def b2_n429 : Box := setCoordR b2_n426 9 483072
def b2_n430 : Box := setCoordL b2_n428 6 1032192
def b2_n431 : Box := setCoordR b2_n428 6 1032192
def b2_n432 : Box := setCoordL b2_n431 0 1677721
def b2_n433 : Box := setCoordR b2_n431 0 1677721
def b2_n434 : Box := setCoordL b2_n429 6 1032192
def b2_n435 : Box := setCoordR b2_n429 6 1032192
def b2_n436 : Box := setCoordL b2_n434 8 589824
def b2_n437 : Box := setCoordR b2_n434 8 589824
def b2_n438 : Box := setCoordL b2_n436 0 1845493
def b2_n439 : Box := setCoordR b2_n436 0 1845493
def b2_n440 : Box := setCoordL b2_n438 9 1742784
def b2_n441 : Box := setCoordR b2_n438 9 1742784
def b2_n442 : Box := setCoordL b2_n440 3 786432
def b2_n443 : Box := setCoordR b2_n440 3 786432
def b2_n444 : Box := setCoordL b2_n442 4 (-1569792)
def b2_n445 : Box := setCoordR b2_n442 4 (-1569792)
def b2_n446 : Box := setCoordL b2_n445 0 1468006
def b2_n447 : Box := setCoordR b2_n445 0 1468006
def b2_n448 : Box := setCoordL b2_n447 5 9144320
def b2_n449 : Box := setCoordR b2_n447 5 9144320
def b2_n450 : Box := setCoordL b2_n449 1 1703936
def b2_n451 : Box := setCoordR b2_n449 1 1703936
def b2_n452 : Box := setCoordL b2_n450 5 11010560
def b2_n453 : Box := setCoordR b2_n450 5 11010560
def b2_n454 : Box := setCoordL b2_n452 0 1562377
def b2_n455 : Box := setCoordR b2_n452 0 1562377
def b2_n456 : Box := setCoordL b2_n455 0 1703935
def b2_n457 : Box := setCoordR b2_n455 0 1703935
def b2_n458 : Box := setCoordL b2_n435 9 1742784
def b2_n459 : Box := setCoordR b2_n435 9 1742784
def b2_n460 : Box := setCoordL b2_n458 0 1509949
def b2_n461 : Box := setCoordR b2_n458 0 1509949
def b2_n462 : Box := setCoordL b2_n461 5 9144320
def b2_n463 : Box := setCoordR b2_n461 5 9144320
def b2_n464 : Box := setCoordL b2_n463 2 1367040
def b2_n465 : Box := setCoordR b2_n463 2 1367040
def b2_n466 : Box := setCoordL b2_n465 7 1477632
def b2_n467 : Box := setCoordR b2_n465 7 1477632
def b2_n468 : Box := setCoordL b2_n467 10 9824960
def b2_n469 : Box := setCoordR b2_n467 10 9824960
def b2_n470 : Box := setCoordL b2_n469 0 1635778
def b2_n471 : Box := setCoordR b2_n469 0 1635778
def b2_n472 : Box := setCoordL b2_n471 1 1703936
def b2_n473 : Box := setCoordR b2_n471 1 1703936
def b2_n474 : Box := setCoordL b2_n472 6 2027520
def b2_n475 : Box := setCoordR b2_n472 6 2027520
def b2_n476 : Box := setCoordL b2_n474 5 9766400
def b2_n477 : Box := setCoordR b2_n474 5 9766400
def b2_n478 : Box := setCoordL b2_n477 1 1409024
def b2_n479 : Box := setCoordR b2_n477 1 1409024
def b2_n480 : Box := setCoordL b2_n478 0 1824522
def b2_n481 : Box := setCoordR b2_n478 0 1824522
def b2_n482 : Box := setCoordL b2_n173 9 (-823296)
def b2_n483 : Box := setCoordR b2_n173 9 (-823296)
def b2_n484 : Box := setCoordL b2_n482 10 11924480
def b2_n485 : Box := setCoordR b2_n482 10 11924480
def b2_n486 : Box := setCoordL b2_n484 10 9125120
def b2_n487 : Box := setCoordR b2_n484 10 9125120
def b2_n488 : Box := setCoordL b2_n487 7 2224128
def b2_n489 : Box := setCoordR b2_n487 7 2224128
def b2_n490 : Box := setCoordL b2_n488 4 (-76800)
def b2_n491 : Box := setCoordR b2_n488 4 (-76800)
def b2_n492 : Box := setCoordL b2_n490 8 589824
def b2_n493 : Box := setCoordR b2_n490 8 589824
def b2_n494 : Box := setCoordL b2_n492 9 (-1569792)
def b2_n495 : Box := setCoordR b2_n492 9 (-1569792)
def b2_n496 : Box := setCoordL b2_n495 3 786432
def b2_n497 : Box := setCoordR b2_n495 3 786432
def b2_n498 : Box := setCoordL b2_n496 9 (-1383168)
def b2_n499 : Box := setCoordR b2_n496 9 (-1383168)
def b2_n500 : Box := setCoordL b2_n499 3 589824
def b2_n501 : Box := setCoordR b2_n499 3 589824
def b2_n502 : Box := setCoordL b2_n500 9 (-1243200)
def b2_n503 : Box := setCoordR b2_n500 9 (-1243200)
def b2_n504 : Box := setCoordL b2_n503 3 442368
def b2_n505 : Box := setCoordR b2_n503 3 442368
def b2_n506 : Box := setCoordL b2_n504 4 (-450048)
def b2_n507 : Box := setCoordR b2_n504 4 (-450048)
def b2_n508 : Box := setCoordL b2_n506 8 442368
def b2_n509 : Box := setCoordR b2_n506 8 442368
def b2_n510 : Box := setCoordL b2_n508 3 331776
def b2_n511 : Box := setCoordR b2_n508 3 331776
def b2_n512 : Box := setCoordL b2_n510 8 331776
def b2_n513 : Box := setCoordR b2_n510 8 331776
def b2_n514 : Box := setCoordL b2_n512 9 (-1138224)
def b2_n515 : Box := setCoordR b2_n512 9 (-1138224)
def b2_n516 : Box := setCoordL b2_n515 5 9144320
def b2_n517 : Box := setCoordR b2_n515 5 9144320
def b2_n518 : Box := setCoordL b2_n517 4 (-543360)
def b2_n519 : Box := setCoordR b2_n517 4 (-543360)
def b2_n520 : Box := setCoordL b2_n518 3 248832
def b2_n521 : Box := setCoordR b2_n518 3 248832
def b2_n522 : Box := setCoordL b2_n520 8 248832
def b2_n523 : Box := setCoordR b2_n520 8 248832
def b2_n524 : Box := setCoordL b2_n522 9 (-1059492)
def b2_n525 : Box := setCoordR b2_n522 9 (-1059492)
def b2_n526 : Box := setCoordL b2_n525 4 (-613344)
def b2_n527 : Box := setCoordR b2_n525 4 (-613344)
def b2_n528 : Box := setCoordL b2_n526 6 1769472
def b2_n529 : Box := setCoordR b2_n526 6 1769472
def b2_n530 : Box := setCoordL b2_n528 0 1509949
def b2_n531 : Box := setCoordR b2_n528 0 1509949
def b2_n532 : Box := setCoordL b2_n531 1 1572864
def b2_n533 : Box := setCoordR b2_n531 1 1572864
def b2_n534 : Box := setCoordL b2_n532 6 1327104
def b2_n535 : Box := setCoordR b2_n532 6 1327104
def b2_n536 : Box := setCoordL b2_n534 10 9824960
def b2_n537 : Box := setCoordR b2_n534 10 9824960
def b2_n538 : Box := setCoordL b2_n537 2 1367040
def b2_n539 : Box := setCoordR b2_n537 2 1367040
def b2_n540 : Box := setCoordL b2_n539 1 1179648
def b2_n541 : Box := setCoordR b2_n539 1 1179648
def b2_n542 : Box := setCoordL b2_n540 5 11010560
def b2_n543 : Box := setCoordR b2_n540 5 11010560
def b2_n544 : Box := setCoordL b2_n542 6 995328
def b2_n545 : Box := setCoordR b2_n542 6 995328
def b2_n546 : Box := setCoordL b2_n544 9 (-941394)
def b2_n547 : Box := setCoordR b2_n544 9 (-941394)
def b2_n548 : Box := setCoordL b2_n491 6 589824
def b2_n549 : Box := setCoordR b2_n491 6 589824
def b2_n550 : Box := setCoordL b2_n548 8 589824
def b2_n551 : Box := setCoordR b2_n548 8 589824
def b2_n552 : Box := setCoordL b2_n550 8 442368
def b2_n553 : Box := setCoordR b2_n550 8 442368
def b2_n554 : Box := setCoordL b2_n552 8 331776
def b2_n555 : Box := setCoordR b2_n552 8 331776
def b2_n556 : Box := setCoordL b2_n554 1 524288
def b2_n557 : Box := setCoordR b2_n554 1 524288
def b2_n558 : Box := setCoordL b2_n556 4 483072
def b2_n559 : Box := setCoordR b2_n556 4 483072
def b2_n560 : Box := setCoordL b2_n559 3 524288
def b2_n561 : Box := setCoordR b2_n559 3 524288
def b2_n562 : Box := setCoordL b2_n560 0 1845493
def b2_n563 : Box := setCoordR b2_n560 0 1845493
def b2_n564 : Box := setCoordL b2_n562 3 393216
def b2_n565 : Box := setCoordR b2_n562 3 393216
def b2_n566 : Box := setCoordL b2_n564 3 294912
def b2_n567 : Box := setCoordR b2_n564 3 294912
def b2_n568 : Box := setCoordL b2_n566 10 11224640
def b2_n569 : Box := setCoordR b2_n566 10 11224640
def b2_n570 : Box := setCoordL b2_n568 0 1719664
def b2_n571 : Box := setCoordR b2_n568 0 1719664
def b2_n572 : Box := setCoordL b2_n570 5 10803200
def b2_n573 : Box := setCoordR b2_n570 5 10803200
def b2_n574 : Box := setCoordL b2_n572 4 1742784
def b2_n575 : Box := setCoordR b2_n572 4 1742784
def b2_n576 : Box := setCoordL b2_n574 5 8936960
def b2_n577 : Box := setCoordR b2_n574 5 8936960
def b2_n578 : Box := setCoordL b2_n577 0 1530920
def b2_n579 : Box := setCoordR b2_n577 0 1530920
def b2_n580 : Box := setCoordL b2_n557 0 1845493
def b2_n581 : Box := setCoordR b2_n557 0 1845493
def b2_n582 : Box := setCoordL b2_n580 4 1602816
def b2_n583 : Box := setCoordR b2_n580 4 1602816
def b2_n584 : Box := setCoordL b2_n582 10 11224640
def b2_n585 : Box := setCoordR b2_n582 10 11224640
def b2_n586 : Box := setCoordL b2_n584 0 1719664
def b2_n587 : Box := setCoordR b2_n584 0 1719664
def b2_n588 : Box := setCoordL b2_n586 5 10803200
def b2_n589 : Box := setCoordR b2_n586 5 10803200
def b2_n590 : Box := setCoordL b2_n588 1 1703936
def b2_n591 : Box := setCoordR b2_n588 1 1703936
def b2_n592 : Box := setCoordL b2_n590 5 8936960
def b2_n593 : Box := setCoordR b2_n590 5 8936960
def b2_n594 : Box := setCoordL b2_n593 0 1625292
def b2_n595 : Box := setCoordR b2_n593 0 1625292
def b2_n596 : Box := setCoordL b2_n594 10 10699760
def b2_n597 : Box := setCoordR b2_n594 10 10699760
def b2_n598 : Box := setCoordL b2_n596 0 1483734
def b2_n599 : Box := setCoordR b2_n596 0 1483734
def b2_n600 : Box := setCoordL b2_n549 1 524288
def b2_n601 : Box := setCoordR b2_n549 1 524288
def b2_n602 : Box := setCoordL b2_n600 4 483072
def b2_n603 : Box := setCoordR b2_n600 4 483072
def b2_n604 : Box := setCoordL b2_n603 8 884736
def b2_n605 : Box := setCoordR b2_n603 8 884736
def b2_n606 : Box := setCoordL b2_n604 3 524288
def b2_n607 : Box := setCoordR b2_n604 3 524288
def b2_n608 : Box := setCoordL b2_n606 3 393216
def b2_n609 : Box := setCoordR b2_n606 3 393216
def b2_n610 : Box := setCoordL b2_n608 3 294912
def b2_n611 : Box := setCoordR b2_n608 3 294912
def b2_n612 : Box := setCoordL b2_n610 8 663552
def b2_n613 : Box := setCoordR b2_n610 8 663552
def b2_n614 : Box := setCoordL b2_n612 0 1845493
def b2_n615 : Box := setCoordR b2_n612 0 1845493
def b2_n616 : Box := setCoordL b2_n614 6 1916928
def b2_n617 : Box := setCoordR b2_n614 6 1916928
def b2_n618 : Box := setCoordL b2_n616 0 1468006
def b2_n619 : Box := setCoordR b2_n616 0 1468006
def b2_n620 : Box := setCoordL b2_n619 5 9144320
def b2_n621 : Box := setCoordR b2_n619 5 9144320
def b2_n622 : Box := setCoordL b2_n621 4 1742784
def b2_n623 : Box := setCoordR b2_n621 4 1742784
def b2_n624 : Box := setCoordL b2_n622 5 11010560
def b2_n625 : Box := setCoordR b2_n622 5 11010560
def b2_n626 : Box := setCoordL b2_n624 0 1562377
def b2_n627 : Box := setCoordR b2_n624 0 1562377
def b2_n628 : Box := setCoordL b2_n627 10 9824960
def b2_n629 : Box := setCoordR b2_n627 10 9824960
def b2_n630 : Box := setCoordL b2_n629 6 1585152
def b2_n631 : Box := setCoordR b2_n629 6 1585152
def b2_n632 : Box := setCoordL b2_n630 0 1703935
def b2_n633 : Box := setCoordR b2_n630 0 1703935
def b2_n634 : Box := setCoordL b2_n601 4 483072
def b2_n635 : Box := setCoordR b2_n601 4 483072
def b2_n636 : Box := setCoordL b2_n634 8 589824
def b2_n637 : Box := setCoordR b2_n634 8 589824
def b2_n638 : Box := setCoordL b2_n636 3 262144
def b2_n639 : Box := setCoordR b2_n636 3 262144
def b2_n640 : Box := setCoordL b2_n639 9 (-1569792)
def b2_n641 : Box := setCoordR b2_n639 9 (-1569792)
def b2_n642 : Box := setCoordL b2_n641 1 917504
def b2_n643 : Box := setCoordR b2_n641 1 917504
def b2_n644 : Box := setCoordL b2_n643 0 1677721
def b2_n645 : Box := setCoordR b2_n643 0 1677721
def b2_n646 : Box := setCoordL b2_n635 6 1032192
def b2_n647 : Box := setCoordR b2_n635 6 1032192
def b2_n648 : Box := setCoordL b2_n646 8 589824
def b2_n649 : Box := setCoordR b2_n646 8 589824
def b2_n650 : Box := setCoordL b2_n648 0 1845493
def b2_n651 : Box := setCoordR b2_n648 0 1845493
def b2_n652 : Box := setCoordL b2_n650 4 1742784
def b2_n653 : Box := setCoordR b2_n650 4 1742784
def b2_n654 : Box := setCoordL b2_n652 10 11224640
def b2_n655 : Box := setCoordR b2_n652 10 11224640
def b2_n656 : Box := setCoordL b2_n654 1 1703936
def b2_n657 : Box := setCoordR b2_n654 1 1703936
def b2_n658 : Box := setCoordL b2_n656 0 1719664
def b2_n659 : Box := setCoordR b2_n656 0 1719664
def b2_n660 : Box := setCoordL b2_n658 5 10803200
def b2_n661 : Box := setCoordR b2_n658 5 10803200
def b2_n662 : Box := setCoordL b2_n660 5 8936960
def b2_n663 : Box := setCoordR b2_n660 5 8936960
def b2_n664 : Box := setCoordL b2_n663 4 1427856
def b2_n665 : Box := setCoordR b2_n663 4 1427856
def b2_n666 : Box := setCoordL b2_n664 3 786432
def b2_n667 : Box := setCoordR b2_n664 3 786432
def b2_n668 : Box := setCoordL b2_n666 9 (-1569792)
def b2_n669 : Box := setCoordR b2_n666 9 (-1569792)
def b2_n670 : Box := setCoordL b2_n669 4 719268
def b2_n671 : Box := setCoordR b2_n669 4 719268
def b2_n672 : Box := setCoordL b2_n671 0 1436548
def b2_n673 : Box := setCoordR b2_n671 0 1436548
def b2_n674 : Box := setCoordL b2_n673 0 1578106
def b2_n675 : Box := setCoordR b2_n673 0 1578106
def b2_n676 : Box := setCoordL b2_n647 9 (-1569792)
def b2_n677 : Box := setCoordR b2_n647 9 (-1569792)
def b2_n678 : Box := setCoordL b2_n677 0 1509949
def b2_n679 : Box := setCoordR b2_n677 0 1509949
def b2_n680 : Box := setCoordL b2_n679 5 9144320
def b2_n681 : Box := setCoordR b2_n679 5 9144320
def b2_n682 : Box := setCoordL b2_n681 2 1367040
def b2_n683 : Box := setCoordR b2_n681 2 1367040
def b2_n684 : Box := setCoordL b2_n683 7 1477632
def b2_n685 : Box := setCoordR b2_n683 7 1477632
def b2_n686 : Box := setCoordL b2_n685 4 1742784
def b2_n687 : Box := setCoordR b2_n685 4 1742784
def b2_n688 : Box := setCoordL b2_n686 10 9824960
def b2_n689 : Box := setCoordR b2_n686 10 9824960
def b2_n690 : Box := setCoordL b2_n689 0 1635778
def b2_n691 : Box := setCoordR b2_n689 0 1635778
def b2_n692 : Box := setCoordL b2_n691 1 1703936
def b2_n693 : Box := setCoordR b2_n691 1 1703936
def b2_n694 : Box := setCoordL b2_n692 6 2027520
def b2_n695 : Box := setCoordR b2_n692 6 2027520
def b2_n696 : Box := setCoordL b2_n694 5 9766400
def b2_n697 : Box := setCoordR b2_n694 5 9766400
def b2_n698 : Box := setCoordL b2_n697 1 1409024
def b2_n699 : Box := setCoordR b2_n697 1 1409024
def b2_n700 : Box := setCoordL b2_n698 0 1824522
def b2_n701 : Box := setCoordR b2_n698 0 1824522
def b2_n702 : Box := setCoordL b2_n483 4 (-76800)
def b2_n703 : Box := setCoordR b2_n483 4 (-76800)
def b2_n704 : Box := setCoordL b2_n702 10 11924480
def b2_n705 : Box := setCoordR b2_n702 10 11924480
def b2_n706 : Box := setCoordL b2_n704 10 9125120
def b2_n707 : Box := setCoordR b2_n704 10 9125120
def b2_n708 : Box := setCoordL b2_n707 9 (-76800)
def b2_n709 : Box := setCoordR b2_n707 9 (-76800)
def b2_n710 : Box := setCoordL b2_n708 7 2224128
def b2_n711 : Box := setCoordR b2_n708 7 2224128
def b2_n712 : Box := setCoordL b2_n710 6 589824
def b2_n713 : Box := setCoordR b2_n710 6 589824
def b2_n714 : Box := setCoordL b2_n712 5 9144320
def b2_n715 : Box := setCoordR b2_n712 5 9144320
def b2_n716 : Box := setCoordL b2_n715 8 589824
def b2_n717 : Box := setCoordR b2_n715 8 589824
def b2_n718 : Box := setCoordL b2_n716 3 786432
def b2_n719 : Box := setCoordR b2_n716 3 786432
def b2_n720 : Box := setCoordL b2_n718 8 442368
def b2_n721 : Box := setCoordR b2_n718 8 442368
def b2_n722 : Box := setCoordL b2_n720 8 331776
def b2_n723 : Box := setCoordR b2_n720 8 331776
def b2_n724 : Box := setCoordL b2_n722 1 524288
def b2_n725 : Box := setCoordR b2_n722 1 524288
def b2_n726 : Box := setCoordL b2_n724 3 393216
def b2_n727 : Box := setCoordR b2_n724 3 393216
def b2_n728 : Box := setCoordL b2_n726 0 1509949
def b2_n729 : Box := setCoordR b2_n726 0 1509949
def b2_n730 : Box := setCoordL b2_n729 0 1761607
def b2_n731 : Box := setCoordR b2_n729 0 1761607
def b2_n732 : Box := setCoordL b2_n725 0 1509949
def b2_n733 : Box := setCoordR b2_n725 0 1509949
def b2_n734 : Box := setCoordL b2_n733 10 9824960
def b2_n735 : Box := setCoordR b2_n733 10 9824960
def b2_n736 : Box := setCoordL b2_n735 5 9766400
def b2_n737 : Box := setCoordR b2_n735 5 9766400
def b2_n738 : Box := setCoordL b2_n737 0 1887436
def b2_n739 : Box := setCoordR b2_n737 0 1887436
def b2_n740 : Box := setCoordL b2_n738 0 1698692
def b2_n741 : Box := setCoordR b2_n738 0 1698692
def b2_n742 : Box := setCoordL b2_n713 1 524288
def b2_n743 : Box := setCoordR b2_n713 1 524288
def b2_n744 : Box := setCoordL b2_n742 8 884736
def b2_n745 : Box := setCoordR b2_n742 8 884736
def b2_n746 : Box := setCoordL b2_n744 3 524288
def b2_n747 : Box := setCoordR b2_n744 3 524288
def b2_n748 : Box := setCoordL b2_n746 3 393216
def b2_n749 : Box := setCoordR b2_n746 3 393216
def b2_n750 : Box := setCoordL b2_n748 3 294912
def b2_n751 : Box := setCoordR b2_n748 3 294912
def b2_n752 : Box := setCoordL b2_n750 0 1845493
def b2_n753 : Box := setCoordR b2_n750 0 1845493
def b2_n754 : Box := setCoordL b2_n752 6 1916928
def b2_n755 : Box := setCoordR b2_n752 6 1916928
def b2_n756 : Box := setCoordL b2_n754 5 9144320
def b2_n757 : Box := setCoordR b2_n754 5 9144320
def b2_n758 : Box := setCoordL b2_n757 2 1864704
def b2_n759 : Box := setCoordR b2_n757 2 1864704
def b2_n760 : Box := setCoordL b2_n758 10 11224640
def b2_n761 : Box := setCoordR b2_n758 10 11224640
def b2_n762 : Box := setCoordL b2_n760 0 1719664
def b2_n763 : Box := setCoordR b2_n760 0 1719664
def b2_n764 : Box := setCoordL b2_n762 5 11010560
def b2_n765 : Box := setCoordR b2_n762 5 11010560
def b2_n766 : Box := setCoordL b2_n764 8 663552
def b2_n767 : Box := setCoordR b2_n764 8 663552
def b2_n768 : Box := setCoordL b2_n766 8 497664
def b2_n769 : Box := setCoordR b2_n766 8 497664
def b2_n770 : Box := setCoordL b2_n768 8 373248
def b2_n771 : Box := setCoordR b2_n768 8 373248
def b2_n772 : Box := setCoordL b2_n770 0 1436548
def b2_n773 : Box := setCoordR b2_n770 0 1436548
def b2_n774 : Box := setCoordL b2_n773 0 1578106
def b2_n775 : Box := setCoordR b2_n773 0 1578106
def b2_n776 : Box := setCoordL b2_n743 8 884736
def b2_n777 : Box := setCoordR b2_n743 8 884736
def b2_n778 : Box := setCoordL b2_n776 5 9144320
def b2_n779 : Box := setCoordR b2_n776 5 9144320
def b2_n780 : Box := setCoordL b2_n779 3 786432
def b2_n781 : Box := setCoordR b2_n779 3 786432
def b2_n782 : Box := setCoordL b2_n780 6 1032192
def b2_n783 : Box := setCoordR b2_n780 6 1032192
def b2_n784 : Box := setCoordL b2_n782 8 442368
def b2_n785 : Box := setCoordR b2_n782 8 442368
def b2_n786 : Box := setCoordL b2_n784 0 1845493
def b2_n787 : Box := setCoordR b2_n784 0 1845493
def b2_n788 : Box := setCoordL b2_n786 10 11224640
def b2_n789 : Box := setCoordR b2_n786 10 11224640
def b2_n790 : Box := setCoordL b2_n788 1 1703936
def b2_n791 : Box := setCoordR b2_n788 1 1703936
def b2_n792 : Box := setCoordL b2_n790 3 393216
def b2_n793 : Box := setCoordR b2_n790 3 393216
def b2_n794 : Box := setCoordL b2_n792 0 1468006
def b2_n795 : Box := setCoordR b2_n792 0 1468006
def b2_n796 : Box := setCoordL b2_n795 0 1656749
def b2_n797 : Box := setCoordR b2_n795 0 1656749
def b2_n798 : Box := setCoordL b2_n783 3 589824
def b2_n799 : Box := setCoordR b2_n783 3 589824
def b2_n800 : Box := setCoordL b2_n798 3 442368
def b2_n801 : Box := setCoordR b2_n798 3 442368
def b2_n802 : Box := setCoordL b2_n800 0 1509949
def b2_n803 : Box := setCoordR b2_n800 0 1509949
def b2_n804 : Box := setCoordL b2_n803 10 9824960
def b2_n805 : Box := setCoordR b2_n803 10 9824960
def b2_n806 : Box := setCoordL b2_n805 8 663552
def b2_n807 : Box := setCoordR b2_n805 8 663552
def b2_n808 : Box := setCoordL b2_n806 8 497664
def b2_n809 : Box := setCoordR b2_n806 8 497664
def b2_n810 : Box := setCoordL b2_n808 5 9766400
def b2_n811 : Box := setCoordR b2_n808 5 9766400
def b2_n812 : Box := setCoordL b2_n811 6 2027520
def b2_n813 : Box := setCoordR b2_n811 6 2027520
def b2_n814 : Box := setCoordL b2_n812 0 1635778
def b2_n815 : Box := setCoordR b2_n812 0 1635778
def b2_n816 : Box := setCoordL b2_n815 0 1824522
def b2_n817 : Box := setCoordR b2_n815 0 1824522
def b2_n818 : Box := setCoordL b2_n709 6 589824
def b2_n819 : Box := setCoordR b2_n709 6 589824
def b2_n820 : Box := setCoordL b2_n818 8 589824
def b2_n821 : Box := setCoordR b2_n818 8 589824
def b2_n822 : Box := setCoordL b2_n820 8 442368
def b2_n823 : Box := setCoordR b2_n820 8 442368
def b2_n824 : Box := setCoordL b2_n822 8 331776
def b2_n825 : Box := setCoordR b2_n822 8 331776
def b2_n826 : Box := setCoordL b2_n824 9 1602816
def b2_n827 : Box := setCoordR b2_n824 9 1602816
def b2_n828 : Box := setCoordL b2_n826 7 2224128
def b2_n829 : Box := setCoordR b2_n826 7 2224128
def b2_n830 : Box := setCoordL b2_n828 1 524288
def b2_n831 : Box := setCoordR b2_n828 1 524288
def b2_n832 : Box := setCoordL b2_n830 9 1182912
def b2_n833 : Box := setCoordR b2_n830 9 1182912
def b2_n834 : Box := setCoordL b2_n832 5 9144320
def b2_n835 : Box := setCoordR b2_n832 5 9144320
def b2_n836 : Box := setCoordL b2_n835 3 524288
def b2_n837 : Box := setCoordR b2_n835 3 524288
def b2_n838 : Box := setCoordL b2_n836 0 1509949
def b2_n839 : Box := setCoordR b2_n836 0 1509949
def b2_n840 : Box := setCoordL b2_n839 10 9824960
def b2_n841 : Box := setCoordR b2_n839 10 9824960
def b2_n842 : Box := setCoordL b2_n841 0 1635778
def b2_n843 : Box := setCoordR b2_n841 0 1635778
def b2_n844 : Box := setCoordL b2_n843 5 10388480
def b2_n845 : Box := setCoordR b2_n843 5 10388480
def b2_n846 : Box := setCoordL b2_n831 0 1845493
def b2_n847 : Box := setCoordR b2_n831 0 1845493
def b2_n848 : Box := setCoordL b2_n846 2 1864704
def b2_n849 : Box := setCoordR b2_n846 2 1864704
def b2_n850 : Box := setCoordL b2_n848 10 11224640
def b2_n851 : Box := setCoordR b2_n848 10 11224640
def b2_n852 : Box := setCoordL b2_n850 0 1719664
def b2_n853 : Box := setCoordR b2_n850 0 1719664
def b2_n854 : Box := setCoordL b2_n852 5 10803200
def b2_n855 : Box := setCoordR b2_n852 5 10803200
def b2_n856 : Box := setCoordL b2_n854 1 1703936
def b2_n857 : Box := setCoordR b2_n854 1 1703936
def b2_n858 : Box := setCoordL b2_n856 5 8936960
def b2_n859 : Box := setCoordR b2_n856 5 8936960
def b2_n860 : Box := setCoordL b2_n859 3 786432
def b2_n861 : Box := setCoordR b2_n859 3 786432
def b2_n862 : Box := setCoordL b2_n860 0 1625292
def b2_n863 : Box := setCoordR b2_n860 0 1625292
def b2_n864 : Box := setCoordL b2_n862 10 10699760
def b2_n865 : Box := setCoordR b2_n862 10 10699760
def b2_n866 : Box := setCoordL b2_n864 0 1483734
def b2_n867 : Box := setCoordR b2_n864 0 1483734
def b2_n868 : Box := setCoordL b2_n819 7 2224128
def b2_n869 : Box := setCoordR b2_n819 7 2224128
def b2_n870 : Box := setCoordL b2_n868 9 1602816
def b2_n871 : Box := setCoordR b2_n868 9 1602816
def b2_n872 : Box := setCoordL b2_n870 1 524288
def b2_n873 : Box := setCoordR b2_n870 1 524288
def b2_n874 : Box := setCoordL b2_n872 3 524288
def b2_n875 : Box := setCoordR b2_n872 3 524288
def b2_n876 : Box := setCoordL b2_n874 3 393216
def b2_n877 : Box := setCoordR b2_n874 3 393216
def b2_n878 : Box := setCoordL b2_n876 3 294912
def b2_n879 : Box := setCoordR b2_n876 3 294912
def b2_n880 : Box := setCoordL b2_n878 0 1845493
def b2_n881 : Box := setCoordR b2_n878 0 1845493
def b2_n882 : Box := setCoordL b2_n880 2 1864704
def b2_n883 : Box := setCoordR b2_n880 2 1864704
def b2_n884 : Box := setCoordL b2_n882 6 1916928
def b2_n885 : Box := setCoordR b2_n882 6 1916928
def b2_n886 : Box := setCoordL b2_n884 0 1719664
def b2_n887 : Box := setCoordR b2_n884 0 1719664
def b2_n888 : Box := setCoordL b2_n886 5 10803200
def b2_n889 : Box := setCoordR b2_n886 5 10803200
def b2_n890 : Box := setCoordL b2_n888 10 11224640
def b2_n891 : Box := setCoordR b2_n888 10 11224640
def b2_n892 : Box := setCoordL b2_n890 5 8936960
def b2_n893 : Box := setCoordR b2_n890 5 8936960
def b2_n894 : Box := setCoordL b2_n893 8 884736
def b2_n895 : Box := setCoordR b2_n893 8 884736
def b2_n896 : Box := setCoordL b2_n894 0 1625292
def b2_n897 : Box := setCoordR b2_n894 0 1625292
def b2_n898 : Box := setCoordL b2_n896 6 1585152
def b2_n899 : Box := setCoordR b2_n896 6 1585152
def b2_n900 : Box := setCoordL b2_n898 0 1483734
def b2_n901 : Box := setCoordR b2_n898 0 1483734
def b2_n902 : Box := setCoordL b2_n873 6 1032192
def b2_n903 : Box := setCoordR b2_n873 6 1032192
def b2_n904 : Box := setCoordL b2_n902 8 589824
def b2_n905 : Box := setCoordR b2_n902 8 589824
def b2_n906 : Box := setCoordL b2_n904 0 1845493
def b2_n907 : Box := setCoordR b2_n904 0 1845493
def b2_n908 : Box := setCoordL b2_n906 2 1864704
def b2_n909 : Box := setCoordR b2_n906 2 1864704
def b2_n910 : Box := setCoordL b2_n908 10 11224640
def b2_n911 : Box := setCoordR b2_n908 10 11224640
def b2_n912 : Box := setCoordL b2_n910 1 1703936
def b2_n913 : Box := setCoordR b2_n910 1 1703936
def b2_n914 : Box := setCoordL b2_n912 0 1719664
def b2_n915 : Box := setCoordR b2_n912 0 1719664
def b2_n916 : Box := setCoordL b2_n914 5 10803200
def b2_n917 : Box := setCoordR b2_n914 5 10803200
def b2_n918 : Box := setCoordL b2_n916 5 8936960
def b2_n919 : Box := setCoordR b2_n916 5 8936960
def b2_n920 : Box := setCoordL b2_n919 3 786432
def b2_n921 : Box := setCoordR b2_n919 3 786432
def b2_n922 : Box := setCoordL b2_n920 0 1436548
def b2_n923 : Box := setCoordR b2_n920 0 1436548
def b2_n924 : Box := setCoordL b2_n923 0 1578106
def b2_n925 : Box := setCoordR b2_n923 0 1578106
def b2_n926 : Box := setCoordL b2_n903 0 1509949
def b2_n927 : Box := setCoordR b2_n903 0 1509949
def b2_n928 : Box := setCoordL b2_n927 5 9144320
def b2_n929 : Box := setCoordR b2_n927 5 9144320
def b2_n930 : Box := setCoordL b2_n929 2 1367040
def b2_n931 : Box := setCoordR b2_n929 2 1367040
def b2_n932 : Box := setCoordL b2_n931 7 1477632
def b2_n933 : Box := setCoordR b2_n931 7 1477632
def b2_n934 : Box := setCoordL b2_n933 10 9824960
def b2_n935 : Box := setCoordR b2_n933 10 9824960
def b2_n936 : Box := setCoordL b2_n935 0 1635778
def b2_n937 : Box := setCoordR b2_n935 0 1635778
def b2_n938 : Box := setCoordL b2_n937 1 1703936
def b2_n939 : Box := setCoordR b2_n937 1 1703936
def b2_n940 : Box := setCoordL b2_n938 6 2027520
def b2_n941 : Box := setCoordR b2_n938 6 2027520
def b2_n942 : Box := setCoordL b2_n940 5 9766400
def b2_n943 : Box := setCoordR b2_n940 5 9766400
def b2_n944 : Box := setCoordL b2_n943 1 1409024
def b2_n945 : Box := setCoordR b2_n943 1 1409024
def b2_n946 : Box := setCoordL b2_n944 0 1824522
def b2_n947 : Box := setCoordR b2_n944 0 1824522
def b2_n948 : Box := setCoordL b2_n703 9 (-76800)
def b2_n949 : Box := setCoordR b2_n703 9 (-76800)
def b2_n950 : Box := setCoordL b2_n948 10 11924480
def b2_n951 : Box := setCoordR b2_n948 10 11924480
def b2_n952 : Box := setCoordL b2_n950 10 9125120
def b2_n953 : Box := setCoordR b2_n950 10 9125120
def b2_n954 : Box := setCoordL b2_n953 7 2224128
def b2_n955 : Box := setCoordR b2_n953 7 2224128
def b2_n956 : Box := setCoordL b2_n954 6 589824
def b2_n957 : Box := setCoordR b2_n954 6 589824
def b2_n958 : Box := setCoordL b2_n956 4 1602816
def b2_n959 : Box := setCoordR b2_n956 4 1602816
def b2_n960 : Box := setCoordL b2_n958 8 589824
def b2_n961 : Box := setCoordR b2_n958 8 589824
def b2_n962 : Box := setCoordL b2_n960 8 442368
def b2_n963 : Box := setCoordR b2_n960 8 442368
def b2_n964 : Box := setCoordL b2_n962 8 331776
def b2_n965 : Box := setCoordR b2_n962 8 331776
def b2_n966 : Box := setCoordL b2_n964 1 524288
def b2_n967 : Box := setCoordR b2_n964 1 524288
def b2_n968 : Box := setCoordL b2_n966 3 524288
def b2_n969 : Box := setCoordR b2_n966 3 524288
def b2_n970 : Box := setCoordL b2_n968 0 1845493
def b2_n971 : Box := setCoordR b2_n968 0 1845493
def b2_n972 : Box := setCoordL b2_n970 0 1719664
def b2_n973 : Box := setCoordR b2_n970 0 1719664
def b2_n974 : Box := setCoordL b2_n972 5 10803200
def b2_n975 : Box := setCoordR b2_n972 5 10803200
def b2_n976 : Box := setCoordL b2_n974 10 11224640
def b2_n977 : Box := setCoordR b2_n974 10 11224640
def b2_n978 : Box := setCoordL b2_n976 5 8936960
def b2_n979 : Box := setCoordR b2_n976 5 8936960
def b2_n980 : Box := setCoordL b2_n979 0 1530920
def b2_n981 : Box := setCoordR b2_n979 0 1530920
def b2_n982 : Box := setCoordL b2_n967 0 1845493
def b2_n983 : Box := setCoordR b2_n967 0 1845493
def b2_n984 : Box := setCoordL b2_n982 10 11224640
def b2_n985 : Box := setCoordR b2_n982 10 11224640
def b2_n986 : Box := setCoordL b2_n984 7 1975296
def b2_n987 : Box := setCoordR b2_n984 7 1975296
def b2_n988 : Box := setCoordL b2_n986 0 1719664
def b2_n989 : Box := setCoordR b2_n986 0 1719664
def b2_n990 : Box := setCoordL b2_n988 5 10803200
def b2_n991 : Box := setCoordR b2_n988 5 10803200
def b2_n992 : Box := setCoordL b2_n990 1 1703936
def b2_n993 : Box := setCoordR b2_n990 1 1703936
def b2_n994 : Box := setCoordL b2_n992 5 8936960
def b2_n995 : Box := setCoordR b2_n992 5 8936960
def b2_n996 : Box := setCoordL b2_n995 3 786432
def b2_n997 : Box := setCoordR b2_n995 3 786432
def b2_n998 : Box := setCoordL b2_n996 0 1625292
def b2_n999 : Box := setCoordR b2_n996 0 1625292
def b2_n1000 : Box := setCoordL b2_n998 4 1182912
def b2_n1001 : Box := setCoordR b2_n998 4 1182912
def b2_n1002 : Box := setCoordL b2_n1000 0 1483734
def b2_n1003 : Box := setCoordR b2_n1000 0 1483734
def b2_n1004 : Box := setCoordL b2_n957 1 524288
def b2_n1005 : Box := setCoordR b2_n957 1 524288
def b2_n1006 : Box := setCoordL b2_n1004 3 524288
def b2_n1007 : Box := setCoordR b2_n1004 3 524288
def b2_n1008 : Box := setCoordL b2_n1006 3 393216
def b2_n1009 : Box := setCoordR b2_n1006 3 393216
def b2_n1010 : Box := setCoordL b2_n1008 3 294912
def b2_n1011 : Box := setCoordR b2_n1008 3 294912
def b2_n1012 : Box := setCoordL b2_n1010 0 1845493
def b2_n1013 : Box := setCoordR b2_n1010 0 1845493
def b2_n1014 : Box := setCoordL b2_n1012 6 1916928
def b2_n1015 : Box := setCoordR b2_n1012 6 1916928
def b2_n1016 : Box := setCoordL b2_n1014 0 1719664
def b2_n1017 : Box := setCoordR b2_n1014 0 1719664
def b2_n1018 : Box := setCoordL b2_n1016 4 1602816
def b2_n1019 : Box := setCoordR b2_n1016 4 1602816
def b2_n1020 : Box := setCoordL b2_n1018 5 10803200
def b2_n1021 : Box := setCoordR b2_n1018 5 10803200
def b2_n1022 : Box := setCoordL b2_n1020 10 11224640
def b2_n1023 : Box := setCoordR b2_n1020 10 11224640
def b2_n1024 : Box := setCoordL b2_n1022 5 8936960
def b2_n1025 : Box := setCoordR b2_n1022 5 8936960
def b2_n1026 : Box := setCoordL b2_n1025 8 884736
def b2_n1027 : Box := setCoordR b2_n1025 8 884736
def b2_n1028 : Box := setCoordL b2_n1026 0 1625292
def b2_n1029 : Box := setCoordR b2_n1026 0 1625292
def b2_n1030 : Box := setCoordL b2_n1028 6 1585152
def b2_n1031 : Box := setCoordR b2_n1028 6 1585152
def b2_n1032 : Box := setCoordL b2_n1030 0 1483734
def b2_n1033 : Box := setCoordR b2_n1030 0 1483734
def b2_n1034 : Box := setCoordL b2_n1005 4 483072
def b2_n1035 : Box := setCoordR b2_n1005 4 483072
def b2_n1036 : Box := setCoordL b2_n1034 6 1032192
def b2_n1037 : Box := setCoordR b2_n1034 6 1032192
def b2_n1038 : Box := setCoordL b2_n1036 5 9144320
def b2_n1039 : Box := setCoordR b2_n1036 5 9144320
def b2_n1040 : Box := setCoordL b2_n1039 8 589824
def b2_n1041 : Box := setCoordR b2_n1039 8 589824
def b2_n1042 : Box := setCoordL b2_n1040 0 1845493
def b2_n1043 : Box := setCoordR b2_n1040 0 1845493
def b2_n1044 : Box := setCoordL b2_n1042 10 11224640
def b2_n1045 : Box := setCoordR b2_n1042 10 11224640
def b2_n1046 : Box := setCoordL b2_n1044 1 1703936
def b2_n1047 : Box := setCoordR b2_n1044 1 1703936
def b2_n1048 : Box := setCoordL b2_n1046 9 (-636672)
def b2_n1049 : Box := setCoordR b2_n1046 9 (-636672)
def b2_n1050 : Box := setCoordL b2_n1049 0 1468006
def b2_n1051 : Box := setCoordR b2_n1049 0 1468006
def b2_n1052 : Box := setCoordL b2_n1051 0 1656749
def b2_n1053 : Box := setCoordR b2_n1051 0 1656749
def b2_n1054 : Box := setCoordL b2_n1037 0 1509949
def b2_n1055 : Box := setCoordR b2_n1037 0 1509949
def b2_n1056 : Box := setCoordL b2_n1055 5 9144320
def b2_n1057 : Box := setCoordR b2_n1055 5 9144320
def b2_n1058 : Box := setCoordL b2_n1057 10 9824960
def b2_n1059 : Box := setCoordR b2_n1057 10 9824960
def b2_n1060 : Box := setCoordL b2_n1059 2 1367040
def b2_n1061 : Box := setCoordR b2_n1059 2 1367040
def b2_n1062 : Box := setCoordL b2_n1061 7 1477632
def b2_n1063 : Box := setCoordR b2_n1061 7 1477632
def b2_n1064 : Box := setCoordL b2_n1063 6 2027520
def b2_n1065 : Box := setCoordR b2_n1063 6 2027520
def b2_n1066 : Box := setCoordL b2_n1064 0 1635778
def b2_n1067 : Box := setCoordR b2_n1064 0 1635778
def b2_n1068 : Box := setCoordL b2_n1067 1 1703936
def b2_n1069 : Box := setCoordR b2_n1067 1 1703936
def b2_n1070 : Box := setCoordL b2_n1068 5 9766400
def b2_n1071 : Box := setCoordR b2_n1068 5 9766400
def b2_n1072 : Box := setCoordL b2_n1071 0 1824522
def b2_n1073 : Box := setCoordR b2_n1071 0 1824522
def b2_n1074 : Box := setCoordL b2_n1035 4 1742784
def b2_n1075 : Box := setCoordR b2_n1035 4 1742784
def b2_n1076 : Box := setCoordL b2_n1074 6 1032192
def b2_n1077 : Box := setCoordR b2_n1074 6 1032192
def b2_n1078 : Box := setCoordL b2_n1076 8 589824
def b2_n1079 : Box := setCoordR b2_n1076 8 589824
def b2_n1080 : Box := setCoordL b2_n1078 0 1845493
def b2_n1081 : Box := setCoordR b2_n1078 0 1845493
def b2_n1082 : Box := setCoordL b2_n1080 4 1427856
def b2_n1083 : Box := setCoordR b2_n1080 4 1427856
def b2_n1084 : Box := setCoordL b2_n1082 10 11224640
def b2_n1085 : Box := setCoordR b2_n1082 10 11224640
def b2_n1086 : Box := setCoordL b2_n1084 1 1703936
def b2_n1087 : Box := setCoordR b2_n1084 1 1703936
def b2_n1088 : Box := setCoordL b2_n1086 0 1719664
def b2_n1089 : Box := setCoordR b2_n1086 0 1719664
def b2_n1090 : Box := setCoordL b2_n1088 5 10803200
def b2_n1091 : Box := setCoordR b2_n1088 5 10803200
def b2_n1092 : Box := setCoordL b2_n1090 5 8936960
def b2_n1093 : Box := setCoordR b2_n1090 5 8936960
def b2_n1094 : Box := setCoordL b2_n1093 3 786432
def b2_n1095 : Box := setCoordR b2_n1093 3 786432
def b2_n1096 : Box := setCoordL b2_n1094 0 1436548
def b2_n1097 : Box := setCoordR b2_n1094 0 1436548
def b2_n1098 : Box := setCoordL b2_n1097 1 1114112
def b2_n1099 : Box := setCoordR b2_n1097 1 1114112
def b2_n1100 : Box := setCoordL b2_n1077 0 1509949
def b2_n1101 : Box := setCoordR b2_n1077 0 1509949
def b2_n1102 : Box := setCoordL b2_n1101 5 9144320
def b2_n1103 : Box := setCoordR b2_n1101 5 9144320
def b2_n1104 : Box := setCoordL b2_n1103 10 9824960
def b2_n1105 : Box := setCoordR b2_n1103 10 9824960
def b2_n1106 : Box := setCoordL b2_n1105 2 1367040
def b2_n1107 : Box := setCoordR b2_n1105 2 1367040
def b2_n1108 : Box := setCoordL b2_n1107 7 1477632
def b2_n1109 : Box := setCoordR b2_n1107 7 1477632
def b2_n1110 : Box := setCoordL b2_n1109 0 1635778
def b2_n1111 : Box := setCoordR b2_n1109 0 1635778
def b2_n1112 : Box := setCoordL b2_n1111 1 1703936
def b2_n1113 : Box := setCoordR b2_n1111 1 1703936
def b2_n1114 : Box := setCoordL b2_n1112 6 2027520
def b2_n1115 : Box := setCoordR b2_n1112 6 2027520
def b2_n1116 : Box := setCoordL b2_n1114 5 9766400
def b2_n1117 : Box := setCoordR b2_n1114 5 9766400
def b2_n1118 : Box := setCoordL b2_n1117 1 1409024
def b2_n1119 : Box := setCoordR b2_n1117 1 1409024
def b2_n1120 : Box := setCoordL b2_n1118 0 1824522
def b2_n1121 : Box := setCoordR b2_n1118 0 1824522
def b2_n1122 : Box := setCoordL b2_n949 10 9436160
def b2_n1123 : Box := setCoordR b2_n949 10 9436160
def b2_n1124 : Box := setCoordL b2_n1122 6 1769472
def b2_n1125 : Box := setCoordR b2_n1122 6 1769472
def b2_n1126 : Box := setCoordL b2_n1124 5 10803200
def b2_n1127 : Box := setCoordR b2_n1124 5 10803200
def b2_n1128 : Box := setCoordL b2_n1126 8 884736
def b2_n1129 : Box := setCoordR b2_n1126 8 884736
def b2_n1130 : Box := setCoordL b2_n1128 0 1509949
def b2_n1131 : Box := setCoordR b2_n1128 0 1509949
def b2_n1132 : Box := setCoordL b2_n1130 1 1572864
def b2_n1133 : Box := setCoordR b2_n1130 1 1572864
def b2_n1134 : Box := setCoordL b2_n1132 4 1602816
def b2_n1135 : Box := setCoordR b2_n1132 4 1602816
def b2_n1136 : Box := setCoordL b2_n1134 9 1602816
def b2_n1137 : Box := setCoordR b2_n1134 9 1602816
def b2_n1138 : Box := setCoordL b2_n1136 6 1327104
def b2_n1139 : Box := setCoordR b2_n1136 6 1327104
def b2_n1140 : Box := setCoordL b2_n1138 1 1179648
def b2_n1141 : Box := setCoordR b2_n1138 1 1179648
def b2_n1142 : Box := setCoordL b2_n1140 6 663552
def b2_n1143 : Box := setCoordR b2_n1140 6 663552
def b2_n1144 : Box := setCoordL b2_n1123 10 12235520
def b2_n1145 : Box := setCoordR b2_n1123 10 12235520
def b2_n1146 : Box := setCoordL b2_n1144 6 589824
def b2_n1147 : Box := setCoordR b2_n1144 6 589824
def b2_n1148 : Box := setCoordL b2_n1146 8 589824
def b2_n1149 : Box := setCoordR b2_n1146 8 589824
def b2_n1150 : Box := setCoordL b2_n1148 8 442368
def b2_n1151 : Box := setCoordR b2_n1148 8 442368
def b2_n1152 : Box := setCoordL b2_n1150 8 331776
def b2_n1153 : Box := setCoordR b2_n1150 8 331776
def b2_n1154 : Box := setCoordL b2_n1152 7 2224128
def b2_n1155 : Box := setCoordR b2_n1152 7 2224128
def b2_n1156 : Box := setCoordL b2_n1154 1 524288
def b2_n1157 : Box := setCoordR b2_n1154 1 524288
def b2_n1158 : Box := setCoordL b2_n1156 3 524288
def b2_n1159 : Box := setCoordR b2_n1156 3 524288
def b2_n1160 : Box := setCoordL b2_n1158 3 393216
def b2_n1161 : Box := setCoordR b2_n1158 3 393216
def b2_n1162 : Box := setCoordL b2_n1160 3 294912
def b2_n1163 : Box := setCoordR b2_n1160 3 294912
def b2_n1164 : Box := setCoordL b2_n1162 0 1845493
def b2_n1165 : Box := setCoordR b2_n1162 0 1845493
def b2_n1166 : Box := setCoordL b2_n1164 10 11535680
def b2_n1167 : Box := setCoordR b2_n1164 10 11535680
def b2_n1168 : Box := setCoordL b2_n1166 0 1719664
def b2_n1169 : Box := setCoordR b2_n1166 0 1719664
def b2_n1170 : Box := setCoordL b2_n1168 5 10803200
def b2_n1171 : Box := setCoordR b2_n1168 5 10803200
def b2_n1172 : Box := setCoordL b2_n1170 5 8936960
def b2_n1173 : Box := setCoordR b2_n1170 5 8936960
def b2_n1174 : Box := setCoordL b2_n1173 0 1436548
def b2_n1175 : Box := setCoordR b2_n1173 0 1436548
def b2_n1176 : Box := setCoordL b2_n1175 0 1578106
def b2_n1177 : Box := setCoordR b2_n1175 0 1578106
def b2_n1178 : Box := setCoordL b2_n1157 4 483072
def b2_n1179 : Box := setCoordR b2_n1157 4 483072
def b2_n1180 : Box := setCoordL b2_n1178 9 1602816
def b2_n1181 : Box := setCoordR b2_n1178 9 1602816
def b2_n1182 : Box := setCoordL b2_n1180 0 1845493
def b2_n1183 : Box := setCoordR b2_n1180 0 1845493
def b2_n1184 : Box := setCoordL b2_n1182 10 11535680
def b2_n1185 : Box := setCoordR b2_n1182 10 11535680
def b2_n1186 : Box := setCoordL b2_n1184 5 9144320
def b2_n1187 : Box := setCoordR b2_n1184 5 9144320
def b2_n1188 : Box := setCoordL b2_n1187 9 1182912
def b2_n1189 : Box := setCoordR b2_n1187 9 1182912
def b2_n1190 : Box := setCoordL b2_n1188 7 1975296
def b2_n1191 : Box := setCoordR b2_n1188 7 1975296
def b2_n1192 : Box := setCoordL b2_n1190 0 1468006
def b2_n1193 : Box := setCoordR b2_n1190 0 1468006
def b2_n1194 : Box := setCoordL b2_n1193 1 1703936
def b2_n1195 : Box := setCoordR b2_n1193 1 1703936
def b2_n1196 : Box := setCoordL b2_n1194 5 11010560
def b2_n1197 : Box := setCoordR b2_n1194 5 11010560
def b2_n1198 : Box := setCoordL b2_n1196 1 1409024
def b2_n1199 : Box := setCoordR b2_n1196 1 1409024
def b2_n1200 : Box := setCoordL b2_n1198 0 1656749
def b2_n1201 : Box := setCoordR b2_n1198 0 1656749
def b2_n1202 : Box := setCoordL b2_n1179 9 483072
def b2_n1203 : Box := setCoordR b2_n1179 9 483072
def b2_n1204 : Box := setCoordL b2_n1202 4 902976
def b2_n1205 : Box := setCoordR b2_n1202 4 902976
def b2_n1206 : Box := setCoordL b2_n1204 5 9144320
def b2_n1207 : Box := setCoordR b2_n1204 5 9144320
def b2_n1208 : Box := setCoordL b2_n1207 0 1509949
def b2_n1209 : Box := setCoordR b2_n1207 0 1509949
def b2_n1210 : Box := setCoordL b2_n1209 2 1367040
def b2_n1211 : Box := setCoordR b2_n1209 2 1367040
def b2_n1212 : Box := setCoordL b2_n1211 7 1477632
def b2_n1213 : Box := setCoordR b2_n1211 7 1477632
def b2_n1214 : Box := setCoordL b2_n1213 4 798000
def b2_n1215 : Box := setCoordR b2_n1213 4 798000
def b2_n1216 : Box := setCoordL b2_n1214 5 9766400
def b2_n1217 : Box := setCoordR b2_n1214 5 9766400
def b2_n1218 : Box := setCoordL b2_n1217 3 786432
def b2_n1219 : Box := setCoordR b2_n1217 3 786432
def b2_n1220 : Box := setCoordL b2_n1218 3 589824
def b2_n1221 : Box := setCoordR b2_n1218 3 589824
def b2_n1222 : Box := setCoordL b2_n1220 0 1887436
def b2_n1223 : Box := setCoordR b2_n1220 0 1887436
def b2_n1224 : Box := setCoordL b2_n1222 0 1698692
def b2_n1225 : Box := setCoordR b2_n1222 0 1698692
def b2_n1226 : Box := setCoordL b2_n1203 5 9144320
def b2_n1227 : Box := setCoordR b2_n1203 5 9144320
def b2_n1228 : Box := setCoordL b2_n1226 0 1509949
def b2_n1229 : Box := setCoordR b2_n1226 0 1509949
def b2_n1230 : Box := setCoordL b2_n1227 0 1509949
def b2_n1231 : Box := setCoordR b2_n1227 0 1509949
def b2_n1232 : Box := setCoordL b2_n1231 4 1742784
def b2_n1233 : Box := setCoordR b2_n1231 4 1742784
def b2_n1234 : Box := setCoordL b2_n1232 2 1367040
def b2_n1235 : Box := setCoordR b2_n1232 2 1367040
def b2_n1236 : Box := setCoordL b2_n1235 7 1477632
def b2_n1237 : Box := setCoordR b2_n1235 7 1477632
def b2_n1238 : Box := setCoordL b2_n1237 0 1635778
def b2_n1239 : Box := setCoordR b2_n1237 0 1635778
def b2_n1240 : Box := setCoordL b2_n1239 10 10136000
def b2_n1241 : Box := setCoordR b2_n1239 10 10136000
def b2_n1242 : Box := setCoordL b2_n1241 5 9766400
def b2_n1243 : Box := setCoordR b2_n1241 5 9766400
def b2_n1244 : Box := setCoordL b2_n1243 1 1703936
def b2_n1245 : Box := setCoordR b2_n1243 1 1703936
def b2_n1246 : Box := setCoordL b2_n1244 1 1409024
def b2_n1247 : Box := setCoordR b2_n1244 1 1409024
def b2_n1248 : Box := setCoordL b2_n1246 0 1824522
def b2_n1249 : Box := setCoordR b2_n1246 0 1824522
def b2_n1250 : Box := setCoordL b2_n1147 1 524288
def b2_n1251 : Box := setCoordR b2_n1147 1 524288
def b2_n1252 : Box := setCoordL b2_n1250 3 524288
def b2_n1253 : Box := setCoordR b2_n1250 3 524288
def b2_n1254 : Box := setCoordL b2_n1252 3 393216
def b2_n1255 : Box := setCoordR b2_n1252 3 393216
def b2_n1256 : Box := setCoordL b2_n1254 3 294912
def b2_n1257 : Box := setCoordR b2_n1254 3 294912
def b2_n1258 : Box := setCoordL b2_n1256 4 483072
def b2_n1259 : Box := setCoordR b2_n1256 4 483072
def b2_n1260 : Box := setCoordL b2_n1258 9 1602816
def b2_n1261 : Box := setCoordR b2_n1258 9 1602816
def b2_n1262 : Box := setCoordL b2_n1260 7 2224128
def b2_n1263 : Box := setCoordR b2_n1260 7 2224128
def b2_n1264 : Box := setCoordL b2_n1262 9 1182912
def b2_n1265 : Box := setCoordR b2_n1262 9 1182912
def b2_n1266 : Box := setCoordL b2_n1264 0 1845493
def b2_n1267 : Box := setCoordR b2_n1264 0 1845493
def b2_n1268 : Box := setCoordL b2_n1266 10 11535680
def b2_n1269 : Box := setCoordR b2_n1266 10 11535680
def b2_n1270 : Box := setCoordL b2_n1268 8 884736
def b2_n1271 : Box := setCoordR b2_n1268 8 884736
def b2_n1272 : Box := setCoordL b2_n1270 2 1864704
def b2_n1273 : Box := setCoordR b2_n1270 2 1864704
def b2_n1274 : Box := setCoordL b2_n1272 6 1916928
def b2_n1275 : Box := setCoordR b2_n1272 6 1916928
def b2_n1276 : Box := setCoordL b2_n1274 0 1719664
def b2_n1277 : Box := setCoordR b2_n1274 0 1719664
def b2_n1278 : Box := setCoordL b2_n1276 5 10803200
def b2_n1279 : Box := setCoordR b2_n1276 5 10803200
def b2_n1280 : Box := setCoordL b2_n1278 5 8936960
def b2_n1281 : Box := setCoordR b2_n1278 5 8936960
def b2_n1282 : Box := setCoordL b2_n1281 10 11010800
def b2_n1283 : Box := setCoordR b2_n1281 10 11010800
def b2_n1284 : Box := setCoordL b2_n1282 0 1625292
def b2_n1285 : Box := setCoordR b2_n1282 0 1625292
def b2_n1286 : Box := setCoordL b2_n1284 0 1483734
def b2_n1287 : Box := setCoordR b2_n1284 0 1483734
def b2_n1288 : Box := setCoordL b2_n1259 9 483072
def b2_n1289 : Box := setCoordR b2_n1259 9 483072
def b2_n1290 : Box := setCoordL b2_n1288 4 1742784
def b2_n1291 : Box := setCoordR b2_n1288 4 1742784
def b2_n1292 : Box := setCoordL b2_n1290 4 1427856
def b2_n1293 : Box := setCoordR b2_n1290 4 1427856
def b2_n1294 : Box := setCoordL b2_n1292 7 2224128
def b2_n1295 : Box := setCoordR b2_n1292 7 2224128
def b2_n1296 : Box := setCoordL b2_n1294 0 1845493
def b2_n1297 : Box := setCoordR b2_n1294 0 1845493
def b2_n1298 : Box := setCoordL b2_n1296 10 11535680
def b2_n1299 : Box := setCoordR b2_n1296 10 11535680
def b2_n1300 : Box := setCoordL b2_n1298 8 884736
def b2_n1301 : Box := setCoordR b2_n1298 8 884736
def b2_n1302 : Box := setCoordL b2_n1300 4 1191660
def b2_n1303 : Box := setCoordR b2_n1300 4 1191660
def b2_n1304 : Box := setCoordL b2_n1302 6 1916928
def b2_n1305 : Box := setCoordR b2_n1302 6 1916928
def b2_n1306 : Box := setCoordL b2_n1304 0 1719664
def b2_n1307 : Box := setCoordR b2_n1304 0 1719664
def b2_n1308 : Box := setCoordL b2_n1306 5 9144320
def b2_n1309 : Box := setCoordR b2_n1306 5 9144320
def b2_n1310 : Box := setCoordL b2_n1309 5 11010560
def b2_n1311 : Box := setCoordR b2_n1309 5 11010560
def b2_n1312 : Box := setCoordL b2_n1310 10 11010800
def b2_n1313 : Box := setCoordR b2_n1310 10 11010800
def b2_n1314 : Box := setCoordL b2_n1312 6 1585152
def b2_n1315 : Box := setCoordR b2_n1312 6 1585152
def b2_n1316 : Box := setCoordL b2_n1314 0 1530920
def b2_n1317 : Box := setCoordR b2_n1314 0 1530920
def b2_n1318 : Box := setCoordL b2_n1289 6 1032192
def b2_n1319 : Box := setCoordR b2_n1289 6 1032192
def b2_n1320 : Box := setCoordL b2_n1318 8 589824
def b2_n1321 : Box := setCoordR b2_n1318 8 589824
def b2_n1322 : Box := setCoordL b2_n1320 0 1845493
def b2_n1323 : Box := setCoordR b2_n1320 0 1845493
def b2_n1324 : Box := setCoordL b2_n1322 9 1742784
def b2_n1325 : Box := setCoordR b2_n1322 9 1742784
def b2_n1326 : Box := setCoordL b2_n1324 10 11535680
def b2_n1327 : Box := setCoordR b2_n1324 10 11535680
def b2_n1328 : Box := setCoordL b2_n1326 0 1468006
def b2_n1329 : Box := setCoordR b2_n1326 0 1468006
def b2_n1330 : Box := setCoordL b2_n1329 0 1656749
def b2_n1331 : Box := setCoordR b2_n1329 0 1656749
def b2_n1332 : Box := setCoordL b2_n1319 9 1742784
def b2_n1333 : Box := setCoordR b2_n1319 9 1742784
def b2_n1334 : Box := setCoordL b2_n1332 0 1509949
def b2_n1335 : Box := setCoordR b2_n1332 0 1509949
def b2_n1336 : Box := setCoordL b2_n1335 5 9144320
def b2_n1337 : Box := setCoordR b2_n1335 5 9144320
def b2_n1338 : Box := setCoordL b2_n1337 0 1635778
def b2_n1339 : Box := setCoordR b2_n1337 0 1635778
def b2_n1340 : Box := setCoordL b2_n1339 10 10136000
def b2_n1341 : Box := setCoordR b2_n1339 10 10136000
def b2_n1342 : Box := setCoordL b2_n1341 6 2027520
def b2_n1343 : Box := setCoordR b2_n1341 6 2027520
def b2_n1344 : Box := setCoordL b2_n1342 5 9766400
def b2_n1345 : Box := setCoordR b2_n1342 5 9766400
def b2_n1346 : Box := setCoordL b2_n1345 0 1824522
def b2_n1347 : Box := setCoordR b2_n1345 0 1824522
def b2_n1348 : Box := setCoordL b2_n1251 4 483072
def b2_n1349 : Box := setCoordR b2_n1251 4 483072
def b2_n1350 : Box := setCoordL b2_n1348 9 1602816
def b2_n1351 : Box := setCoordR b2_n1348 9 1602816
def b2_n1352 : Box := setCoordL b2_n1350 7 2224128
def b2_n1353 : Box := setCoordR b2_n1350 7 2224128
def b2_n1354 : Box := setCoordL b2_n1352 6 1032192
def b2_n1355 : Box := setCoordR b2_n1352 6 1032192
def b2_n1356 : Box := setCoordL b2_n1354 8 589824
def b2_n1357 : Box := setCoordR b2_n1354 8 589824
def b2_n1358 : Box := setCoordL b2_n1356 0 1845493
def b2_n1359 : Box := setCoordR b2_n1356 0 1845493
def b2_n1360 : Box := setCoordL b2_n1358 10 11535680
def b2_n1361 : Box := setCoordR b2_n1358 10 11535680
def b2_n1362 : Box := setCoordL b2_n1360 0 1468006
def b2_n1363 : Box := setCoordR b2_n1360 0 1468006
def b2_n1364 : Box := setCoordL b2_n1363 5 9144320
def b2_n1365 : Box := setCoordR b2_n1363 5 9144320
def b2_n1366 : Box := setCoordL b2_n1365 1 1703936
def b2_n1367 : Box := setCoordR b2_n1365 1 1703936
def b2_n1368 : Box := setCoordL b2_n1366 9 1182912
def b2_n1369 : Box := setCoordR b2_n1366 9 1182912
def b2_n1370 : Box := setCoordL b2_n1368 0 1656749
def b2_n1371 : Box := setCoordR b2_n1368 0 1656749
def b2_n1372 : Box := setCoordL b2_n1355 0 1509949
def b2_n1373 : Box := setCoordR b2_n1355 0 1509949
def b2_n1374 : Box := setCoordL b2_n1373 5 9144320
def b2_n1375 : Box := setCoordR b2_n1373 5 9144320
def b2_n1376 : Box := setCoordL b2_n1375 9 1182912
def b2_n1377 : Box := setCoordR b2_n1375 9 1182912
def b2_n1378 : Box := setCoordL b2_n1376 2 1367040
def b2_n1379 : Box := setCoordR b2_n1376 2 1367040
def b2_n1380 : Box := setCoordL b2_n1379 7 1477632
def b2_n1381 : Box := setCoordR b2_n1379 7 1477632
def b2_n1382 : Box := setCoordL b2_n1381 0 1635778
def b2_n1383 : Box := setCoordR b2_n1381 0 1635778
def b2_n1384 : Box := setCoordL b2_n1383 1 1703936
def b2_n1385 : Box := setCoordR b2_n1383 1 1703936
def b2_n1386 : Box := setCoordL b2_n1384 10 10136000
def b2_n1387 : Box := setCoordR b2_n1384 10 10136000
def b2_n1388 : Box := setCoordL b2_n1387 6 2027520
def b2_n1389 : Box := setCoordR b2_n1387 6 2027520
def b2_n1390 : Box := setCoordL b2_n1388 5 9766400
def b2_n1391 : Box := setCoordR b2_n1388 5 9766400
def b2_n1392 : Box := setCoordL b2_n1391 1 1409024
def b2_n1393 : Box := setCoordR b2_n1391 1 1409024
def b2_n1394 : Box := setCoordL b2_n1392 0 1824522
def b2_n1395 : Box := setCoordR b2_n1392 0 1824522
def b2_n1396 : Box := setCoordL b2_n1349 9 483072
def b2_n1397 : Box := setCoordR b2_n1349 9 483072
def b2_n1398 : Box := setCoordL b2_n1396 4 1742784
def b2_n1399 : Box := setCoordR b2_n1396 4 1742784
def b2_n1400 : Box := setCoordL b2_n1398 4 1427856
def b2_n1401 : Box := setCoordR b2_n1398 4 1427856
def b2_n1402 : Box := setCoordL b2_n1400 7 2224128
def b2_n1403 : Box := setCoordR b2_n1400 7 2224128
def b2_n1404 : Box := setCoordL b2_n1402 6 1032192
def b2_n1405 : Box := setCoordR b2_n1402 6 1032192
def b2_n1406 : Box := setCoordL b2_n1404 8 589824
def b2_n1407 : Box := setCoordR b2_n1404 8 589824
def b2_n1408 : Box := setCoordL b2_n1406 4 955464
def b2_n1409 : Box := setCoordR b2_n1406 4 955464
def b2_n1410 : Box := setCoordL b2_n1408 5 9144320
def b2_n1411 : Box := setCoordR b2_n1408 5 9144320
def b2_n1412 : Box := setCoordL b2_n1411 0 1509949
def b2_n1413 : Box := setCoordR b2_n1411 0 1509949
def b2_n1414 : Box := setCoordL b2_n1413 0 1887436
def b2_n1415 : Box := setCoordR b2_n1413 0 1887436
def b2_n1416 : Box := setCoordL b2_n1414 1 1703936
def b2_n1417 : Box := setCoordR b2_n1414 1 1703936
def b2_n1418 : Box := setCoordL b2_n1416 10 10136000
def b2_n1419 : Box := setCoordR b2_n1416 10 10136000
def b2_n1420 : Box := setCoordL b2_n1419 0 1698692
def b2_n1421 : Box := setCoordR b2_n1419 0 1698692
def b2_n1422 : Box := setCoordL b2_n1405 0 1509949
def b2_n1423 : Box := setCoordR b2_n1405 0 1509949
def b2_n1424 : Box := setCoordL b2_n1423 5 9144320
def b2_n1425 : Box := setCoordR b2_n1423 5 9144320
def b2_n1426 : Box := setCoordL b2_n1425 2 1367040
def b2_n1427 : Box := setCoordR b2_n1425 2 1367040
def b2_n1428 : Box := setCoordL b2_n1427 7 1477632
def b2_n1429 : Box := setCoordR b2_n1427 7 1477632
def b2_n1430 : Box := setCoordL b2_n1429 0 1635778
def b2_n1431 : Box := setCoordR b2_n1429 0 1635778
def b2_n1432 : Box := setCoordL b2_n1431 1 1703936
def b2_n1433 : Box := setCoordR b2_n1431 1 1703936
def b2_n1434 : Box := setCoordL b2_n1432 10 10136000
def b2_n1435 : Box := setCoordR b2_n1432 10 10136000
def b2_n1436 : Box := setCoordL b2_n1435 6 2027520
def b2_n1437 : Box := setCoordR b2_n1435 6 2027520
def b2_n1438 : Box := setCoordL b2_n1436 5 9766400
def b2_n1439 : Box := setCoordR b2_n1436 5 9766400
def b2_n1440 : Box := setCoordL b2_n1439 1 1409024
def b2_n1441 : Box := setCoordR b2_n1439 1 1409024
def b2_n1442 : Box := setCoordL b2_n1440 0 1824522
def b2_n1443 : Box := setCoordR b2_n1440 0 1824522
def b2_n1444 : Box := setCoordL b2_n1397 6 1032192
def b2_n1445 : Box := setCoordR b2_n1397 6 1032192
def b2_n1446 : Box := setCoordL b2_n1444 8 589824
def b2_n1447 : Box := setCoordR b2_n1444 8 589824
def b2_n1448 : Box := setCoordL b2_n1446 7 2224128
def b2_n1449 : Box := setCoordR b2_n1446 7 2224128
def b2_n1450 : Box := setCoordL b2_n1448 0 1845493
def b2_n1451 : Box := setCoordR b2_n1448 0 1845493
def b2_n1452 : Box := setCoordL b2_n1450 4 1742784
def b2_n1453 : Box := setCoordR b2_n1450 4 1742784
def b2_n1454 : Box := setCoordL b2_n1452 9 1742784
def b2_n1455 : Box := setCoordR b2_n1452 9 1742784
def b2_n1456 : Box := setCoordL b2_n1454 10 11535680
def b2_n1457 : Box := setCoordR b2_n1454 10 11535680
def b2_n1458 : Box := setCoordL b2_n1456 0 1468006
def b2_n1459 : Box := setCoordR b2_n1456 0 1468006
def b2_n1460 : Box := setCoordL b2_n1459 5 9144320
def b2_n1461 : Box := setCoordR b2_n1459 5 9144320
def b2_n1462 : Box := setCoordL b2_n1461 1 1703936
def b2_n1463 : Box := setCoordR b2_n1461 1 1703936
def b2_n1464 : Box := setCoordL b2_n1462 5 11010560
def b2_n1465 : Box := setCoordR b2_n1462 5 11010560
def b2_n1466 : Box := setCoordL b2_n1464 1 1409024
def b2_n1467 : Box := setCoordR b2_n1464 1 1409024
def b2_n1468 : Box := setCoordL b2_n1466 0 1656749
def b2_n1469 : Box := setCoordR b2_n1466 0 1656749
def b2_n1470 : Box := setCoordL b2_n1445 9 1742784
def b2_n1471 : Box := setCoordR b2_n1445 9 1742784
def b2_n1472 : Box := setCoordL b2_n1470 7 2224128
def b2_n1473 : Box := setCoordR b2_n1470 7 2224128
def b2_n1474 : Box := setCoordL b2_n1472 0 1509949
def b2_n1475 : Box := setCoordR b2_n1472 0 1509949
def b2_n1476 : Box := setCoordL b2_n1475 5 9144320
def b2_n1477 : Box := setCoordR b2_n1475 5 9144320
def b2_n1478 : Box := setCoordL b2_n1477 2 1367040
def b2_n1479 : Box := setCoordR b2_n1477 2 1367040
def b2_n1480 : Box := setCoordL b2_n1479 7 1477632
def b2_n1481 : Box := setCoordR b2_n1479 7 1477632
def b2_n1482 : Box := setCoordL b2_n1481 4 1742784
def b2_n1483 : Box := setCoordR b2_n1481 4 1742784
def b2_n1484 : Box := setCoordL b2_n1482 0 1635778
def b2_n1485 : Box := setCoordR b2_n1482 0 1635778
def b2_n1486 : Box := setCoordL b2_n1485 10 10136000
def b2_n1487 : Box := setCoordR b2_n1485 10 10136000
def b2_n1488 : Box := setCoordL b2_n1487 6 2027520
def b2_n1489 : Box := setCoordR b2_n1487 6 2027520
def b2_n1490 : Box := setCoordL b2_n1488 1 1703936
def b2_n1491 : Box := setCoordR b2_n1488 1 1703936
def b2_n1492 : Box := setCoordL b2_n1490 5 9766400
def b2_n1493 : Box := setCoordR b2_n1490 5 9766400
def b2_n1494 : Box := setCoordL b2_n1493 1 1409024
def b2_n1495 : Box := setCoordR b2_n1493 1 1409024
def b2_n1496 : Box := setCoordL b2_n1494 0 1824522
def b2_n1497 : Box := setCoordR b2_n1494 0 1824522

def ch2_0 : List (Box × Nat) :=
  [
    (b2_n0, 1),
    (b2_n2, 1),
    (b2_n8, 1),
    (b2_n10, 1),
    (b2_n30, 1),
    (b2_n32, 1),
    (b2_n44, 1),
    (b2_n54, 1),
    (b2_n66, 1),
    (b2_n72, 1),
    (b2_n74, 1),
    (b2_n84, 1),
    (b2_n86, 2),
    (b2_n90, 1),
    (b2_n92, 1),
    (b2_n98, 1)
  ]
def ch2_1 : List (Box × Nat) :=
  [
    (b2_n100, 1),
    (b2_n102, 1),
    (b2_n106, 1),
    (b2_n108, 1),
    (b2_n110, 1),
    (b2_n112, 1),
    (b2_n118, 1),
    (b2_n119, 2),
    (b2_n117, 1),
    (b2_n115, 1),
    (b2_n105, 1),
    (b2_n97, 1),
    (b2_n95, 1),
    (b2_n122, 1),
    (b2_n130, 1),
    (b2_n134, 1)
  ]
def ch2_2 : List (Box × Nat) :=
  [
    (b2_n142, 1),
    (b2_n144, 1),
    (b2_n146, 1),
    (b2_n150, 1),
    (b2_n154, 1),
    (b2_n156, 1),
    (b2_n158, 1),
    (b2_n162, 1),
    (b2_n164, 1),
    (b2_n168, 1),
    (b2_n170, 2),
    (b2_n171, 2),
    (b2_n167, 1),
    (b2_n161, 1),
    (b2_n153, 1),
    (b2_n149, 1)
  ]
def ch2_3 : List (Box × Nat) :=
  [
    (b2_n141, 1),
    (b2_n139, 1),
    (b2_n137, 1),
    (b2_n133, 1),
    (b2_n129, 1),
    (b2_n127, 1),
    (b2_n125, 1),
    (b2_n176, 1),
    (b2_n208, 1),
    (b2_n210, 2),
    (b2_n211, 1),
    (b2_n207, 1),
    (b2_n205, 1),
    (b2_n203, 2),
    (b2_n201, 1),
    (b2_n199, 1)
  ]
def ch2_4 : List (Box × Nat) :=
  [
    (b2_n197, 1),
    (b2_n195, 1),
    (b2_n214, 1),
    (b2_n224, 2),
    (b2_n226, 1),
    (b2_n234, 3),
    (b2_n235, 1),
    (b2_n233, 1),
    (b2_n231, 1),
    (b2_n229, 1),
    (b2_n223, 1),
    (b2_n221, 2),
    (b2_n219, 1),
    (b2_n217, 1),
    (b2_n213, 3),
    (b2_n191, 1)
  ]
def ch2_5 : List (Box × Nat) :=
  [
    (b2_n189, 1),
    (b2_n248, 1),
    (b2_n260, 1),
    (b2_n266, 1),
    (b2_n268, 2),
    (b2_n269, 1),
    (b2_n265, 1),
    (b2_n263, 1),
    (b2_n259, 1),
    (b2_n257, 2),
    (b2_n255, 1),
    (b2_n253, 1),
    (b2_n251, 1),
    (b2_n247, 2),
    (b2_n245, 1),
    (b2_n270, 2)
  ]
def ch2_6 : List (Box × Nat) :=
  [
    (b2_n272, 1),
    (b2_n274, 1),
    (b2_n276, 1),
    (b2_n278, 1),
    (b2_n286, 1),
    (b2_n290, 1),
    (b2_n292, 1),
    (b2_n293, 1),
    (b2_n289, 1),
    (b2_n285, 1),
    (b2_n283, 1),
    (b2_n281, 1),
    (b2_n241, 1),
    (b2_n239, 1),
    (b2_n237, 1),
    (b2_n185, 2)
  ]
def ch2_7 : List (Box × Nat) :=
  [
    (b2_n183, 1),
    (b2_n181, 1),
    (b2_n300, 1),
    (b2_n306, 1),
    (b2_n326, 1),
    (b2_n327, 1),
    (b2_n325, 1),
    (b2_n323, 1),
    (b2_n321, 1),
    (b2_n319, 1),
    (b2_n317, 1),
    (b2_n315, 1),
    (b2_n313, 1),
    (b2_n311, 1),
    (b2_n309, 1),
    (b2_n305, 1)
  ]
def ch2_8 : List (Box × Nat) :=
  [
    (b2_n303, 1),
    (b2_n299, 1),
    (b2_n297, 1),
    (b2_n330, 1),
    (b2_n352, 2),
    (b2_n354, 1),
    (b2_n356, 2),
    (b2_n357, 2),
    (b2_n351, 1),
    (b2_n349, 2),
    (b2_n347, 1),
    (b2_n345, 1),
    (b2_n360, 1),
    (b2_n364, 2),
    (b2_n366, 1),
    (b2_n372, 1)
  ]
def ch2_9 : List (Box × Nat) :=
  [
    (b2_n376, 1),
    (b2_n378, 2),
    (b2_n379, 1),
    (b2_n375, 1),
    (b2_n371, 1),
    (b2_n369, 1),
    (b2_n363, 2),
    (b2_n359, 3),
    (b2_n341, 2),
    (b2_n339, 1),
    (b2_n337, 1),
    (b2_n335, 1),
    (b2_n333, 1),
    (b2_n390, 1),
    (b2_n394, 1),
    (b2_n396, 2)
  ]
def ch2_10 : List (Box × Nat) :=
  [
    (b2_n397, 1),
    (b2_n393, 1),
    (b2_n408, 3),
    (b2_n410, 1),
    (b2_n416, 1),
    (b2_n418, 2),
    (b2_n420, 1),
    (b2_n424, 2),
    (b2_n425, 2),
    (b2_n423, 1),
    (b2_n415, 1),
    (b2_n413, 1),
    (b2_n407, 2),
    (b2_n405, 1),
    (b2_n403, 1),
    (b2_n401, 3)
  ]
def ch2_11 : List (Box × Nat) :=
  [
    (b2_n399, 3),
    (b2_n387, 1),
    (b2_n385, 1),
    (b2_n383, 1),
    (b2_n430, 1),
    (b2_n432, 2),
    (b2_n433, 2),
    (b2_n444, 1),
    (b2_n446, 1),
    (b2_n448, 1),
    (b2_n454, 1),
    (b2_n456, 2),
    (b2_n457, 1),
    (b2_n453, 1),
    (b2_n451, 1),
    (b2_n443, 1)
  ]
def ch2_12 : List (Box × Nat) :=
  [
    (b2_n441, 1),
    (b2_n439, 2),
    (b2_n437, 1),
    (b2_n460, 3),
    (b2_n462, 1),
    (b2_n464, 1),
    (b2_n466, 1),
    (b2_n468, 2),
    (b2_n470, 2),
    (b2_n476, 1),
    (b2_n480, 3),
    (b2_n481, 1),
    (b2_n479, 1),
    (b2_n475, 1),
    (b2_n473, 1),
    (b2_n459, 1)
  ]
def ch2_13 : List (Box × Nat) :=
  [
    (b2_n427, 2),
    (b2_n175, 2),
    (b2_n486, 1),
    (b2_n494, 2),
    (b2_n498, 1),
    (b2_n502, 1),
    (b2_n514, 1),
    (b2_n516, 1),
    (b2_n524, 1),
    (b2_n530, 1),
    (b2_n536, 1),
    (b2_n538, 1),
    (b2_n546, 1),
    (b2_n547, 1),
    (b2_n545, 1),
    (b2_n543, 1)
  ]
def ch2_14 : List (Box × Nat) :=
  [
    (b2_n541, 1),
    (b2_n535, 1),
    (b2_n533, 1),
    (b2_n529, 1),
    (b2_n527, 1),
    (b2_n523, 1),
    (b2_n521, 1),
    (b2_n519, 1),
    (b2_n513, 1),
    (b2_n511, 1),
    (b2_n509, 1),
    (b2_n507, 1),
    (b2_n505, 1),
    (b2_n501, 1),
    (b2_n497, 1),
    (b2_n493, 1)
  ]
def ch2_15 : List (Box × Nat) :=
  [
    (b2_n558, 1),
    (b2_n576, 1),
    (b2_n578, 2),
    (b2_n579, 1),
    (b2_n575, 1),
    (b2_n573, 1),
    (b2_n571, 1),
    (b2_n569, 2),
    (b2_n567, 1),
    (b2_n565, 1),
    (b2_n563, 1),
    (b2_n561, 1),
    (b2_n592, 1),
    (b2_n598, 2),
    (b2_n599, 2),
    (b2_n597, 1)
  ]
def ch2_16 : List (Box × Nat) :=
  [
    (b2_n595, 1),
    (b2_n591, 1),
    (b2_n589, 1),
    (b2_n587, 2),
    (b2_n585, 2),
    (b2_n583, 1),
    (b2_n581, 3),
    (b2_n555, 1),
    (b2_n553, 1),
    (b2_n551, 1),
    (b2_n602, 1),
    (b2_n618, 2),
    (b2_n620, 1),
    (b2_n626, 1),
    (b2_n628, 1),
    (b2_n632, 2)
  ]
def ch2_17 : List (Box × Nat) :=
  [
    (b2_n633, 2),
    (b2_n631, 1),
    (b2_n625, 1),
    (b2_n623, 1),
    (b2_n617, 2),
    (b2_n615, 3),
    (b2_n613, 2),
    (b2_n611, 1),
    (b2_n609, 1),
    (b2_n607, 1),
    (b2_n605, 1),
    (b2_n638, 1),
    (b2_n640, 1),
    (b2_n642, 1),
    (b2_n644, 3),
    (b2_n645, 1)
  ]
def ch2_18 : List (Box × Nat) :=
  [
    (b2_n637, 1),
    (b2_n662, 1),
    (b2_n668, 1),
    (b2_n670, 1),
    (b2_n672, 1),
    (b2_n674, 2),
    (b2_n675, 1),
    (b2_n667, 1),
    (b2_n665, 1),
    (b2_n661, 1),
    (b2_n659, 1),
    (b2_n657, 2),
    (b2_n655, 2),
    (b2_n653, 1),
    (b2_n651, 2),
    (b2_n649, 1)
  ]
def ch2_19 : List (Box × Nat) :=
  [
    (b2_n676, 2),
    (b2_n678, 3),
    (b2_n680, 1),
    (b2_n682, 1),
    (b2_n684, 1),
    (b2_n688, 2),
    (b2_n690, 2),
    (b2_n696, 1),
    (b2_n700, 2),
    (b2_n701, 1),
    (b2_n699, 1),
    (b2_n695, 1),
    (b2_n693, 1),
    (b2_n687, 2),
    (b2_n489, 2),
    (b2_n485, 2)
  ]
def ch2_20 : List (Box × Nat) :=
  [
    (b2_n706, 1),
    (b2_n714, 1),
    (b2_n728, 1),
    (b2_n730, 3),
    (b2_n731, 1),
    (b2_n727, 1),
    (b2_n732, 2),
    (b2_n734, 1),
    (b2_n736, 1),
    (b2_n740, 2),
    (b2_n741, 2),
    (b2_n739, 1),
    (b2_n723, 1),
    (b2_n721, 1),
    (b2_n719, 1),
    (b2_n717, 1)
  ]
def ch2_21 : List (Box × Nat) :=
  [
    (b2_n756, 1),
    (b2_n772, 1),
    (b2_n774, 2),
    (b2_n775, 2),
    (b2_n771, 1),
    (b2_n769, 1),
    (b2_n767, 1),
    (b2_n765, 1),
    (b2_n763, 1),
    (b2_n761, 2),
    (b2_n759, 1),
    (b2_n755, 1),
    (b2_n753, 2),
    (b2_n751, 1),
    (b2_n749, 1),
    (b2_n747, 1)
  ]
def ch2_22 : List (Box × Nat) :=
  [
    (b2_n745, 1),
    (b2_n778, 2),
    (b2_n794, 1),
    (b2_n796, 2),
    (b2_n797, 1),
    (b2_n793, 1),
    (b2_n791, 1),
    (b2_n789, 1),
    (b2_n787, 1),
    (b2_n785, 1),
    (b2_n802, 2),
    (b2_n804, 1),
    (b2_n810, 1),
    (b2_n814, 1),
    (b2_n816, 2),
    (b2_n817, 2)
  ]
def ch2_23 : List (Box × Nat) :=
  [
    (b2_n813, 1),
    (b2_n809, 1),
    (b2_n807, 1),
    (b2_n801, 1),
    (b2_n799, 1),
    (b2_n781, 1),
    (b2_n777, 2),
    (b2_n711, 1),
    (b2_n834, 1),
    (b2_n838, 1),
    (b2_n840, 1),
    (b2_n842, 1),
    (b2_n844, 1),
    (b2_n845, 1),
    (b2_n837, 1),
    (b2_n833, 1)
  ]
def ch2_24 : List (Box × Nat) :=
  [
    (b2_n858, 1),
    (b2_n866, 2),
    (b2_n867, 2),
    (b2_n865, 1),
    (b2_n863, 1),
    (b2_n861, 1),
    (b2_n857, 1),
    (b2_n855, 1),
    (b2_n853, 2),
    (b2_n851, 2),
    (b2_n849, 1),
    (b2_n847, 2),
    (b2_n829, 1),
    (b2_n827, 2),
    (b2_n825, 1),
    (b2_n823, 1)
  ]
def ch2_25 : List (Box × Nat) :=
  [
    (b2_n821, 1),
    (b2_n892, 1),
    (b2_n900, 2),
    (b2_n901, 2),
    (b2_n899, 1),
    (b2_n897, 1),
    (b2_n895, 1),
    (b2_n891, 1),
    (b2_n889, 1),
    (b2_n887, 2),
    (b2_n885, 2),
    (b2_n883, 1),
    (b2_n881, 2),
    (b2_n879, 1),
    (b2_n877, 1),
    (b2_n875, 1)
  ]
def ch2_26 : List (Box × Nat) :=
  [
    (b2_n918, 1),
    (b2_n922, 1),
    (b2_n924, 2),
    (b2_n925, 1),
    (b2_n921, 1),
    (b2_n917, 1),
    (b2_n915, 1),
    (b2_n913, 1),
    (b2_n911, 2),
    (b2_n909, 1),
    (b2_n907, 2),
    (b2_n905, 1),
    (b2_n926, 3),
    (b2_n928, 1),
    (b2_n930, 1),
    (b2_n932, 1)
  ]
def ch2_27 : List (Box × Nat) :=
  [
    (b2_n934, 2),
    (b2_n936, 2),
    (b2_n942, 1),
    (b2_n946, 2),
    (b2_n947, 1),
    (b2_n945, 1),
    (b2_n941, 1),
    (b2_n939, 1),
    (b2_n871, 2),
    (b2_n869, 2),
    (b2_n705, 2),
    (b2_n952, 1),
    (b2_n978, 1),
    (b2_n980, 2),
    (b2_n981, 1),
    (b2_n977, 1)
  ]
def ch2_28 : List (Box × Nat) :=
  [
    (b2_n975, 1),
    (b2_n973, 1),
    (b2_n971, 1),
    (b2_n969, 1),
    (b2_n994, 1),
    (b2_n1002, 2),
    (b2_n1003, 2),
    (b2_n1001, 1),
    (b2_n999, 1),
    (b2_n997, 1),
    (b2_n993, 1),
    (b2_n991, 1),
    (b2_n989, 2),
    (b2_n987, 1),
    (b2_n985, 2),
    (b2_n983, 2)
  ]
def ch2_29 : List (Box × Nat) :=
  [
    (b2_n965, 1),
    (b2_n963, 1),
    (b2_n961, 1),
    (b2_n959, 1),
    (b2_n1024, 1),
    (b2_n1032, 2),
    (b2_n1033, 2),
    (b2_n1031, 1),
    (b2_n1029, 1),
    (b2_n1027, 1),
    (b2_n1023, 1),
    (b2_n1021, 1),
    (b2_n1019, 1),
    (b2_n1017, 2),
    (b2_n1015, 2),
    (b2_n1013, 2)
  ]
def ch2_30 : List (Box × Nat) :=
  [
    (b2_n1011, 1),
    (b2_n1009, 1),
    (b2_n1007, 1),
    (b2_n1038, 1),
    (b2_n1048, 1),
    (b2_n1050, 1),
    (b2_n1052, 2),
    (b2_n1053, 1),
    (b2_n1047, 1),
    (b2_n1045, 1),
    (b2_n1043, 1),
    (b2_n1041, 1),
    (b2_n1054, 2),
    (b2_n1056, 1),
    (b2_n1058, 1),
    (b2_n1060, 1)
  ]
def ch2_31 : List (Box × Nat) :=
  [
    (b2_n1062, 1),
    (b2_n1066, 2),
    (b2_n1070, 1),
    (b2_n1072, 2),
    (b2_n1073, 2),
    (b2_n1069, 1),
    (b2_n1065, 2),
    (b2_n1092, 1),
    (b2_n1096, 1),
    (b2_n1098, 1),
    (b2_n1099, 1),
    (b2_n1095, 1),
    (b2_n1091, 1),
    (b2_n1089, 1),
    (b2_n1087, 1),
    (b2_n1085, 2)
  ]
def ch2_32 : List (Box × Nat) :=
  [
    (b2_n1083, 1),
    (b2_n1081, 2),
    (b2_n1079, 1),
    (b2_n1100, 3),
    (b2_n1102, 1),
    (b2_n1104, 1),
    (b2_n1106, 1),
    (b2_n1108, 1),
    (b2_n1110, 2),
    (b2_n1116, 1),
    (b2_n1120, 2),
    (b2_n1121, 1),
    (b2_n1119, 1),
    (b2_n1115, 1),
    (b2_n1113, 1),
    (b2_n1075, 1)
  ]
def ch2_33 : List (Box × Nat) :=
  [
    (b2_n955, 1),
    (b2_n951, 2),
    (b2_n1142, 2),
    (b2_n1143, 2),
    (b2_n1141, 1),
    (b2_n1139, 1),
    (b2_n1137, 1),
    (b2_n1135, 1),
    (b2_n1133, 1),
    (b2_n1131, 1),
    (b2_n1129, 1),
    (b2_n1127, 1),
    (b2_n1125, 1),
    (b2_n1172, 1),
    (b2_n1174, 1),
    (b2_n1176, 2)
  ]
def ch2_34 : List (Box × Nat) :=
  [
    (b2_n1177, 1),
    (b2_n1171, 1),
    (b2_n1169, 1),
    (b2_n1167, 2),
    (b2_n1165, 2),
    (b2_n1163, 1),
    (b2_n1161, 1),
    (b2_n1159, 1),
    (b2_n1186, 2),
    (b2_n1192, 2),
    (b2_n1200, 2),
    (b2_n1201, 1),
    (b2_n1199, 1),
    (b2_n1197, 1),
    (b2_n1195, 1),
    (b2_n1191, 1)
  ]
def ch2_35 : List (Box × Nat) :=
  [
    (b2_n1189, 2),
    (b2_n1185, 1),
    (b2_n1183, 2),
    (b2_n1181, 1),
    (b2_n1206, 1),
    (b2_n1208, 2),
    (b2_n1210, 1),
    (b2_n1212, 1),
    (b2_n1216, 1),
    (b2_n1224, 2),
    (b2_n1225, 2),
    (b2_n1223, 1),
    (b2_n1221, 1),
    (b2_n1219, 1),
    (b2_n1215, 1),
    (b2_n1205, 1)
  ]
def ch2_36 : List (Box × Nat) :=
  [
    (b2_n1228, 2),
    (b2_n1229, 1),
    (b2_n1230, 3),
    (b2_n1234, 1),
    (b2_n1236, 1),
    (b2_n1238, 2),
    (b2_n1240, 1),
    (b2_n1242, 1),
    (b2_n1248, 2),
    (b2_n1249, 1),
    (b2_n1247, 1),
    (b2_n1245, 1),
    (b2_n1233, 1),
    (b2_n1155, 2),
    (b2_n1153, 1),
    (b2_n1151, 1)
  ]
def ch2_37 : List (Box × Nat) :=
  [
    (b2_n1149, 1),
    (b2_n1280, 1),
    (b2_n1286, 2),
    (b2_n1287, 2),
    (b2_n1285, 1),
    (b2_n1283, 1),
    (b2_n1279, 1),
    (b2_n1277, 2),
    (b2_n1275, 2),
    (b2_n1273, 1),
    (b2_n1271, 1),
    (b2_n1269, 1),
    (b2_n1267, 2),
    (b2_n1265, 1),
    (b2_n1263, 2),
    (b2_n1261, 1)
  ]
def ch2_38 : List (Box × Nat) :=
  [
    (b2_n1308, 1),
    (b2_n1316, 2),
    (b2_n1317, 1),
    (b2_n1315, 1),
    (b2_n1313, 1),
    (b2_n1311, 1),
    (b2_n1307, 2),
    (b2_n1305, 1),
    (b2_n1303, 1),
    (b2_n1301, 1),
    (b2_n1299, 1),
    (b2_n1297, 2),
    (b2_n1295, 1),
    (b2_n1293, 2),
    (b2_n1291, 1),
    (b2_n1328, 1)
  ]
def ch2_39 : List (Box × Nat) :=
  [
    (b2_n1330, 2),
    (b2_n1331, 1),
    (b2_n1327, 1),
    (b2_n1325, 1),
    (b2_n1323, 1),
    (b2_n1321, 1),
    (b2_n1334, 2),
    (b2_n1336, 1),
    (b2_n1338, 2),
    (b2_n1340, 1),
    (b2_n1344, 1),
    (b2_n1346, 2),
    (b2_n1347, 1),
    (b2_n1343, 1),
    (b2_n1333, 1),
    (b2_n1257, 1)
  ]
def ch2_40 : List (Box × Nat) :=
  [
    (b2_n1255, 1),
    (b2_n1253, 1),
    (b2_n1362, 2),
    (b2_n1364, 1),
    (b2_n1370, 3),
    (b2_n1371, 1),
    (b2_n1369, 1),
    (b2_n1367, 1),
    (b2_n1361, 1),
    (b2_n1359, 2),
    (b2_n1357, 1),
    (b2_n1372, 2),
    (b2_n1374, 1),
    (b2_n1378, 1),
    (b2_n1380, 1),
    (b2_n1382, 2)
  ]
def ch2_41 : List (Box × Nat) :=
  [
    (b2_n1386, 1),
    (b2_n1390, 1),
    (b2_n1394, 2),
    (b2_n1395, 1),
    (b2_n1393, 1),
    (b2_n1389, 1),
    (b2_n1385, 1),
    (b2_n1377, 1),
    (b2_n1353, 2),
    (b2_n1351, 1),
    (b2_n1410, 1),
    (b2_n1412, 2),
    (b2_n1418, 1),
    (b2_n1420, 2),
    (b2_n1421, 2),
    (b2_n1417, 1)
  ]
def ch2_42 : List (Box × Nat) :=
  [
    (b2_n1415, 1),
    (b2_n1409, 1),
    (b2_n1407, 1),
    (b2_n1422, 3),
    (b2_n1424, 1),
    (b2_n1426, 1),
    (b2_n1428, 1),
    (b2_n1430, 2),
    (b2_n1434, 1),
    (b2_n1438, 1),
    (b2_n1442, 2),
    (b2_n1443, 1),
    (b2_n1441, 1),
    (b2_n1437, 1),
    (b2_n1433, 1),
    (b2_n1403, 1)
  ]
def ch2_43 : List (Box × Nat) :=
  [
    (b2_n1401, 2),
    (b2_n1399, 1),
    (b2_n1458, 2),
    (b2_n1460, 1),
    (b2_n1468, 2),
    (b2_n1469, 1),
    (b2_n1467, 1),
    (b2_n1465, 1),
    (b2_n1463, 1),
    (b2_n1457, 1),
    (b2_n1455, 1),
    (b2_n1453, 1),
    (b2_n1451, 2),
    (b2_n1449, 2),
    (b2_n1447, 1),
    (b2_n1474, 3)
  ]
def ch2_44 : List (Box × Nat) :=
  [
    (b2_n1476, 1),
    (b2_n1478, 1),
    (b2_n1480, 1),
    (b2_n1484, 2),
    (b2_n1486, 1),
    (b2_n1492, 1),
    (b2_n1496, 3),
    (b2_n1497, 1),
    (b2_n1495, 1),
    (b2_n1491, 1),
    (b2_n1489, 1),
    (b2_n1483, 2),
    (b2_n1473, 2),
    (b2_n1471, 1),
    (b2_n1145, 2),
    (b2_n83, 2)
  ]
def ch2_45 : List (Box × Nat) :=
  [
    (b2_n81, 2),
    (b2_n79, 1),
    (b2_n77, 1),
    (b2_n71, 1),
    (b2_n69, 1),
    (b2_n65, 1),
    (b2_n63, 1),
    (b2_n61, 1),
    (b2_n59, 1),
    (b2_n57, 1),
    (b2_n53, 1),
    (b2_n51, 1),
    (b2_n49, 1),
    (b2_n47, 1),
    (b2_n43, 1),
    (b2_n41, 1)
  ]
def ch2_46 : List (Box × Nat) :=
  [
    (b2_n39, 1),
    (b2_n37, 1),
    (b2_n35, 1),
    (b2_n29, 1),
    (b2_n27, 1),
    (b2_n25, 1),
    (b2_n23, 1),
    (b2_n21, 1),
    (b2_n19, 1),
    (b2_n17, 1),
    (b2_n15, 1),
    (b2_n13, 1),
    (b2_n7, 1),
    (b2_n5, 1)
  ]
def greedyLeaves2 : List (Box × Nat) :=
  ch2_0 ++ ch2_1 ++ ch2_2 ++ ch2_3 ++ ch2_4 ++ ch2_5 ++ ch2_6 ++ ch2_7 ++ ch2_8 ++ ch2_9 ++ ch2_10 ++ ch2_11 ++ ch2_12 ++ ch2_13 ++ ch2_14 ++ ch2_15 ++ ch2_16 ++ ch2_17 ++ ch2_18 ++ ch2_19 ++ ch2_20 ++ ch2_21 ++ ch2_22 ++ ch2_23 ++ ch2_24 ++ ch2_25 ++ ch2_26 ++ ch2_27 ++ ch2_28 ++ ch2_29 ++ ch2_30 ++ ch2_31 ++ ch2_32 ++ ch2_33 ++ ch2_34 ++ ch2_35 ++ ch2_36 ++ ch2_37 ++ ch2_38 ++ ch2_39 ++ ch2_40 ++ ch2_41 ++ ch2_42 ++ ch2_43 ++ ch2_44 ++ ch2_45 ++ ch2_46

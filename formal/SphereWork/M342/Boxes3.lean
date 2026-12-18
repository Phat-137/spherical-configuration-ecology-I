import SphereWork.M342.Canon.Cert
open Sphere.Work.M341.Cert
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def b3_n0 : Box := setCoordL (rootBox 3) 4 (-12582912)
def b3_n1 : Box := setCoordR (rootBox 3) 4 (-12582912)
def b3_n2 : Box := setCoordL b3_n1 9 (-12582912)
def b3_n3 : Box := setCoordR b3_n1 9 (-12582912)
def b3_n4 : Box := setCoordL b3_n3 1 8388608
def b3_n5 : Box := setCoordR b3_n3 1 8388608
def b3_n6 : Box := setCoordL b3_n4 6 16777216
def b3_n7 : Box := setCoordR b3_n4 6 16777216
def b3_n8 : Box := setCoordL b3_n6 4 (-3145728)
def b3_n9 : Box := setCoordR b3_n6 4 (-3145728)
def b3_n10 : Box := setCoordL b3_n9 9 15728640
def b3_n11 : Box := setCoordR b3_n9 9 15728640
def b3_n12 : Box := setCoordL b3_n10 4 3932160
def b3_n13 : Box := setCoordR b3_n10 4 3932160
def b3_n14 : Box := setCoordL b3_n12 9 (-5505024)
def b3_n15 : Box := setCoordR b3_n12 9 (-5505024)
def b3_n16 : Box := setCoordL b3_n15 5 20971520
def b3_n17 : Box := setCoordR b3_n15 5 20971520
def b3_n18 : Box := setCoordL b3_n16 10 20971520
def b3_n19 : Box := setCoordR b3_n16 10 20971520
def b3_n20 : Box := setCoordL b3_n18 2 12582912
def b3_n21 : Box := setCoordR b3_n18 2 12582912
def b3_n22 : Box := setCoordL b3_n20 7 25165824
def b3_n23 : Box := setCoordR b3_n20 7 25165824
def b3_n24 : Box := setCoordL b3_n22 9 10420224
def b3_n25 : Box := setCoordR b3_n22 9 10420224
def b3_n26 : Box := setCoordL b3_n24 6 8388608
def b3_n27 : Box := setCoordR b3_n24 6 8388608
def b3_n28 : Box := setCoordL b3_n26 3 4194304
def b3_n29 : Box := setCoordR b3_n26 3 4194304
def b3_n30 : Box := setCoordL b3_n28 8 4194304
def b3_n31 : Box := setCoordR b3_n28 8 4194304
def b3_n32 : Box := setCoordL b3_n30 9 6438912
def b3_n33 : Box := setCoordR b3_n30 9 6438912
def b3_n34 : Box := setCoordL b3_n32 5 15728640
def b3_n35 : Box := setCoordR b3_n32 5 15728640
def b3_n36 : Box := setCoordL b3_n34 10 5242880
def b3_n37 : Box := setCoordR b3_n34 10 5242880
def b3_n38 : Box := setCoordL b3_n37 7 6291456
def b3_n39 : Box := setCoordR b3_n37 7 6291456
def b3_n40 : Box := setCoordL b3_n38 9 3452928
def b3_n41 : Box := setCoordR b3_n38 9 3452928
def b3_n42 : Box := setCoordL b3_n40 1 4194304
def b3_n43 : Box := setCoordR b3_n40 1 4194304
def b3_n44 : Box := setCoordL b3_n42 6 4194304
def b3_n45 : Box := setCoordR b3_n42 6 4194304
def b3_n46 : Box := setCoordL b3_n44 5 3932160
def b3_n47 : Box := setCoordR b3_n44 5 3932160
def b3_n48 : Box := setCoordL b3_n47 10 9175040
def b3_n49 : Box := setCoordR b3_n47 10 9175040
def b3_n50 : Box := setCoordL b3_n49 9 (-3265536)
def b3_n51 : Box := setCoordR b3_n49 9 (-3265536)
def b3_n52 : Box := setCoordL b3_n51 5 6881280
def b3_n53 : Box := setCoordR b3_n51 5 6881280
def b3_n54 : Box := setCoordL b3_n53 10 18022400
def b3_n55 : Box := setCoordR b3_n53 10 18022400
def b3_n56 : Box := setCoordL b3_n54 2 3145728
def b3_n57 : Box := setCoordR b3_n54 2 3145728
def b3_n58 : Box := setCoordL b3_n56 5 9093120
def b3_n59 : Box := setCoordR b3_n56 5 9093120
def b3_n60 : Box := setCoordL b3_n59 10 15810560
def b3_n61 : Box := setCoordR b3_n59 10 15810560
def b3_n62 : Box := setCoordL b3_n60 1 3145728
def b3_n63 : Box := setCoordR b3_n60 1 3145728
def b3_n64 : Box := setCoordL b3_n62 6 3145728
def b3_n65 : Box := setCoordR b3_n62 6 3145728
def b3_n66 : Box := setCoordL b3_n64 3 2097152
def b3_n67 : Box := setCoordR b3_n64 3 2097152
def b3_n68 : Box := setCoordL b3_n66 8 2097152
def b3_n69 : Box := setCoordR b3_n66 8 2097152
def b3_n70 : Box := setCoordL b3_n68 5 14069760
def b3_n71 : Box := setCoordR b3_n68 5 14069760
def b3_n72 : Box := setCoordL b3_n70 10 10833920
def b3_n73 : Box := setCoordR b3_n70 10 10833920
def b3_n74 : Box := setCoordL b3_n73 7 1572864
def b3_n75 : Box := setCoordR b3_n73 7 1572864
def b3_n76 : Box := setCoordL b3_n75 3 1572864
def b3_n77 : Box := setCoordR b3_n75 3 1572864
def b3_n78 : Box := setCoordL b3_n76 8 1572864
def b3_n79 : Box := setCoordR b3_n76 8 1572864
def b3_n80 : Box := setCoordL b3_n78 7 3932160
def b3_n81 : Box := setCoordR b3_n78 7 3932160
def b3_n82 : Box := setCoordL b3_n80 2 786432
def b3_n83 : Box := setCoordR b3_n80 2 786432
def b3_n84 : Box := setCoordL b3_n83 2 1376256
def b3_n85 : Box := setCoordR b3_n83 2 1376256
def b3_n86 : Box := setCoordL b3_n85 10 14566400
def b3_n87 : Box := setCoordR b3_n85 10 14566400
def b3_n88 : Box := setCoordL b3_n86 7 3342336
def b3_n89 : Box := setCoordR b3_n86 7 3342336
def b3_n90 : Box := setCoordL b3_n88 4 (-1376256)
def b3_n91 : Box := setCoordR b3_n88 4 (-1376256)
def b3_n92 : Box := setCoordL b3_n90 9 (-1585920)
def b3_n93 : Box := setCoordR b3_n90 9 (-1585920)
def b3_n94 : Box := setCoordL b3_n92 6 2359296
def b3_n95 : Box := setCoordR b3_n92 6 2359296
def b3_n96 : Box := setCoordL b3_n94 5 10337280
def b3_n97 : Box := setCoordR b3_n94 5 10337280
def b3_n98 : Box := setCoordL b3_n97 4 (-2703360)
def b3_n99 : Box := setCoordR b3_n97 4 (-2703360)
def b3_n100 : Box := setCoordL b3_n99 9 (-2845632)
def b3_n101 : Box := setCoordR b3_n99 9 (-2845632)
def b3_n102 : Box := setCoordL b3_n101 3 786432
def b3_n103 : Box := setCoordR b3_n101 3 786432
def b3_n104 : Box := setCoordL b3_n102 8 786432
def b3_n105 : Box := setCoordR b3_n102 8 786432
def b3_n106 : Box := setCoordL b3_n104 8 589824
def b3_n107 : Box := setCoordR b3_n104 8 589824
def b3_n108 : Box := setCoordL b3_n106 10 13633280
def b3_n109 : Box := setCoordR b3_n106 10 13633280
def b3_n110 : Box := setCoordL b3_n108 6 1769472
def b3_n111 : Box := setCoordR b3_n108 6 1769472
def b3_n112 : Box := setCoordL b3_n110 3 589824
def b3_n113 : Box := setCoordR b3_n110 3 589824
def b3_n114 : Box := setCoordL b3_n112 8 442368
def b3_n115 : Box := setCoordR b3_n112 8 442368
def b3_n116 : Box := setCoordL b3_n114 1 786432
def b3_n117 : Box := setCoordR b3_n114 1 786432
def b3_n118 : Box := setCoordL b3_n116 3 442368
def b3_n119 : Box := setCoordR b3_n116 3 442368
def b3_n120 : Box := setCoordL b3_n118 0 2516582
def b3_n121 : Box := setCoordR b3_n118 0 2516582
def b3_n122 : Box := setCoordL b3_n120 5 13136640
def b3_n123 : Box := setCoordR b3_n120 5 13136640
def b3_n124 : Box := setCoordL b3_n122 6 1327104
def b3_n125 : Box := setCoordR b3_n122 6 1327104
def b3_n126 : Box := setCoordL b3_n124 4 (-2371584)
def b3_n127 : Box := setCoordR b3_n124 4 (-2371584)
def b3_n128 : Box := setCoordL b3_n127 9 (-2530704)
def b3_n129 : Box := setCoordR b3_n127 9 (-2530704)
def b3_n130 : Box := setCoordL b3_n129 9 (-1822116)
def b3_n131 : Box := setCoordR b3_n129 9 (-1822116)
def b3_n132 : Box := setCoordL b3_n130 6 995328
def b3_n133 : Box := setCoordR b3_n130 6 995328
def b3_n134 : Box := setCoordL b3_n132 5 12436800
def b3_n135 : Box := setCoordR b3_n132 5 12436800
def b3_n136 : Box := setCoordL b3_n134 10 11533760
def b3_n137 : Box := setCoordR b3_n134 10 11533760
def b3_n138 : Box := setCoordL b3_n137 5 10862160
def b3_n139 : Box := setCoordR b3_n137 5 10862160
def b3_n140 : Box := setCoordL b3_n139 0 2264923
def b3_n141 : Box := setCoordR b3_n139 0 2264923
def b3_n142 : Box := setCoordL b3_n117 1 2555904
def b3_n143 : Box := setCoordR b3_n117 1 2555904
def b3_n144 : Box := setCoordL b3_n142 6 1327104
def b3_n145 : Box := setCoordR b3_n142 6 1327104
def b3_n146 : Box := setCoordL b3_n144 4 (-2371584)
def b3_n147 : Box := setCoordR b3_n144 4 (-2371584)
def b3_n148 : Box := setCoordL b3_n147 2 1818624
def b3_n149 : Box := setCoordR b3_n147 2 1818624
def b3_n150 : Box := setCoordL b3_n149 0 2181037
def b3_n151 : Box := setCoordR b3_n149 0 2181037
def b3_n152 : Box := setCoordL b3_n151 5 11270400
def b3_n153 : Box := setCoordR b3_n151 5 11270400
def b3_n154 : Box := setCoordL b3_n153 5 13369920
def b3_n155 : Box := setCoordR b3_n153 5 13369920
def b3_n156 : Box := setCoordL b3_n154 10 11533760
def b3_n157 : Box := setCoordR b3_n154 10 11533760
def b3_n158 : Box := setCoordL b3_n157 6 995328
def b3_n159 : Box := setCoordR b3_n157 6 995328
def b3_n160 : Box := setCoordL b3_n158 1 2113536
def b3_n161 : Box := setCoordR b3_n158 1 2113536
def b3_n162 : Box := setCoordL b3_n160 0 2432696
def b3_n163 : Box := setCoordR b3_n160 0 2432696
def b3_n164 : Box := setCoordL b3_n93 9 (-326208)
def b3_n165 : Box := setCoordR b3_n93 9 (-326208)
def b3_n166 : Box := setCoordL b3_n164 5 10337280
def b3_n167 : Box := setCoordR b3_n164 5 10337280
def b3_n168 : Box := setCoordL b3_n167 4 (-2703360)
def b3_n169 : Box := setCoordR b3_n167 4 (-2703360)
def b3_n170 : Box := setCoordL b3_n169 3 786432
def b3_n171 : Box := setCoordR b3_n169 3 786432
def b3_n172 : Box := setCoordL b3_n170 8 786432
def b3_n173 : Box := setCoordR b3_n170 8 786432
def b3_n174 : Box := setCoordL b3_n172 9 (-641136)
def b3_n175 : Box := setCoordR b3_n172 9 (-641136)
def b3_n176 : Box := setCoordL b3_n174 1 2359296
def b3_n177 : Box := setCoordR b3_n174 1 2359296
def b3_n178 : Box := setCoordL b3_n176 4 (-2371584)
def b3_n179 : Box := setCoordR b3_n176 4 (-2371584)
def b3_n180 : Box := setCoordL b3_n179 9 (-877332)
def b3_n181 : Box := setCoordR b3_n179 9 (-877332)
def b3_n182 : Box := setCoordL b3_n180 5 13136640
def b3_n183 : Box := setCoordR b3_n180 5 13136640
def b3_n184 : Box := setCoordL b3_n182 3 393216
def b3_n185 : Box := setCoordR b3_n182 3 393216
def b3_n186 : Box := setCoordL b3_n184 8 393216
def b3_n187 : Box := setCoordR b3_n184 8 393216
def b3_n188 : Box := setCoordL b3_n186 2 1818624
def b3_n189 : Box := setCoordR b3_n186 2 1818624
def b3_n190 : Box := setCoordL b3_n189 4 (-2122752)
def b3_n191 : Box := setCoordR b3_n189 4 (-2122752)
def b3_n192 : Box := setCoordL b3_n191 0 2181037
def b3_n193 : Box := setCoordR b3_n191 0 2181037
def b3_n194 : Box := setCoordL b3_n193 6 2359296
def b3_n195 : Box := setCoordR b3_n193 6 2359296
def b3_n196 : Box := setCoordL b3_n194 1 1769472
def b3_n197 : Box := setCoordR b3_n194 1 1769472
def b3_n198 : Box := setCoordL b3_n196 6 1769472
def b3_n199 : Box := setCoordR b3_n196 6 1769472
def b3_n200 : Box := setCoordL b3_n198 9 (-1231626)
def b3_n201 : Box := setCoordR b3_n198 9 (-1231626)
def b3_n202 : Box := setCoordL b3_n165 9 618576
def b3_n203 : Box := setCoordR b3_n165 9 618576
def b3_n204 : Box := setCoordL b3_n202 6 786432
def b3_n205 : Box := setCoordR b3_n202 6 786432
def b3_n206 : Box := setCoordL b3_n205 5 10337280
def b3_n207 : Box := setCoordR b3_n205 5 10337280
def b3_n208 : Box := setCoordL b3_n207 6 1376256
def b3_n209 : Box := setCoordR b3_n207 6 1376256
def b3_n210 : Box := setCoordL b3_n209 1 2359296
def b3_n211 : Box := setCoordR b3_n209 1 2359296
def b3_n212 : Box := setCoordL b3_n210 6 1818624
def b3_n213 : Box := setCoordR b3_n210 6 1818624
def b3_n214 : Box := setCoordL b3_n213 4 (-2703360)
def b3_n215 : Box := setCoordR b3_n213 4 (-2703360)
def b3_n216 : Box := setCoordL b3_n215 3 786432
def b3_n217 : Box := setCoordR b3_n215 3 786432
def b3_n218 : Box := setCoordL b3_n216 8 393216
def b3_n219 : Box := setCoordR b3_n216 8 393216
def b3_n220 : Box := setCoordL b3_n219 0 2348810
def b3_n221 : Box := setCoordR b3_n219 0 2348810
def b3_n222 : Box := setCoordL b3_n203 1 786432
def b3_n223 : Box := setCoordR b3_n203 1 786432
def b3_n224 : Box := setCoordL b3_n222 3 786432
def b3_n225 : Box := setCoordR b3_n222 3 786432
def b3_n226 : Box := setCoordL b3_n224 3 589824
def b3_n227 : Box := setCoordR b3_n224 3 589824
def b3_n228 : Box := setCoordL b3_n226 3 442368
def b3_n229 : Box := setCoordR b3_n226 3 442368
def b3_n230 : Box := setCoordL b3_n228 6 786432
def b3_n231 : Box := setCoordR b3_n228 6 786432
def b3_n232 : Box := setCoordL b3_n230 5 10337280
def b3_n233 : Box := setCoordR b3_n230 5 10337280
def b3_n234 : Box := setCoordL b3_n233 4 (-2703360)
def b3_n235 : Box := setCoordR b3_n233 4 (-2703360)
def b3_n236 : Box := setCoordL b3_n235 8 786432
def b3_n237 : Box := setCoordR b3_n235 8 786432
def b3_n238 : Box := setCoordL b3_n236 8 589824
def b3_n239 : Box := setCoordR b3_n236 8 589824
def b3_n240 : Box := setCoordL b3_n238 8 442368
def b3_n241 : Box := setCoordR b3_n238 8 442368
def b3_n242 : Box := setCoordL b3_n240 10 13633280
def b3_n243 : Box := setCoordR b3_n240 10 13633280
def b3_n244 : Box := setCoordL b3_n242 9 2744340
def b3_n245 : Box := setCoordR b3_n242 9 2744340
def b3_n246 : Box := setCoordL b3_n244 0 2516582
def b3_n247 : Box := setCoordR b3_n244 0 2516582
def b3_n248 : Box := setCoordL b3_n246 5 13136640
def b3_n249 : Box := setCoordR b3_n246 5 13136640
def b3_n250 : Box := setCoordL b3_n248 2 2703360
def b3_n251 : Box := setCoordR b3_n248 2 2703360
def b3_n252 : Box := setCoordL b3_n250 7 2015232
def b3_n253 : Box := setCoordR b3_n250 7 2015232
def b3_n254 : Box := setCoordL b3_n253 0 2139094
def b3_n255 : Box := setCoordR b3_n253 0 2139094
def b3_n256 : Box := setCoordL b3_n255 0 2327838
def b3_n257 : Box := setCoordR b3_n255 0 2327838
def b3_n258 : Box := setCoordL b3_n231 5 10337280
def b3_n259 : Box := setCoordR b3_n231 5 10337280
def b3_n260 : Box := setCoordL b3_n259 9 2744340
def b3_n261 : Box := setCoordR b3_n259 9 2744340
def b3_n262 : Box := setCoordL b3_n260 4 (-2703360)
def b3_n263 : Box := setCoordR b3_n260 4 (-2703360)
def b3_n264 : Box := setCoordL b3_n263 6 1376256
def b3_n265 : Box := setCoordR b3_n263 6 1376256
def b3_n266 : Box := setCoordL b3_n264 5 13136640
def b3_n267 : Box := setCoordR b3_n264 5 13136640
def b3_n268 : Box := setCoordL b3_n266 8 786432
def b3_n269 : Box := setCoordR b3_n266 8 786432
def b3_n270 : Box := setCoordL b3_n268 0 2181037
def b3_n271 : Box := setCoordR b3_n268 0 2181037
def b3_n272 : Box := setCoordL b3_n271 0 2432696
def b3_n273 : Box := setCoordR b3_n271 0 2432696
def b3_n274 : Box := setCoordL b3_n265 9 2212899
def b3_n275 : Box := setCoordR b3_n265 9 2212899
def b3_n276 : Box := setCoordL b3_n274 0 2181037
def b3_n277 : Box := setCoordR b3_n274 0 2181037
def b3_n278 : Box := setCoordL b3_n277 5 13136640
def b3_n279 : Box := setCoordR b3_n277 5 13136640
def b3_n280 : Box := setCoordL b3_n278 2 1818624
def b3_n281 : Box := setCoordR b3_n278 2 1818624
def b3_n282 : Box := setCoordL b3_n281 7 2015232
def b3_n283 : Box := setCoordR b3_n281 7 2015232
def b3_n284 : Box := setCoordL b3_n283 2 2813952
def b3_n285 : Box := setCoordR b3_n283 2 2813952
def b3_n286 : Box := setCoordL b3_n284 10 11767040
def b3_n287 : Box := setCoordR b3_n284 10 11767040
def b3_n288 : Box := setCoordL b3_n287 6 2703360
def b3_n289 : Box := setCoordR b3_n287 6 2703360
def b3_n290 : Box := setCoordL b3_n288 5 11037120
def b3_n291 : Box := setCoordR b3_n288 5 11037120
def b3_n292 : Box := setCoordL b3_n291 9 1017156
def b3_n293 : Box := setCoordR b3_n291 9 1017156
def b3_n294 : Box := setCoordL b3_n293 0 2306866
def b3_n295 : Box := setCoordR b3_n293 0 2306866
def b3_n296 : Box := setCoordL b3_n295 6 2039808
def b3_n297 : Box := setCoordR b3_n295 6 2039808
def b3_n298 : Box := setCoordL b3_n223 5 10337280
def b3_n299 : Box := setCoordR b3_n223 5 10337280
def b3_n300 : Box := setCoordL b3_n299 4 (-2703360)
def b3_n301 : Box := setCoordR b3_n299 4 (-2703360)
def b3_n302 : Box := setCoordL b3_n301 4 (-2371584)
def b3_n303 : Box := setCoordR b3_n301 4 (-2371584)
def b3_n304 : Box := setCoordL b3_n303 9 2744340
def b3_n305 : Box := setCoordR b3_n303 9 2744340
def b3_n306 : Box := setCoordL b3_n304 6 786432
def b3_n307 : Box := setCoordR b3_n304 6 786432
def b3_n308 : Box := setCoordL b3_n306 1 2555904
def b3_n309 : Box := setCoordR b3_n306 1 2555904
def b3_n310 : Box := setCoordL b3_n308 3 1179648
def b3_n311 : Box := setCoordR b3_n308 3 1179648
def b3_n312 : Box := setCoordL b3_n310 8 786432
def b3_n313 : Box := setCoordR b3_n310 8 786432
def b3_n314 : Box := setCoordL b3_n312 8 589824
def b3_n315 : Box := setCoordR b3_n312 8 589824
def b3_n316 : Box := setCoordL b3_n314 0 2181037
def b3_n317 : Box := setCoordR b3_n314 0 2181037
def b3_n318 : Box := setCoordL b3_n317 5 13136640
def b3_n319 : Box := setCoordR b3_n317 5 13136640
def b3_n320 : Box := setCoordL b3_n318 5 11037120
def b3_n321 : Box := setCoordR b3_n318 5 11037120
def b3_n322 : Box := setCoordL b3_n321 4 (-2122752)
def b3_n323 : Box := setCoordR b3_n321 4 (-2122752)
def b3_n324 : Box := setCoordL b3_n323 2 1818624
def b3_n325 : Box := setCoordR b3_n323 2 1818624
def b3_n326 : Box := setCoordL b3_n325 7 2015232
def b3_n327 : Box := setCoordR b3_n325 7 2015232
def b3_n328 : Box := setCoordL b3_n327 8 442368
def b3_n329 : Box := setCoordR b3_n327 8 442368
def b3_n330 : Box := setCoordL b3_n328 0 2306866
def b3_n331 : Box := setCoordR b3_n328 0 2306866
def b3_n332 : Box := setCoordL b3_n331 0 2495610
def b3_n333 : Box := setCoordR b3_n331 0 2495610
def b3_n334 : Box := setCoordL b3_n307 1 2555904
def b3_n335 : Box := setCoordR b3_n307 1 2555904
def b3_n336 : Box := setCoordL b3_n334 6 1376256
def b3_n337 : Box := setCoordR b3_n334 6 1376256
def b3_n338 : Box := setCoordL b3_n336 3 1179648
def b3_n339 : Box := setCoordR b3_n336 3 1179648
def b3_n340 : Box := setCoordL b3_n338 8 786432
def b3_n341 : Box := setCoordR b3_n338 8 786432
def b3_n342 : Box := setCoordL b3_n340 0 2181037
def b3_n343 : Box := setCoordR b3_n340 0 2181037
def b3_n344 : Box := setCoordL b3_n343 5 13136640
def b3_n345 : Box := setCoordR b3_n343 5 13136640
def b3_n346 : Box := setCoordL b3_n344 1 2113536
def b3_n347 : Box := setCoordR b3_n344 1 2113536
def b3_n348 : Box := setCoordL b3_n346 10 11767040
def b3_n349 : Box := setCoordR b3_n346 10 11767040
def b3_n350 : Box := setCoordL b3_n349 5 11037120
def b3_n351 : Box := setCoordR b3_n349 5 11037120
def b3_n352 : Box := setCoordL b3_n351 0 2432696
def b3_n353 : Box := setCoordR b3_n351 0 2432696
def b3_n354 : Box := setCoordL b3_n337 9 2212899
def b3_n355 : Box := setCoordR b3_n337 9 2212899
def b3_n356 : Box := setCoordL b3_n354 10 13633280
def b3_n357 : Box := setCoordR b3_n354 10 13633280
def b3_n358 : Box := setCoordL b3_n356 3 1179648
def b3_n359 : Box := setCoordR b3_n356 3 1179648
def b3_n360 : Box := setCoordL b3_n358 0 2181037
def b3_n361 : Box := setCoordR b3_n358 0 2181037
def b3_n362 : Box := setCoordL b3_n361 5 13136640
def b3_n363 : Box := setCoordR b3_n361 5 13136640
def b3_n364 : Box := setCoordL b3_n362 1 2113536
def b3_n365 : Box := setCoordR b3_n362 1 2113536
def b3_n366 : Box := setCoordL b3_n364 6 2703360
def b3_n367 : Box := setCoordR b3_n364 6 2703360
def b3_n368 : Box := setCoordL b3_n366 5 11037120
def b3_n369 : Box := setCoordR b3_n366 5 11037120
def b3_n370 : Box := setCoordL b3_n369 10 11533760
def b3_n371 : Box := setCoordR b3_n369 10 11533760
def b3_n372 : Box := setCoordL b3_n371 9 1017156
def b3_n373 : Box := setCoordR b3_n371 9 1017156
def b3_n374 : Box := setCoordL b3_n373 10 12058640
def b3_n375 : Box := setCoordR b3_n373 10 12058640
def b3_n376 : Box := setCoordL b3_n375 8 1179648
def b3_n377 : Box := setCoordR b3_n375 8 1179648
def b3_n378 : Box := setCoordL b3_n376 1 1781760
def b3_n379 : Box := setCoordR b3_n376 1 1781760
def b3_n380 : Box := setCoordL b3_n378 0 2432696
def b3_n381 : Box := setCoordR b3_n378 0 2432696
def b3_n382 : Box := setCoordL b3_n91 9 (-1585920)
def b3_n383 : Box := setCoordR b3_n91 9 (-1585920)
def b3_n384 : Box := setCoordL b3_n382 9 (-2845632)
def b3_n385 : Box := setCoordR b3_n382 9 (-2845632)
def b3_n386 : Box := setCoordL b3_n385 5 10337280
def b3_n387 : Box := setCoordR b3_n385 5 10337280
def b3_n388 : Box := setCoordL b3_n387 4 (-49152)
def b3_n389 : Box := setCoordR b3_n387 4 (-49152)
def b3_n390 : Box := setCoordL b3_n388 8 1179648
def b3_n391 : Box := setCoordR b3_n388 8 1179648
def b3_n392 : Box := setCoordL b3_n390 8 884736
def b3_n393 : Box := setCoordR b3_n390 8 884736
def b3_n394 : Box := setCoordL b3_n392 10 13633280
def b3_n395 : Box := setCoordR b3_n392 10 13633280
def b3_n396 : Box := setCoordL b3_n394 3 1179648
def b3_n397 : Box := setCoordR b3_n394 3 1179648
def b3_n398 : Box := setCoordL b3_n396 9 (-2530704)
def b3_n399 : Box := setCoordR b3_n396 9 (-2530704)
def b3_n400 : Box := setCoordL b3_n399 9 (-2294508)
def b3_n401 : Box := setCoordR b3_n399 9 (-2294508)
def b3_n402 : Box := setCoordL b3_n401 3 884736
def b3_n403 : Box := setCoordR b3_n401 3 884736
def b3_n404 : Box := setCoordL b3_n402 4 (-712704)
def b3_n405 : Box := setCoordR b3_n402 4 (-712704)
def b3_n406 : Box := setCoordL b3_n404 6 2359296
def b3_n407 : Box := setCoordR b3_n404 6 2359296
def b3_n408 : Box := setCoordL b3_n406 3 663552
def b3_n409 : Box := setCoordR b3_n406 3 663552
def b3_n410 : Box := setCoordL b3_n408 8 442368
def b3_n411 : Box := setCoordR b3_n408 8 442368
def b3_n412 : Box := setCoordL b3_n410 2 1818624
def b3_n413 : Box := setCoordR b3_n410 2 1818624
def b3_n414 : Box := setCoordL b3_n413 9 (-2117361)
def b3_n415 : Box := setCoordR b3_n413 9 (-2117361)
def b3_n416 : Box := setCoordL b3_n415 3 497664
def b3_n417 : Box := setCoordR b3_n415 3 497664
def b3_n418 : Box := setCoordL b3_n416 4 (-1210368)
def b3_n419 : Box := setCoordR b3_n416 4 (-1210368)
def b3_n420 : Box := setCoordL b3_n418 1 2359296
def b3_n421 : Box := setCoordR b3_n418 1 2359296
def b3_n422 : Box := setCoordL b3_n420 1 589824
def b3_n423 : Box := setCoordR b3_n420 1 589824
def b3_n424 : Box := setCoordL b3_n423 9 (-1718781)
def b3_n425 : Box := setCoordR b3_n423 9 (-1718781)
def b3_n426 : Box := setCoordL b3_n389 4 2936832
def b3_n427 : Box := setCoordR b3_n389 4 2936832
def b3_n428 : Box := setCoordL b3_n426 1 786432
def b3_n429 : Box := setCoordR b3_n426 1 786432
def b3_n430 : Box := setCoordL b3_n428 4 697344
def b3_n431 : Box := setCoordR b3_n428 4 697344
def b3_n432 : Box := setCoordL b3_n431 3 786432
def b3_n433 : Box := setCoordR b3_n431 3 786432
def b3_n434 : Box := setCoordL b3_n432 8 1179648
def b3_n435 : Box := setCoordR b3_n432 8 1179648
def b3_n436 : Box := setCoordL b3_n434 8 884736
def b3_n437 : Box := setCoordR b3_n434 8 884736
def b3_n438 : Box := setCoordL b3_n436 3 589824
def b3_n439 : Box := setCoordR b3_n436 3 589824
def b3_n440 : Box := setCoordL b3_n438 3 442368
def b3_n441 : Box := setCoordR b3_n438 3 442368
def b3_n442 : Box := setCoordL b3_n440 4 1257216
def b3_n443 : Box := setCoordR b3_n440 4 1257216
def b3_n444 : Box := setCoordL b3_n443 5 13136640
def b3_n445 : Box := setCoordR b3_n443 5 13136640
def b3_n446 : Box := setCoordL b3_n444 6 2359296
def b3_n447 : Box := setCoordR b3_n444 6 2359296
def b3_n448 : Box := setCoordL b3_n446 10 13633280
def b3_n449 : Box := setCoordR b3_n446 10 13633280
def b3_n450 : Box := setCoordL b3_n448 8 663552
def b3_n451 : Box := setCoordR b3_n448 8 663552
def b3_n452 : Box := setCoordL b3_n450 6 589824
def b3_n453 : Box := setCoordR b3_n450 6 589824
def b3_n454 : Box := setCoordL b3_n452 0 2181037
def b3_n455 : Box := setCoordR b3_n452 0 2181037
def b3_n456 : Box := setCoordL b3_n455 0 2432696
def b3_n457 : Box := setCoordR b3_n455 0 2432696
def b3_n458 : Box := setCoordL b3_n453 9 (-2530704)
def b3_n459 : Box := setCoordR b3_n453 9 (-2530704)
def b3_n460 : Box := setCoordL b3_n459 2 1818624
def b3_n461 : Box := setCoordR b3_n459 2 1818624
def b3_n462 : Box := setCoordL b3_n461 0 2181037
def b3_n463 : Box := setCoordR b3_n461 0 2181037
def b3_n464 : Box := setCoordL b3_n463 6 1916928
def b3_n465 : Box := setCoordR b3_n463 6 1916928
def b3_n466 : Box := setCoordL b3_n464 4 2516928
def b3_n467 : Box := setCoordR b3_n464 4 2516928
def b3_n468 : Box := setCoordL b3_n466 5 11037120
def b3_n469 : Box := setCoordR b3_n466 5 11037120
def b3_n470 : Box := setCoordL b3_n469 0 2432696
def b3_n471 : Box := setCoordR b3_n469 0 2432696
def b3_n472 : Box := setCoordL b3_n429 8 1179648
def b3_n473 : Box := setCoordR b3_n429 8 1179648
def b3_n474 : Box := setCoordL b3_n472 6 786432
def b3_n475 : Box := setCoordR b3_n472 6 786432
def b3_n476 : Box := setCoordL b3_n474 8 589824
def b3_n477 : Box := setCoordR b3_n474 8 589824
def b3_n478 : Box := setCoordL b3_n476 8 442368
def b3_n479 : Box := setCoordR b3_n476 8 442368
def b3_n480 : Box := setCoordL b3_n478 10 13633280
def b3_n481 : Box := setCoordR b3_n478 10 13633280
def b3_n482 : Box := setCoordL b3_n480 0 2516582
def b3_n483 : Box := setCoordR b3_n480 0 2516582
def b3_n484 : Box := setCoordL b3_n482 4 2190336
def b3_n485 : Box := setCoordR b3_n482 4 2190336
def b3_n486 : Box := setCoordL b3_n484 1 2555904
def b3_n487 : Box := setCoordR b3_n484 1 2555904
def b3_n488 : Box := setCoordL b3_n486 5 13136640
def b3_n489 : Box := setCoordR b3_n486 5 13136640
def b3_n490 : Box := setCoordL b3_n488 3 1179648
def b3_n491 : Box := setCoordR b3_n488 3 1179648
def b3_n492 : Box := setCoordL b3_n490 4 510720
def b3_n493 : Box := setCoordR b3_n490 4 510720
def b3_n494 : Box := setCoordL b3_n493 4 930624
def b3_n495 : Box := setCoordR b3_n493 4 930624
def b3_n496 : Box := setCoordL b3_n495 4 1245552
def b3_n497 : Box := setCoordR b3_n495 4 1245552
def b3_n498 : Box := setCoordL b3_n497 9 (-2530704)
def b3_n499 : Box := setCoordR b3_n497 9 (-2530704)
def b3_n500 : Box := setCoordL b3_n499 2 1818624
def b3_n501 : Box := setCoordR b3_n499 2 1818624
def b3_n502 : Box := setCoordL b3_n501 7 2899968
def b3_n503 : Box := setCoordR b3_n501 7 2899968
def b3_n504 : Box := setCoordL b3_n502 0 2139094
def b3_n505 : Box := setCoordR b3_n502 0 2139094
def b3_n506 : Box := setCoordL b3_n505 0 2327838
def b3_n507 : Box := setCoordR b3_n505 0 2327838
def b3_n508 : Box := setCoordL b3_n475 9 (-2530704)
def b3_n509 : Box := setCoordR b3_n475 9 (-2530704)
def b3_n510 : Box := setCoordL b3_n509 6 2555904
def b3_n511 : Box := setCoordR b3_n509 6 2555904
def b3_n512 : Box := setCoordL b3_n510 10 13633280
def b3_n513 : Box := setCoordR b3_n510 10 13633280
def b3_n514 : Box := setCoordL b3_n512 3 1179648
def b3_n515 : Box := setCoordR b3_n512 3 1179648
def b3_n516 : Box := setCoordL b3_n514 4 697344
def b3_n517 : Box := setCoordR b3_n514 4 697344
def b3_n518 : Box := setCoordL b3_n517 1 2555904
def b3_n519 : Box := setCoordR b3_n517 1 2555904
def b3_n520 : Box := setCoordL b3_n518 4 1257216
def b3_n521 : Box := setCoordR b3_n518 4 1257216
def b3_n522 : Box := setCoordL b3_n521 5 13136640
def b3_n523 : Box := setCoordR b3_n521 5 13136640
def b3_n524 : Box := setCoordL b3_n522 4 2516928
def b3_n525 : Box := setCoordR b3_n522 4 2516928
def b3_n526 : Box := setCoordL b3_n524 2 1818624
def b3_n527 : Box := setCoordR b3_n524 2 1818624
def b3_n528 : Box := setCoordL b3_n527 0 2181037
def b3_n529 : Box := setCoordR b3_n527 0 2181037
def b3_n530 : Box := setCoordL b3_n529 5 11037120
def b3_n531 : Box := setCoordR b3_n529 5 11037120
def b3_n532 : Box := setCoordL b3_n531 6 2113536
def b3_n533 : Box := setCoordR b3_n531 6 2113536
def b3_n534 : Box := setCoordL b3_n532 10 11533760
def b3_n535 : Box := setCoordR b3_n532 10 11533760
def b3_n536 : Box := setCoordL b3_n535 4 2202000
def b3_n537 : Box := setCoordR b3_n535 4 2202000
def b3_n538 : Box := setCoordL b3_n536 9 (-2294508)
def b3_n539 : Box := setCoordR b3_n536 9 (-2294508)
def b3_n540 : Box := setCoordL b3_n539 7 2015232
def b3_n541 : Box := setCoordR b3_n539 7 2015232
def b3_n542 : Box := setCoordL b3_n541 0 2306866
def b3_n543 : Box := setCoordR b3_n541 0 2306866
def b3_n544 : Box := setCoordL b3_n543 1 1228800
def b3_n545 : Box := setCoordR b3_n543 1 1228800
def b3_n546 : Box := setCoordL b3_n545 0 2495610
def b3_n547 : Box := setCoordR b3_n545 0 2495610
def b3_n548 : Box := setCoordL b3_n383 4 (-49152)
def b3_n549 : Box := setCoordR b3_n383 4 (-49152)
def b3_n550 : Box := setCoordL b3_n548 5 10337280
def b3_n551 : Box := setCoordR b3_n548 5 10337280
def b3_n552 : Box := setCoordL b3_n551 9 (-326208)
def b3_n553 : Box := setCoordR b3_n551 9 (-326208)
def b3_n554 : Box := setCoordL b3_n552 10 13633280
def b3_n555 : Box := setCoordR b3_n552 10 13633280
def b3_n556 : Box := setCoordL b3_n554 8 1179648
def b3_n557 : Box := setCoordR b3_n554 8 1179648
def b3_n558 : Box := setCoordL b3_n556 2 1818624
def b3_n559 : Box := setCoordR b3_n556 2 1818624
def b3_n560 : Box := setCoordL b3_n559 2 2813952
def b3_n561 : Box := setCoordR b3_n559 2 2813952
def b3_n562 : Box := setCoordL b3_n560 8 884736
def b3_n563 : Box := setCoordR b3_n560 8 884736
def b3_n564 : Box := setCoordL b3_n562 7 2899968
def b3_n565 : Box := setCoordR b3_n562 7 2899968
def b3_n566 : Box := setCoordL b3_n564 7 1904640
def b3_n567 : Box := setCoordR b3_n564 7 1904640
def b3_n568 : Box := setCoordL b3_n567 1 786432
def b3_n569 : Box := setCoordR b3_n567 1 786432
def b3_n570 : Box := setCoordL b3_n568 3 786432
def b3_n571 : Box := setCoordR b3_n568 3 786432
def b3_n572 : Box := setCoordL b3_n570 3 589824
def b3_n573 : Box := setCoordR b3_n570 3 589824
def b3_n574 : Box := setCoordL b3_n572 3 442368
def b3_n575 : Box := setCoordR b3_n572 3 442368
def b3_n576 : Box := setCoordL b3_n574 6 786432
def b3_n577 : Box := setCoordR b3_n574 6 786432
def b3_n578 : Box := setCoordL b3_n576 0 2348810
def b3_n579 : Box := setCoordR b3_n576 0 2348810
def b3_n580 : Box := setCoordL b3_n577 6 2555904
def b3_n581 : Box := setCoordR b3_n577 6 2555904
def b3_n582 : Box := setCoordL b3_n580 0 2516582
def b3_n583 : Box := setCoordR b3_n580 0 2516582
def b3_n584 : Box := setCoordL b3_n582 5 13136640
def b3_n585 : Box := setCoordR b3_n582 5 13136640
def b3_n586 : Box := setCoordL b3_n584 0 2139094
def b3_n587 : Box := setCoordR b3_n584 0 2139094
def b3_n588 : Box := setCoordL b3_n587 6 1228800
def b3_n589 : Box := setCoordR b3_n587 6 1228800
def b3_n590 : Box := setCoordL b3_n589 6 1892352
def b3_n591 : Box := setCoordR b3_n589 6 1892352
def b3_n592 : Box := setCoordL b3_n569 6 786432
def b3_n593 : Box := setCoordR b3_n569 6 786432
def b3_n594 : Box := setCoordL b3_n592 1 2555904
def b3_n595 : Box := setCoordR b3_n592 1 2555904
def b3_n596 : Box := setCoordL b3_n594 3 1179648
def b3_n597 : Box := setCoordR b3_n594 3 1179648
def b3_n598 : Box := setCoordL b3_n596 8 442368
def b3_n599 : Box := setCoordR b3_n596 8 442368
def b3_n600 : Box := setCoordL b3_n598 0 2516582
def b3_n601 : Box := setCoordR b3_n598 0 2516582
def b3_n602 : Box := setCoordL b3_n600 5 13136640
def b3_n603 : Box := setCoordR b3_n600 5 13136640
def b3_n604 : Box := setCoordL b3_n602 5 11037120
def b3_n605 : Box := setCoordR b3_n602 5 11037120
def b3_n606 : Box := setCoordL b3_n605 0 2139094
def b3_n607 : Box := setCoordR b3_n605 0 2139094
def b3_n608 : Box := setCoordL b3_n607 1 1671168
def b3_n609 : Box := setCoordR b3_n607 1 1671168
def b3_n610 : Box := setCoordL b3_n593 3 1179648
def b3_n611 : Box := setCoordR b3_n593 3 1179648
def b3_n612 : Box := setCoordL b3_n610 3 884736
def b3_n613 : Box := setCoordR b3_n610 3 884736
def b3_n614 : Box := setCoordL b3_n612 0 2181037
def b3_n615 : Box := setCoordR b3_n612 0 2181037
def b3_n616 : Box := setCoordL b3_n615 1 2555904
def b3_n617 : Box := setCoordR b3_n615 1 2555904
def b3_n618 : Box := setCoordL b3_n616 6 2555904
def b3_n619 : Box := setCoordR b3_n616 6 2555904
def b3_n620 : Box := setCoordL b3_n618 5 11270400
def b3_n621 : Box := setCoordR b3_n618 5 11270400
def b3_n622 : Box := setCoordL b3_n621 5 13369920
def b3_n623 : Box := setCoordR b3_n621 5 13369920
def b3_n624 : Box := setCoordL b3_n622 10 11533760
def b3_n625 : Box := setCoordR b3_n622 10 11533760
def b3_n626 : Box := setCoordL b3_n625 3 663552
def b3_n627 : Box := setCoordR b3_n625 3 663552
def b3_n628 : Box := setCoordL b3_n626 8 663552
def b3_n629 : Box := setCoordR b3_n626 8 663552
def b3_n630 : Box := setCoordL b3_n628 0 2306866
def b3_n631 : Box := setCoordR b3_n628 0 2306866
def b3_n632 : Box := setCoordL b3_n631 1 1228800
def b3_n633 : Box := setCoordR b3_n631 1 1228800
def b3_n634 : Box := setCoordL b3_n633 6 1671168
def b3_n635 : Box := setCoordR b3_n633 6 1671168
def b3_n636 : Box := setCoordL b3_n553 9 2508144
def b3_n637 : Box := setCoordR b3_n553 9 2508144
def b3_n638 : Box := setCoordL b3_n636 1 786432
def b3_n639 : Box := setCoordR b3_n636 1 786432
def b3_n640 : Box := setCoordL b3_n638 3 786432
def b3_n641 : Box := setCoordR b3_n638 3 786432
def b3_n642 : Box := setCoordL b3_n640 3 589824
def b3_n643 : Box := setCoordR b3_n640 3 589824
def b3_n644 : Box := setCoordL b3_n642 3 442368
def b3_n645 : Box := setCoordR b3_n642 3 442368
def b3_n646 : Box := setCoordL b3_n644 6 786432
def b3_n647 : Box := setCoordR b3_n644 6 786432
def b3_n648 : Box := setCoordL b3_n646 8 786432
def b3_n649 : Box := setCoordR b3_n646 8 786432
def b3_n650 : Box := setCoordL b3_n648 8 589824
def b3_n651 : Box := setCoordR b3_n648 8 589824
def b3_n652 : Box := setCoordL b3_n650 0 2516582
def b3_n653 : Box := setCoordR b3_n650 0 2516582
def b3_n654 : Box := setCoordL b3_n652 5 13136640
def b3_n655 : Box := setCoordR b3_n652 5 13136640
def b3_n656 : Box := setCoordL b3_n654 10 13633280
def b3_n657 : Box := setCoordR b3_n654 10 13633280
def b3_n658 : Box := setCoordL b3_n656 5 12436800
def b3_n659 : Box := setCoordR b3_n656 5 12436800
def b3_n660 : Box := setCoordL b3_n658 0 2264923
def b3_n661 : Box := setCoordR b3_n658 0 2264923
def b3_n662 : Box := setCoordL b3_n647 9 382380
def b3_n663 : Box := setCoordR b3_n647 9 382380
def b3_n664 : Box := setCoordL b3_n662 2 1818624
def b3_n665 : Box := setCoordR b3_n662 2 1818624
def b3_n666 : Box := setCoordL b3_n665 2 2813952
def b3_n667 : Box := setCoordR b3_n665 2 2813952
def b3_n668 : Box := setCoordL b3_n666 10 13633280
def b3_n669 : Box := setCoordR b3_n666 10 13633280
def b3_n670 : Box := setCoordL b3_n668 6 2555904
def b3_n671 : Box := setCoordR b3_n668 6 2555904
def b3_n672 : Box := setCoordL b3_n670 8 1179648
def b3_n673 : Box := setCoordR b3_n670 8 1179648
def b3_n674 : Box := setCoordL b3_n672 0 2516582
def b3_n675 : Box := setCoordR b3_n672 0 2516582
def b3_n676 : Box := setCoordL b3_n674 5 13136640
def b3_n677 : Box := setCoordR b3_n674 5 13136640
def b3_n678 : Box := setCoordL b3_n676 5 11037120
def b3_n679 : Box := setCoordR b3_n676 5 11037120
def b3_n680 : Box := setCoordL b3_n679 7 2899968
def b3_n681 : Box := setCoordR b3_n679 7 2899968
def b3_n682 : Box := setCoordL b3_n680 0 2139094
def b3_n683 : Box := setCoordR b3_n680 0 2139094
def b3_n684 : Box := setCoordL b3_n683 6 1671168
def b3_n685 : Box := setCoordR b3_n683 6 1671168
def b3_n686 : Box := setCoordL b3_n663 6 1376256
def b3_n687 : Box := setCoordR b3_n663 6 1376256
def b3_n688 : Box := setCoordL b3_n686 5 13136640
def b3_n689 : Box := setCoordR b3_n686 5 13136640
def b3_n690 : Box := setCoordL b3_n688 8 786432
def b3_n691 : Box := setCoordR b3_n688 8 786432
def b3_n692 : Box := setCoordL b3_n690 0 2181037
def b3_n693 : Box := setCoordR b3_n690 0 2181037
def b3_n694 : Box := setCoordL b3_n693 0 2432696
def b3_n695 : Box := setCoordR b3_n693 0 2432696
def b3_n696 : Box := setCoordL b3_n687 0 2181037
def b3_n697 : Box := setCoordR b3_n687 0 2181037
def b3_n698 : Box := setCoordL b3_n697 2 1818624
def b3_n699 : Box := setCoordR b3_n697 2 1818624
def b3_n700 : Box := setCoordL b3_n699 7 2015232
def b3_n701 : Box := setCoordR b3_n699 7 2015232
def b3_n702 : Box := setCoordL b3_n701 2 2813952
def b3_n703 : Box := setCoordR b3_n701 2 2813952
def b3_n704 : Box := setCoordL b3_n702 5 13136640
def b3_n705 : Box := setCoordR b3_n702 5 13136640
def b3_n706 : Box := setCoordL b3_n704 5 11037120
def b3_n707 : Box := setCoordR b3_n704 5 11037120
def b3_n708 : Box := setCoordL b3_n707 6 2703360
def b3_n709 : Box := setCoordR b3_n707 6 2703360
def b3_n710 : Box := setCoordL b3_n708 0 2432696
def b3_n711 : Box := setCoordR b3_n708 0 2432696
def b3_n712 : Box := setCoordL b3_n639 6 786432
def b3_n713 : Box := setCoordR b3_n639 6 786432
def b3_n714 : Box := setCoordL b3_n712 8 786432
def b3_n715 : Box := setCoordR b3_n712 8 786432
def b3_n716 : Box := setCoordL b3_n714 8 589824
def b3_n717 : Box := setCoordR b3_n714 8 589824
def b3_n718 : Box := setCoordL b3_n716 8 442368
def b3_n719 : Box := setCoordR b3_n716 8 442368
def b3_n720 : Box := setCoordL b3_n718 1 2555904
def b3_n721 : Box := setCoordR b3_n718 1 2555904
def b3_n722 : Box := setCoordL b3_n720 2 1818624
def b3_n723 : Box := setCoordR b3_n720 2 1818624
def b3_n724 : Box := setCoordL b3_n723 2 2813952
def b3_n725 : Box := setCoordR b3_n723 2 2813952
def b3_n726 : Box := setCoordL b3_n724 10 13633280
def b3_n727 : Box := setCoordR b3_n724 10 13633280
def b3_n728 : Box := setCoordL b3_n726 0 2516582
def b3_n729 : Box := setCoordR b3_n726 0 2516582
def b3_n730 : Box := setCoordL b3_n728 5 13136640
def b3_n731 : Box := setCoordR b3_n728 5 13136640
def b3_n732 : Box := setCoordL b3_n730 3 1179648
def b3_n733 : Box := setCoordR b3_n730 3 1179648
def b3_n734 : Box := setCoordL b3_n732 7 2899968
def b3_n735 : Box := setCoordR b3_n732 7 2899968
def b3_n736 : Box := setCoordL b3_n734 0 2390752
def b3_n737 : Box := setCoordR b3_n734 0 2390752
def b3_n738 : Box := setCoordL b3_n736 0 2202008
def b3_n739 : Box := setCoordR b3_n736 0 2202008
def b3_n740 : Box := setCoordL b3_n713 9 382380
def b3_n741 : Box := setCoordR b3_n713 9 382380
def b3_n742 : Box := setCoordL b3_n740 2 1818624
def b3_n743 : Box := setCoordR b3_n740 2 1818624
def b3_n744 : Box := setCoordL b3_n743 2 2813952
def b3_n745 : Box := setCoordR b3_n743 2 2813952
def b3_n746 : Box := setCoordL b3_n744 10 13633280
def b3_n747 : Box := setCoordR b3_n744 10 13633280
def b3_n748 : Box := setCoordL b3_n746 8 1179648
def b3_n749 : Box := setCoordR b3_n746 8 1179648
def b3_n750 : Box := setCoordL b3_n748 7 2899968
def b3_n751 : Box := setCoordR b3_n748 7 2899968
def b3_n752 : Box := setCoordL b3_n750 7 1904640
def b3_n753 : Box := setCoordR b3_n750 7 1904640
def b3_n754 : Box := setCoordL b3_n753 0 2181037
def b3_n755 : Box := setCoordR b3_n753 0 2181037
def b3_n756 : Box := setCoordL b3_n755 1 2555904
def b3_n757 : Box := setCoordR b3_n755 1 2555904
def b3_n758 : Box := setCoordL b3_n756 6 2555904
def b3_n759 : Box := setCoordR b3_n756 6 2555904
def b3_n760 : Box := setCoordL b3_n758 5 11270400
def b3_n761 : Box := setCoordR b3_n758 5 11270400
def b3_n762 : Box := setCoordL b3_n761 5 13369920
def b3_n763 : Box := setCoordR b3_n761 5 13369920
def b3_n764 : Box := setCoordL b3_n762 10 11533760
def b3_n765 : Box := setCoordR b3_n762 10 11533760
def b3_n766 : Box := setCoordL b3_n765 3 1179648
def b3_n767 : Box := setCoordR b3_n765 3 1179648
def b3_n768 : Box := setCoordL b3_n766 2 2067456
def b3_n769 : Box := setCoordR b3_n766 2 2067456
def b3_n770 : Box := setCoordL b3_n769 1 2113536
def b3_n771 : Box := setCoordR b3_n769 1 2113536
def b3_n772 : Box := setCoordL b3_n770 6 2113536
def b3_n773 : Box := setCoordR b3_n770 6 2113536
def b3_n774 : Box := setCoordL b3_n772 0 2432696
def b3_n775 : Box := setCoordR b3_n772 0 2432696
def b3_n776 : Box := setCoordL b3_n741 1 1376256
def b3_n777 : Box := setCoordR b3_n741 1 1376256
def b3_n778 : Box := setCoordL b3_n776 3 786432
def b3_n779 : Box := setCoordR b3_n776 3 786432
def b3_n780 : Box := setCoordL b3_n778 10 13633280
def b3_n781 : Box := setCoordR b3_n778 10 13633280
def b3_n782 : Box := setCoordL b3_n780 0 2516582
def b3_n783 : Box := setCoordR b3_n780 0 2516582
def b3_n784 : Box := setCoordL b3_n782 6 2555904
def b3_n785 : Box := setCoordR b3_n782 6 2555904
def b3_n786 : Box := setCoordL b3_n784 5 13136640
def b3_n787 : Box := setCoordR b3_n784 5 13136640
def b3_n788 : Box := setCoordL b3_n786 8 1179648
def b3_n789 : Box := setCoordR b3_n786 8 1179648
def b3_n790 : Box := setCoordL b3_n788 2 2703360
def b3_n791 : Box := setCoordR b3_n788 2 2703360
def b3_n792 : Box := setCoordL b3_n790 0 2390752
def b3_n793 : Box := setCoordR b3_n790 0 2390752
def b3_n794 : Box := setCoordL b3_n792 9 1976703
def b3_n795 : Box := setCoordR b3_n792 9 1976703
def b3_n796 : Box := setCoordL b3_n794 6 1228800
def b3_n797 : Box := setCoordR b3_n794 6 1228800
def b3_n798 : Box := setCoordL b3_n797 0 2202008
def b3_n799 : Box := setCoordR b3_n797 0 2202008
def b3_n800 : Box := setCoordL b3_n777 1 2703360
def b3_n801 : Box := setCoordR b3_n777 1 2703360
def b3_n802 : Box := setCoordL b3_n800 10 13633280
def b3_n803 : Box := setCoordR b3_n800 10 13633280
def b3_n804 : Box := setCoordL b3_n802 6 2555904
def b3_n805 : Box := setCoordR b3_n802 6 2555904
def b3_n806 : Box := setCoordL b3_n804 0 2181037
def b3_n807 : Box := setCoordR b3_n804 0 2181037
def b3_n808 : Box := setCoordL b3_n807 10 11533760
def b3_n809 : Box := setCoordR b3_n807 10 11533760
def b3_n810 : Box := setCoordL b3_n809 8 1179648
def b3_n811 : Box := setCoordR b3_n809 8 1179648
def b3_n812 : Box := setCoordL b3_n810 6 2113536
def b3_n813 : Box := setCoordR b3_n810 6 2113536
def b3_n814 : Box := setCoordL b3_n812 5 11270400
def b3_n815 : Box := setCoordR b3_n812 5 11270400
def b3_n816 : Box := setCoordL b3_n815 0 2432696
def b3_n817 : Box := setCoordR b3_n815 0 2432696
def b3_n818 : Box := setCoordL b3_n549 4 2936832
def b3_n819 : Box := setCoordR b3_n549 4 2936832
def b3_n820 : Box := setCoordL b3_n818 9 (-326208)
def b3_n821 : Box := setCoordR b3_n818 9 (-326208)
def b3_n822 : Box := setCoordL b3_n820 5 10337280
def b3_n823 : Box := setCoordR b3_n820 5 10337280
def b3_n824 : Box := setCoordL b3_n823 1 786432
def b3_n825 : Box := setCoordR b3_n823 1 786432
def b3_n826 : Box := setCoordL b3_n824 3 786432
def b3_n827 : Box := setCoordR b3_n824 3 786432
def b3_n828 : Box := setCoordL b3_n826 3 589824
def b3_n829 : Box := setCoordR b3_n826 3 589824
def b3_n830 : Box := setCoordL b3_n828 3 442368
def b3_n831 : Box := setCoordR b3_n828 3 442368
def b3_n832 : Box := setCoordL b3_n830 6 786432
def b3_n833 : Box := setCoordR b3_n830 6 786432
def b3_n834 : Box := setCoordL b3_n832 8 786432
def b3_n835 : Box := setCoordR b3_n832 8 786432
def b3_n836 : Box := setCoordL b3_n834 8 589824
def b3_n837 : Box := setCoordR b3_n834 8 589824
def b3_n838 : Box := setCoordL b3_n836 0 2181037
def b3_n839 : Box := setCoordR b3_n836 0 2181037
def b3_n840 : Box := setCoordL b3_n839 5 11270400
def b3_n841 : Box := setCoordR b3_n839 5 11270400
def b3_n842 : Box := setCoordL b3_n841 0 2432696
def b3_n843 : Box := setCoordR b3_n841 0 2432696
def b3_n844 : Box := setCoordL b3_n833 4 697344
def b3_n845 : Box := setCoordR b3_n833 4 697344
def b3_n846 : Box := setCoordL b3_n844 8 1179648
def b3_n847 : Box := setCoordR b3_n844 8 1179648
def b3_n848 : Box := setCoordL b3_n846 9 (-1270992)
def b3_n849 : Box := setCoordR b3_n846 9 (-1270992)
def b3_n850 : Box := setCoordL b3_n849 9 (-1034796)
def b3_n851 : Box := setCoordR b3_n849 9 (-1034796)
def b3_n852 : Box := setCoordL b3_n851 2 1818624
def b3_n853 : Box := setCoordR b3_n851 2 1818624
def b3_n854 : Box := setCoordL b3_n853 2 2813952
def b3_n855 : Box := setCoordR b3_n853 2 2813952
def b3_n856 : Box := setCoordL b3_n854 10 13633280
def b3_n857 : Box := setCoordR b3_n854 10 13633280
def b3_n858 : Box := setCoordL b3_n856 6 2555904
def b3_n859 : Box := setCoordR b3_n856 6 2555904
def b3_n860 : Box := setCoordL b3_n858 8 884736
def b3_n861 : Box := setCoordR b3_n858 8 884736
def b3_n862 : Box := setCoordL b3_n860 0 2516582
def b3_n863 : Box := setCoordR b3_n860 0 2516582
def b3_n864 : Box := setCoordL b3_n862 5 13136640
def b3_n865 : Box := setCoordR b3_n862 5 13136640
def b3_n866 : Box := setCoordL b3_n864 5 11037120
def b3_n867 : Box := setCoordR b3_n864 5 11037120
def b3_n868 : Box := setCoordL b3_n867 6 2113536
def b3_n869 : Box := setCoordR b3_n867 6 2113536
def b3_n870 : Box := setCoordL b3_n868 0 2264923
def b3_n871 : Box := setCoordR b3_n868 0 2264923
def b3_n872 : Box := setCoordL b3_n845 10 13633280
def b3_n873 : Box := setCoordR b3_n845 10 13633280
def b3_n874 : Box := setCoordL b3_n872 0 2516582
def b3_n875 : Box := setCoordR b3_n872 0 2516582
def b3_n876 : Box := setCoordL b3_n874 6 2555904
def b3_n877 : Box := setCoordR b3_n874 6 2555904
def b3_n878 : Box := setCoordL b3_n876 5 13136640
def b3_n879 : Box := setCoordR b3_n876 5 13136640
def b3_n880 : Box := setCoordL b3_n878 8 1179648
def b3_n881 : Box := setCoordR b3_n878 8 1179648
def b3_n882 : Box := setCoordL b3_n880 2 1818624
def b3_n883 : Box := setCoordR b3_n880 2 1818624
def b3_n884 : Box := setCoordL b3_n883 7 2899968
def b3_n885 : Box := setCoordR b3_n883 7 2899968
def b3_n886 : Box := setCoordL b3_n884 2 2813952
def b3_n887 : Box := setCoordR b3_n884 2 2813952
def b3_n888 : Box := setCoordL b3_n886 7 1904640
def b3_n889 : Box := setCoordR b3_n886 7 1904640
def b3_n890 : Box := setCoordL b3_n889 4 2376960
def b3_n891 : Box := setCoordR b3_n889 4 2376960
def b3_n892 : Box := setCoordL b3_n890 2 2565120
def b3_n893 : Box := setCoordR b3_n890 2 2565120
def b3_n894 : Box := setCoordL b3_n892 0 2139094
def b3_n895 : Box := setCoordR b3_n892 0 2139094
def b3_n896 : Box := setCoordL b3_n895 6 1228800
def b3_n897 : Box := setCoordR b3_n895 6 1228800
def b3_n898 : Box := setCoordL b3_n897 0 2327838
def b3_n899 : Box := setCoordR b3_n897 0 2327838
def b3_n900 : Box := setCoordL b3_n825 10 13633280
def b3_n901 : Box := setCoordR b3_n825 10 13633280
def b3_n902 : Box := setCoordL b3_n900 2 1818624
def b3_n903 : Box := setCoordR b3_n900 2 1818624
def b3_n904 : Box := setCoordL b3_n903 2 2813952
def b3_n905 : Box := setCoordR b3_n903 2 2813952
def b3_n906 : Box := setCoordL b3_n904 6 786432
def b3_n907 : Box := setCoordR b3_n904 6 786432
def b3_n908 : Box := setCoordL b3_n906 4 2190336
def b3_n909 : Box := setCoordR b3_n906 4 2190336
def b3_n910 : Box := setCoordL b3_n908 8 786432
def b3_n911 : Box := setCoordR b3_n908 8 786432
def b3_n912 : Box := setCoordL b3_n910 8 589824
def b3_n913 : Box := setCoordR b3_n910 8 589824
def b3_n914 : Box := setCoordL b3_n912 8 442368
def b3_n915 : Box := setCoordR b3_n912 8 442368
def b3_n916 : Box := setCoordL b3_n914 1 2555904
def b3_n917 : Box := setCoordR b3_n914 1 2555904
def b3_n918 : Box := setCoordL b3_n916 0 2516582
def b3_n919 : Box := setCoordR b3_n916 0 2516582
def b3_n920 : Box := setCoordL b3_n918 5 13136640
def b3_n921 : Box := setCoordR b3_n918 5 13136640
def b3_n922 : Box := setCoordL b3_n920 3 1179648
def b3_n923 : Box := setCoordR b3_n920 3 1179648
def b3_n924 : Box := setCoordL b3_n922 7 2899968
def b3_n925 : Box := setCoordR b3_n922 7 2899968
def b3_n926 : Box := setCoordL b3_n924 7 1904640
def b3_n927 : Box := setCoordR b3_n924 7 1904640
def b3_n928 : Box := setCoordL b3_n927 0 2139094
def b3_n929 : Box := setCoordR b3_n927 0 2139094
def b3_n930 : Box := setCoordL b3_n929 1 1228800
def b3_n931 : Box := setCoordR b3_n929 1 1228800
def b3_n932 : Box := setCoordL b3_n931 1 1892352
def b3_n933 : Box := setCoordR b3_n931 1 1892352
def b3_n934 : Box := setCoordL b3_n907 4 697344
def b3_n935 : Box := setCoordR b3_n907 4 697344
def b3_n936 : Box := setCoordL b3_n934 8 1179648
def b3_n937 : Box := setCoordR b3_n934 8 1179648
def b3_n938 : Box := setCoordL b3_n936 7 2899968
def b3_n939 : Box := setCoordR b3_n936 7 2899968
def b3_n940 : Box := setCoordL b3_n938 7 1904640
def b3_n941 : Box := setCoordR b3_n938 7 1904640
def b3_n942 : Box := setCoordL b3_n941 0 2181037
def b3_n943 : Box := setCoordR b3_n941 0 2181037
def b3_n944 : Box := setCoordL b3_n943 1 2555904
def b3_n945 : Box := setCoordR b3_n943 1 2555904
def b3_n946 : Box := setCoordL b3_n944 6 2555904
def b3_n947 : Box := setCoordR b3_n944 6 2555904
def b3_n948 : Box := setCoordL b3_n946 5 11270400
def b3_n949 : Box := setCoordR b3_n946 5 11270400
def b3_n950 : Box := setCoordL b3_n949 5 13369920
def b3_n951 : Box := setCoordR b3_n949 5 13369920
def b3_n952 : Box := setCoordL b3_n950 10 11533760
def b3_n953 : Box := setCoordR b3_n950 10 11533760
def b3_n954 : Box := setCoordL b3_n953 3 1179648
def b3_n955 : Box := setCoordR b3_n953 3 1179648
def b3_n956 : Box := setCoordL b3_n954 9 (-1270992)
def b3_n957 : Box := setCoordR b3_n954 9 (-1270992)
def b3_n958 : Box := setCoordL b3_n957 9 (-1034796)
def b3_n959 : Box := setCoordR b3_n957 9 (-1034796)
def b3_n960 : Box := setCoordL b3_n959 9 (-857649)
def b3_n961 : Box := setCoordR b3_n959 9 (-857649)
def b3_n962 : Box := setCoordL b3_n961 2 2067456
def b3_n963 : Box := setCoordR b3_n961 2 2067456
def b3_n964 : Box := setCoordL b3_n963 1 2113536
def b3_n965 : Box := setCoordR b3_n963 1 2113536
def b3_n966 : Box := setCoordL b3_n964 6 2113536
def b3_n967 : Box := setCoordR b3_n964 6 2113536
def b3_n968 : Box := setCoordL b3_n966 0 2432696
def b3_n969 : Box := setCoordR b3_n966 0 2432696
def b3_n970 : Box := setCoordL b3_n935 4 2376960
def b3_n971 : Box := setCoordR b3_n935 4 2376960
def b3_n972 : Box := setCoordL b3_n970 1 1376256
def b3_n973 : Box := setCoordR b3_n970 1 1376256
def b3_n974 : Box := setCoordL b3_n972 3 786432
def b3_n975 : Box := setCoordR b3_n972 3 786432
def b3_n976 : Box := setCoordL b3_n974 0 2181037
def b3_n977 : Box := setCoordR b3_n974 0 2181037
def b3_n978 : Box := setCoordL b3_n977 6 2555904
def b3_n979 : Box := setCoordR b3_n977 6 2555904
def b3_n980 : Box := setCoordL b3_n978 5 11270400
def b3_n981 : Box := setCoordR b3_n978 5 11270400
def b3_n982 : Box := setCoordL b3_n981 0 2432696
def b3_n983 : Box := setCoordR b3_n981 0 2432696
def b3_n984 : Box := setCoordL b3_n973 1 2703360
def b3_n985 : Box := setCoordR b3_n973 1 2703360
def b3_n986 : Box := setCoordL b3_n984 6 2555904
def b3_n987 : Box := setCoordR b3_n984 6 2555904
def b3_n988 : Box := setCoordL b3_n986 0 2181037
def b3_n989 : Box := setCoordR b3_n986 0 2181037
def b3_n990 : Box := setCoordL b3_n989 5 11270400
def b3_n991 : Box := setCoordR b3_n989 5 11270400
def b3_n992 : Box := setCoordL b3_n991 6 2113536
def b3_n993 : Box := setCoordR b3_n991 6 2113536
def b3_n994 : Box := setCoordL b3_n992 0 2432696
def b3_n995 : Box := setCoordR b3_n992 0 2432696
def b3_n996 : Box := setCoordL b3_n821 9 618576
def b3_n997 : Box := setCoordR b3_n821 9 618576
def b3_n998 : Box := setCoordL b3_n996 5 10337280
def b3_n999 : Box := setCoordR b3_n996 5 10337280
def b3_n1000 : Box := setCoordL b3_n999 2 1818624
def b3_n1001 : Box := setCoordR b3_n999 2 1818624
def b3_n1002 : Box := setCoordL b3_n1001 2 2813952
def b3_n1003 : Box := setCoordR b3_n1001 2 2813952
def b3_n1004 : Box := setCoordL b3_n1002 1 786432
def b3_n1005 : Box := setCoordR b3_n1002 1 786432
def b3_n1006 : Box := setCoordL b3_n1004 3 786432
def b3_n1007 : Box := setCoordR b3_n1004 3 786432
def b3_n1008 : Box := setCoordL b3_n1006 3 589824
def b3_n1009 : Box := setCoordR b3_n1006 3 589824
def b3_n1010 : Box := setCoordL b3_n1008 3 442368
def b3_n1011 : Box := setCoordR b3_n1008 3 442368
def b3_n1012 : Box := setCoordL b3_n1010 10 13633280
def b3_n1013 : Box := setCoordR b3_n1010 10 13633280
def b3_n1014 : Box := setCoordL b3_n1012 4 2190336
def b3_n1015 : Box := setCoordR b3_n1012 4 2190336
def b3_n1016 : Box := setCoordL b3_n1014 7 2899968
def b3_n1017 : Box := setCoordR b3_n1014 7 2899968
def b3_n1018 : Box := setCoordL b3_n1016 7 1904640
def b3_n1019 : Box := setCoordR b3_n1016 7 1904640
def b3_n1020 : Box := setCoordL b3_n1019 6 786432
def b3_n1021 : Box := setCoordR b3_n1019 6 786432
def b3_n1022 : Box := setCoordL b3_n1020 4 1070592
def b3_n1023 : Box := setCoordR b3_n1020 4 1070592
def b3_n1024 : Box := setCoordL b3_n1022 0 2348810
def b3_n1025 : Box := setCoordR b3_n1022 0 2348810
def b3_n1026 : Box := setCoordL b3_n1021 0 2181037
def b3_n1027 : Box := setCoordR b3_n1021 0 2181037
def b3_n1028 : Box := setCoordL b3_n1027 6 2555904
def b3_n1029 : Box := setCoordR b3_n1027 6 2555904
def b3_n1030 : Box := setCoordL b3_n1028 4 1630464
def b3_n1031 : Box := setCoordR b3_n1028 4 1630464
def b3_n1032 : Box := setCoordL b3_n1030 5 11270400
def b3_n1033 : Box := setCoordR b3_n1030 5 11270400
def b3_n1034 : Box := setCoordL b3_n1033 6 1228800
def b3_n1035 : Box := setCoordR b3_n1033 6 1228800
def b3_n1036 : Box := setCoordL b3_n1035 6 1892352
def b3_n1037 : Box := setCoordR b3_n1035 6 1892352
def b3_n1038 : Box := setCoordL b3_n1005 4 2190336
def b3_n1039 : Box := setCoordR b3_n1005 4 2190336
def b3_n1040 : Box := setCoordL b3_n1038 10 13633280
def b3_n1041 : Box := setCoordR b3_n1038 10 13633280
def b3_n1042 : Box := setCoordL b3_n1040 7 2899968
def b3_n1043 : Box := setCoordR b3_n1040 7 2899968
def b3_n1044 : Box := setCoordL b3_n1042 7 1904640
def b3_n1045 : Box := setCoordR b3_n1042 7 1904640
def b3_n1046 : Box := setCoordL b3_n1045 6 786432
def b3_n1047 : Box := setCoordR b3_n1045 6 786432
def b3_n1048 : Box := setCoordL b3_n1046 1 2555904
def b3_n1049 : Box := setCoordR b3_n1046 1 2555904
def b3_n1050 : Box := setCoordL b3_n1048 4 1630464
def b3_n1051 : Box := setCoordR b3_n1048 4 1630464
def b3_n1052 : Box := setCoordL b3_n1050 4 1210560
def b3_n1053 : Box := setCoordR b3_n1050 4 1210560
def b3_n1054 : Box := setCoordL b3_n1052 8 786432
def b3_n1055 : Box := setCoordR b3_n1052 8 786432
def b3_n1056 : Box := setCoordL b3_n1054 8 589824
def b3_n1057 : Box := setCoordR b3_n1054 8 589824
def b3_n1058 : Box := setCoordL b3_n1056 0 2516582
def b3_n1059 : Box := setCoordR b3_n1056 0 2516582
def b3_n1060 : Box := setCoordL b3_n1058 5 13136640
def b3_n1061 : Box := setCoordR b3_n1058 5 13136640
def b3_n1062 : Box := setCoordL b3_n1060 5 11037120
def b3_n1063 : Box := setCoordR b3_n1060 5 11037120
def b3_n1064 : Box := setCoordL b3_n1063 3 1179648
def b3_n1065 : Box := setCoordR b3_n1063 3 1179648
def b3_n1066 : Box := setCoordL b3_n1064 0 2264923
def b3_n1067 : Box := setCoordR b3_n1064 0 2264923
def b3_n1068 : Box := setCoordL b3_n1047 1 1376256
def b3_n1069 : Box := setCoordR b3_n1047 1 1376256
def b3_n1070 : Box := setCoordL b3_n1068 6 2555904
def b3_n1071 : Box := setCoordR b3_n1068 6 2555904
def b3_n1072 : Box := setCoordL b3_n1070 4 1630464
def b3_n1073 : Box := setCoordR b3_n1070 4 1630464
def b3_n1074 : Box := setCoordL b3_n1072 3 786432
def b3_n1075 : Box := setCoordR b3_n1072 3 786432
def b3_n1076 : Box := setCoordL b3_n1074 0 2516582
def b3_n1077 : Box := setCoordR b3_n1074 0 2516582
def b3_n1078 : Box := setCoordL b3_n1076 5 13136640
def b3_n1079 : Box := setCoordR b3_n1076 5 13136640
def b3_n1080 : Box := setCoordL b3_n1078 6 2113536
def b3_n1081 : Box := setCoordR b3_n1078 6 2113536
def b3_n1082 : Box := setCoordL b3_n1080 0 2264923
def b3_n1083 : Box := setCoordR b3_n1080 0 2264923
def b3_n1084 : Box := setCoordL b3_n1069 1 2703360
def b3_n1085 : Box := setCoordR b3_n1069 1 2703360
def b3_n1086 : Box := setCoordL b3_n1084 6 2555904
def b3_n1087 : Box := setCoordR b3_n1084 6 2555904
def b3_n1088 : Box := setCoordL b3_n1086 0 2181037
def b3_n1089 : Box := setCoordR b3_n1086 0 2181037
def b3_n1090 : Box := setCoordL b3_n1089 4 1630464
def b3_n1091 : Box := setCoordR b3_n1089 4 1630464
def b3_n1092 : Box := setCoordL b3_n1090 5 11270400
def b3_n1093 : Box := setCoordR b3_n1090 5 11270400
def b3_n1094 : Box := setCoordL b3_n1093 0 2432696
def b3_n1095 : Box := setCoordR b3_n1093 0 2432696
def b3_n1096 : Box := setCoordL b3_n997 1 786432
def b3_n1097 : Box := setCoordR b3_n997 1 786432
def b3_n1098 : Box := setCoordL b3_n1096 3 786432
def b3_n1099 : Box := setCoordR b3_n1096 3 786432
def b3_n1100 : Box := setCoordL b3_n1098 3 589824
def b3_n1101 : Box := setCoordR b3_n1098 3 589824
def b3_n1102 : Box := setCoordL b3_n1100 3 442368
def b3_n1103 : Box := setCoordR b3_n1100 3 442368
def b3_n1104 : Box := setCoordL b3_n1102 6 786432
def b3_n1105 : Box := setCoordR b3_n1102 6 786432
def b3_n1106 : Box := setCoordL b3_n1104 5 10337280
def b3_n1107 : Box := setCoordR b3_n1104 5 10337280
def b3_n1108 : Box := setCoordL b3_n1107 8 786432
def b3_n1109 : Box := setCoordR b3_n1107 8 786432
def b3_n1110 : Box := setCoordL b3_n1108 8 589824
def b3_n1111 : Box := setCoordR b3_n1108 8 589824
def b3_n1112 : Box := setCoordL b3_n1110 8 442368
def b3_n1113 : Box := setCoordR b3_n1110 8 442368
def b3_n1114 : Box := setCoordL b3_n1112 0 2181037
def b3_n1115 : Box := setCoordR b3_n1112 0 2181037
def b3_n1116 : Box := setCoordL b3_n1115 5 13136640
def b3_n1117 : Box := setCoordR b3_n1115 5 13136640
def b3_n1118 : Box := setCoordL b3_n1116 10 11767040
def b3_n1119 : Box := setCoordR b3_n1116 10 11767040
def b3_n1120 : Box := setCoordL b3_n1119 2 1818624
def b3_n1121 : Box := setCoordR b3_n1119 2 1818624
def b3_n1122 : Box := setCoordL b3_n1121 7 2015232
def b3_n1123 : Box := setCoordR b3_n1121 7 2015232
def b3_n1124 : Box := setCoordL b3_n1123 0 2306866
def b3_n1125 : Box := setCoordR b3_n1123 0 2306866
def b3_n1126 : Box := setCoordL b3_n1125 0 2401238
def b3_n1127 : Box := setCoordR b3_n1125 0 2401238
def b3_n1128 : Box := setCoordL b3_n1105 5 10337280
def b3_n1129 : Box := setCoordR b3_n1105 5 10337280
def b3_n1130 : Box := setCoordL b3_n1129 9 2744340
def b3_n1131 : Box := setCoordR b3_n1129 9 2744340
def b3_n1132 : Box := setCoordL b3_n1130 4 697344
def b3_n1133 : Box := setCoordR b3_n1130 4 697344
def b3_n1134 : Box := setCoordL b3_n1132 9 2212899
def b3_n1135 : Box := setCoordR b3_n1132 9 2212899
def b3_n1136 : Box := setCoordL b3_n1134 9 1814318
def b3_n1137 : Box := setCoordR b3_n1134 9 1814318
def b3_n1138 : Box := setCoordL b3_n1136 10 13633280
def b3_n1139 : Box := setCoordR b3_n1136 10 13633280
def b3_n1140 : Box := setCoordL b3_n1138 0 2516582
def b3_n1141 : Box := setCoordR b3_n1138 0 2516582
def b3_n1142 : Box := setCoordL b3_n1140 6 2555904
def b3_n1143 : Box := setCoordR b3_n1140 6 2555904
def b3_n1144 : Box := setCoordL b3_n1142 5 13136640
def b3_n1145 : Box := setCoordR b3_n1142 5 13136640
def b3_n1146 : Box := setCoordL b3_n1144 8 1179648
def b3_n1147 : Box := setCoordR b3_n1144 8 1179648
def b3_n1148 : Box := setCoordL b3_n1146 2 1818624
def b3_n1149 : Box := setCoordR b3_n1146 2 1818624
def b3_n1150 : Box := setCoordL b3_n1149 0 2390752
def b3_n1151 : Box := setCoordR b3_n1149 0 2390752
def b3_n1152 : Box := setCoordL b3_n1150 6 2113536
def b3_n1153 : Box := setCoordR b3_n1150 6 2113536
def b3_n1154 : Box := setCoordL b3_n1152 0 2202008
def b3_n1155 : Box := setCoordR b3_n1152 0 2202008
def b3_n1156 : Box := setCoordL b3_n1133 6 1376256
def b3_n1157 : Box := setCoordR b3_n1133 6 1376256
def b3_n1158 : Box := setCoordL b3_n1156 5 13136640
def b3_n1159 : Box := setCoordR b3_n1156 5 13136640
def b3_n1160 : Box := setCoordL b3_n1158 8 786432
def b3_n1161 : Box := setCoordR b3_n1158 8 786432
def b3_n1162 : Box := setCoordL b3_n1160 0 2181037
def b3_n1163 : Box := setCoordR b3_n1160 0 2181037
def b3_n1164 : Box := setCoordL b3_n1163 0 2432696
def b3_n1165 : Box := setCoordR b3_n1163 0 2432696
def b3_n1166 : Box := setCoordL b3_n1157 9 2212899
def b3_n1167 : Box := setCoordR b3_n1157 9 2212899
def b3_n1168 : Box := setCoordL b3_n1166 0 2181037
def b3_n1169 : Box := setCoordR b3_n1166 0 2181037
def b3_n1170 : Box := setCoordL b3_n1169 2 1818624
def b3_n1171 : Box := setCoordR b3_n1169 2 1818624
def b3_n1172 : Box := setCoordL b3_n1171 7 2015232
def b3_n1173 : Box := setCoordR b3_n1171 7 2015232
def b3_n1174 : Box := setCoordL b3_n1173 2 2813952
def b3_n1175 : Box := setCoordR b3_n1173 2 2813952
def b3_n1176 : Box := setCoordL b3_n1174 5 13136640
def b3_n1177 : Box := setCoordR b3_n1174 5 13136640
def b3_n1178 : Box := setCoordL b3_n1176 10 11767040
def b3_n1179 : Box := setCoordR b3_n1176 10 11767040
def b3_n1180 : Box := setCoordL b3_n1179 6 2703360
def b3_n1181 : Box := setCoordR b3_n1179 6 2703360
def b3_n1182 : Box := setCoordL b3_n1180 5 11037120
def b3_n1183 : Box := setCoordR b3_n1180 5 11037120
def b3_n1184 : Box := setCoordL b3_n1183 0 2306866
def b3_n1185 : Box := setCoordR b3_n1183 0 2306866
def b3_n1186 : Box := setCoordL b3_n1185 0 2495610
def b3_n1187 : Box := setCoordR b3_n1185 0 2495610
def b3_n1188 : Box := setCoordL b3_n1097 6 786432
def b3_n1189 : Box := setCoordR b3_n1097 6 786432
def b3_n1190 : Box := setCoordL b3_n1188 5 10337280
def b3_n1191 : Box := setCoordR b3_n1188 5 10337280
def b3_n1192 : Box := setCoordL b3_n1191 8 786432
def b3_n1193 : Box := setCoordR b3_n1191 8 786432
def b3_n1194 : Box := setCoordL b3_n1192 8 589824
def b3_n1195 : Box := setCoordR b3_n1192 8 589824
def b3_n1196 : Box := setCoordL b3_n1194 8 442368
def b3_n1197 : Box := setCoordR b3_n1194 8 442368
def b3_n1198 : Box := setCoordL b3_n1196 9 2744340
def b3_n1199 : Box := setCoordR b3_n1196 9 2744340
def b3_n1200 : Box := setCoordL b3_n1198 10 13633280
def b3_n1201 : Box := setCoordR b3_n1198 10 13633280
def b3_n1202 : Box := setCoordL b3_n1200 0 2516582
def b3_n1203 : Box := setCoordR b3_n1200 0 2516582
def b3_n1204 : Box := setCoordL b3_n1202 4 2190336
def b3_n1205 : Box := setCoordR b3_n1202 4 2190336
def b3_n1206 : Box := setCoordL b3_n1204 1 2555904
def b3_n1207 : Box := setCoordR b3_n1204 1 2555904
def b3_n1208 : Box := setCoordL b3_n1206 5 13136640
def b3_n1209 : Box := setCoordR b3_n1206 5 13136640
def b3_n1210 : Box := setCoordL b3_n1208 3 1179648
def b3_n1211 : Box := setCoordR b3_n1208 3 1179648
def b3_n1212 : Box := setCoordL b3_n1210 2 2703360
def b3_n1213 : Box := setCoordR b3_n1210 2 2703360
def b3_n1214 : Box := setCoordL b3_n1212 2 1708032
def b3_n1215 : Box := setCoordR b3_n1212 2 1708032
def b3_n1216 : Box := setCoordL b3_n1215 7 2899968
def b3_n1217 : Box := setCoordR b3_n1215 7 2899968
def b3_n1218 : Box := setCoordL b3_n1216 7 1904640
def b3_n1219 : Box := setCoordR b3_n1216 7 1904640
def b3_n1220 : Box := setCoordL b3_n1219 0 2139094
def b3_n1221 : Box := setCoordR b3_n1219 0 2139094
def b3_n1222 : Box := setCoordL b3_n1221 1 2113536
def b3_n1223 : Box := setCoordR b3_n1221 1 2113536
def b3_n1224 : Box := setCoordL b3_n1222 5 11037120
def b3_n1225 : Box := setCoordR b3_n1222 5 11037120
def b3_n1226 : Box := setCoordL b3_n1225 0 2327838
def b3_n1227 : Box := setCoordR b3_n1225 0 2327838
def b3_n1228 : Box := setCoordL b3_n1189 5 10337280
def b3_n1229 : Box := setCoordR b3_n1189 5 10337280
def b3_n1230 : Box := setCoordL b3_n1229 9 2744340
def b3_n1231 : Box := setCoordR b3_n1229 9 2744340
def b3_n1232 : Box := setCoordL b3_n1230 4 697344
def b3_n1233 : Box := setCoordR b3_n1230 4 697344
def b3_n1234 : Box := setCoordL b3_n1232 9 2212899
def b3_n1235 : Box := setCoordR b3_n1232 9 2212899
def b3_n1236 : Box := setCoordL b3_n1234 10 13633280
def b3_n1237 : Box := setCoordR b3_n1234 10 13633280
def b3_n1238 : Box := setCoordL b3_n1236 1 1376256
def b3_n1239 : Box := setCoordR b3_n1236 1 1376256
def b3_n1240 : Box := setCoordL b3_n1238 9 1814318
def b3_n1241 : Box := setCoordR b3_n1238 9 1814318
def b3_n1242 : Box := setCoordL b3_n1240 3 786432
def b3_n1243 : Box := setCoordR b3_n1240 3 786432
def b3_n1244 : Box := setCoordL b3_n1242 2 1818624
def b3_n1245 : Box := setCoordR b3_n1242 2 1818624
def b3_n1246 : Box := setCoordL b3_n1245 2 2813952
def b3_n1247 : Box := setCoordR b3_n1245 2 2813952
def b3_n1248 : Box := setCoordL b3_n1246 6 2555904
def b3_n1249 : Box := setCoordR b3_n1246 6 2555904
def b3_n1250 : Box := setCoordL b3_n1248 0 2516582
def b3_n1251 : Box := setCoordR b3_n1248 0 2516582
def b3_n1252 : Box := setCoordL b3_n1250 5 13136640
def b3_n1253 : Box := setCoordR b3_n1250 5 13136640
def b3_n1254 : Box := setCoordL b3_n1252 8 1179648
def b3_n1255 : Box := setCoordR b3_n1252 8 1179648
def b3_n1256 : Box := setCoordL b3_n1254 7 2015232
def b3_n1257 : Box := setCoordR b3_n1254 7 2015232
def b3_n1258 : Box := setCoordL b3_n1257 0 2139094
def b3_n1259 : Box := setCoordR b3_n1257 0 2139094
def b3_n1260 : Box := setCoordL b3_n1259 6 1671168
def b3_n1261 : Box := setCoordR b3_n1259 6 1671168
def b3_n1262 : Box := setCoordL b3_n1239 1 2703360
def b3_n1263 : Box := setCoordR b3_n1239 1 2703360
def b3_n1264 : Box := setCoordL b3_n1262 6 2555904
def b3_n1265 : Box := setCoordR b3_n1262 6 2555904
def b3_n1266 : Box := setCoordL b3_n1264 2 1818624
def b3_n1267 : Box := setCoordR b3_n1264 2 1818624
def b3_n1268 : Box := setCoordL b3_n1267 2 2813952
def b3_n1269 : Box := setCoordR b3_n1267 2 2813952
def b3_n1270 : Box := setCoordL b3_n1268 0 2181037
def b3_n1271 : Box := setCoordR b3_n1268 0 2181037
def b3_n1272 : Box := setCoordL b3_n1271 5 11270400
def b3_n1273 : Box := setCoordR b3_n1271 5 11270400
def b3_n1274 : Box := setCoordL b3_n1273 6 2113536
def b3_n1275 : Box := setCoordR b3_n1273 6 2113536
def b3_n1276 : Box := setCoordL b3_n1274 0 2432696
def b3_n1277 : Box := setCoordR b3_n1274 0 2432696
def b3_n1278 : Box := setCoordL b3_n1233 4 2376960
def b3_n1279 : Box := setCoordR b3_n1233 4 2376960
def b3_n1280 : Box := setCoordL b3_n1278 1 1376256
def b3_n1281 : Box := setCoordR b3_n1278 1 1376256
def b3_n1282 : Box := setCoordL b3_n1280 3 786432
def b3_n1283 : Box := setCoordR b3_n1280 3 786432
def b3_n1284 : Box := setCoordL b3_n1282 0 2181037
def b3_n1285 : Box := setCoordR b3_n1282 0 2181037
def b3_n1286 : Box := setCoordL b3_n1285 2 1818624
def b3_n1287 : Box := setCoordR b3_n1285 2 1818624
def b3_n1288 : Box := setCoordL b3_n1287 7 2015232
def b3_n1289 : Box := setCoordR b3_n1287 7 2015232
def b3_n1290 : Box := setCoordL b3_n1289 2 2813952
def b3_n1291 : Box := setCoordR b3_n1289 2 2813952
def b3_n1292 : Box := setCoordL b3_n1290 10 11767040
def b3_n1293 : Box := setCoordR b3_n1290 10 11767040
def b3_n1294 : Box := setCoordL b3_n1293 10 13866560
def b3_n1295 : Box := setCoordR b3_n1293 10 13866560
def b3_n1296 : Box := setCoordL b3_n1294 6 2555904
def b3_n1297 : Box := setCoordR b3_n1294 6 2555904
def b3_n1298 : Box := setCoordL b3_n1296 5 13136640
def b3_n1299 : Box := setCoordR b3_n1296 5 13136640
def b3_n1300 : Box := setCoordL b3_n1298 5 11037120
def b3_n1301 : Box := setCoordR b3_n1298 5 11037120
def b3_n1302 : Box := setCoordL b3_n1301 9 2212899
def b3_n1303 : Box := setCoordR b3_n1301 9 2212899
def b3_n1304 : Box := setCoordL b3_n1302 6 1228800
def b3_n1305 : Box := setCoordR b3_n1302 6 1228800
def b3_n1306 : Box := setCoordL b3_n1305 0 2432696
def b3_n1307 : Box := setCoordR b3_n1305 0 2432696
def b3_n1308 : Box := setCoordL b3_n1281 1 2703360
def b3_n1309 : Box := setCoordR b3_n1281 1 2703360
def b3_n1310 : Box := setCoordL b3_n1308 0 2181037
def b3_n1311 : Box := setCoordR b3_n1308 0 2181037
def b3_n1312 : Box := setCoordL b3_n1311 2 1818624
def b3_n1313 : Box := setCoordR b3_n1311 2 1818624
def b3_n1314 : Box := setCoordL b3_n1313 7 2015232
def b3_n1315 : Box := setCoordR b3_n1313 7 2015232
def b3_n1316 : Box := setCoordL b3_n1315 2 2813952
def b3_n1317 : Box := setCoordR b3_n1315 2 2813952
def b3_n1318 : Box := setCoordL b3_n1316 10 11767040
def b3_n1319 : Box := setCoordR b3_n1316 10 11767040
def b3_n1320 : Box := setCoordL b3_n1319 10 13866560
def b3_n1321 : Box := setCoordR b3_n1319 10 13866560
def b3_n1322 : Box := setCoordL b3_n1320 6 2555904
def b3_n1323 : Box := setCoordR b3_n1320 6 2555904
def b3_n1324 : Box := setCoordL b3_n1322 4 1957056
def b3_n1325 : Box := setCoordR b3_n1322 4 1957056
def b3_n1326 : Box := setCoordL b3_n1324 8 1179648
def b3_n1327 : Box := setCoordR b3_n1324 8 1179648
def b3_n1328 : Box := setCoordL b3_n1326 0 2306866
def b3_n1329 : Box := setCoordR b3_n1326 0 2306866
def b3_n1330 : Box := setCoordL b3_n1329 5 11270400
def b3_n1331 : Box := setCoordR b3_n1329 5 11270400
def b3_n1332 : Box := setCoordL b3_n1331 6 2113536
def b3_n1333 : Box := setCoordR b3_n1331 6 2113536
def b3_n1334 : Box := setCoordL b3_n1332 0 2495610
def b3_n1335 : Box := setCoordR b3_n1332 0 2495610

def ch3_0 : List (Box × Nat) :=
  [
    (b3_n0, 1),
    (b3_n2, 1),
    (b3_n8, 1),
    (b3_n14, 1),
    (b3_n36, 1),
    (b3_n46, 1),
    (b3_n48, 1),
    (b3_n50, 1),
    (b3_n52, 1),
    (b3_n58, 1),
    (b3_n72, 1),
    (b3_n74, 1),
    (b3_n82, 1),
    (b3_n84, 1),
    (b3_n96, 1),
    (b3_n98, 1)
  ]
def ch3_1 : List (Box × Nat) :=
  [
    (b3_n100, 1),
    (b3_n126, 1),
    (b3_n128, 1),
    (b3_n136, 1),
    (b3_n138, 1),
    (b3_n140, 1),
    (b3_n141, 1),
    (b3_n135, 1),
    (b3_n133, 1),
    (b3_n131, 1),
    (b3_n125, 1),
    (b3_n123, 1),
    (b3_n121, 2),
    (b3_n119, 1),
    (b3_n146, 1),
    (b3_n148, 1)
  ]
def ch3_2 : List (Box × Nat) :=
  [
    (b3_n150, 1),
    (b3_n152, 1),
    (b3_n156, 1),
    (b3_n162, 3),
    (b3_n163, 1),
    (b3_n161, 1),
    (b3_n159, 1),
    (b3_n155, 1),
    (b3_n145, 1),
    (b3_n143, 1),
    (b3_n115, 1),
    (b3_n113, 1),
    (b3_n111, 1),
    (b3_n109, 2),
    (b3_n107, 1),
    (b3_n105, 1)
  ]
def ch3_3 : List (Box × Nat) :=
  [
    (b3_n103, 1),
    (b3_n95, 1),
    (b3_n166, 1),
    (b3_n168, 1),
    (b3_n178, 1),
    (b3_n188, 1),
    (b3_n190, 1),
    (b3_n192, 1),
    (b3_n200, 3),
    (b3_n201, 1),
    (b3_n199, 1),
    (b3_n197, 1),
    (b3_n195, 1),
    (b3_n187, 1),
    (b3_n185, 1),
    (b3_n183, 1)
  ]
def ch3_4 : List (Box × Nat) :=
  [
    (b3_n181, 1),
    (b3_n177, 1),
    (b3_n175, 1),
    (b3_n173, 1),
    (b3_n171, 1),
    (b3_n204, 1),
    (b3_n206, 1),
    (b3_n208, 1),
    (b3_n212, 1),
    (b3_n214, 1),
    (b3_n218, 1),
    (b3_n220, 2),
    (b3_n221, 2),
    (b3_n217, 1),
    (b3_n211, 1),
    (b3_n232, 1)
  ]
def ch3_5 : List (Box × Nat) :=
  [
    (b3_n234, 1),
    (b3_n252, 1),
    (b3_n254, 1),
    (b3_n256, 2),
    (b3_n257, 1),
    (b3_n251, 1),
    (b3_n249, 1),
    (b3_n247, 1),
    (b3_n245, 1),
    (b3_n243, 2),
    (b3_n241, 1),
    (b3_n239, 1),
    (b3_n237, 1),
    (b3_n258, 1),
    (b3_n262, 2),
    (b3_n270, 1)
  ]
def ch3_6 : List (Box × Nat) :=
  [
    (b3_n272, 2),
    (b3_n273, 2),
    (b3_n269, 1),
    (b3_n267, 1),
    (b3_n276, 2),
    (b3_n280, 1),
    (b3_n282, 1),
    (b3_n286, 2),
    (b3_n290, 1),
    (b3_n292, 1),
    (b3_n294, 1),
    (b3_n296, 2),
    (b3_n297, 2),
    (b3_n289, 2),
    (b3_n285, 1),
    (b3_n279, 1)
  ]
def ch3_7 : List (Box × Nat) :=
  [
    (b3_n275, 1),
    (b3_n261, 1),
    (b3_n229, 1),
    (b3_n227, 1),
    (b3_n225, 1),
    (b3_n298, 1),
    (b3_n300, 1),
    (b3_n302, 1),
    (b3_n316, 1),
    (b3_n320, 1),
    (b3_n322, 1),
    (b3_n324, 1),
    (b3_n326, 1),
    (b3_n330, 1),
    (b3_n332, 2),
    (b3_n333, 2)
  ]
def ch3_8 : List (Box × Nat) :=
  [
    (b3_n329, 1),
    (b3_n319, 1),
    (b3_n315, 1),
    (b3_n313, 1),
    (b3_n311, 1),
    (b3_n309, 1),
    (b3_n342, 1),
    (b3_n348, 1),
    (b3_n350, 1),
    (b3_n352, 2),
    (b3_n353, 2),
    (b3_n347, 1),
    (b3_n345, 1),
    (b3_n341, 1),
    (b3_n339, 1),
    (b3_n360, 2)
  ]
def ch3_9 : List (Box × Nat) :=
  [
    (b3_n368, 1),
    (b3_n370, 1),
    (b3_n372, 1),
    (b3_n374, 1),
    (b3_n380, 2),
    (b3_n381, 1),
    (b3_n379, 1),
    (b3_n377, 1),
    (b3_n367, 1),
    (b3_n365, 1),
    (b3_n363, 1),
    (b3_n359, 1),
    (b3_n357, 2),
    (b3_n355, 1),
    (b3_n335, 2),
    (b3_n305, 3)
  ]
def ch3_10 : List (Box × Nat) :=
  [
    (b3_n384, 2),
    (b3_n386, 2),
    (b3_n398, 1),
    (b3_n400, 1),
    (b3_n412, 1),
    (b3_n414, 1),
    (b3_n422, 1),
    (b3_n424, 1),
    (b3_n425, 1),
    (b3_n421, 1),
    (b3_n419, 1),
    (b3_n417, 1),
    (b3_n411, 1),
    (b3_n409, 1),
    (b3_n407, 1),
    (b3_n405, 1)
  ]
def ch3_11 : List (Box × Nat) :=
  [
    (b3_n403, 1),
    (b3_n397, 1),
    (b3_n395, 2),
    (b3_n393, 1),
    (b3_n391, 1),
    (b3_n430, 1),
    (b3_n442, 2),
    (b3_n454, 1),
    (b3_n456, 2),
    (b3_n457, 1),
    (b3_n458, 1),
    (b3_n460, 1),
    (b3_n462, 1),
    (b3_n468, 1),
    (b3_n470, 3),
    (b3_n471, 1)
  ]
def ch3_12 : List (Box × Nat) :=
  [
    (b3_n467, 1),
    (b3_n465, 1),
    (b3_n451, 1),
    (b3_n449, 2),
    (b3_n447, 2),
    (b3_n445, 1),
    (b3_n441, 1),
    (b3_n439, 1),
    (b3_n437, 1),
    (b3_n435, 1),
    (b3_n433, 1),
    (b3_n492, 1),
    (b3_n494, 1),
    (b3_n496, 1),
    (b3_n498, 1),
    (b3_n500, 1)
  ]
def ch3_13 : List (Box × Nat) :=
  [
    (b3_n504, 1),
    (b3_n506, 2),
    (b3_n507, 2),
    (b3_n503, 1),
    (b3_n491, 1),
    (b3_n489, 1),
    (b3_n487, 1),
    (b3_n485, 1),
    (b3_n483, 2),
    (b3_n481, 2),
    (b3_n479, 1),
    (b3_n477, 1),
    (b3_n508, 1),
    (b3_n516, 1),
    (b3_n520, 1),
    (b3_n526, 1)
  ]
def ch3_14 : List (Box × Nat) :=
  [
    (b3_n528, 1),
    (b3_n530, 1),
    (b3_n534, 1),
    (b3_n538, 1),
    (b3_n540, 1),
    (b3_n542, 1),
    (b3_n544, 1),
    (b3_n546, 2),
    (b3_n547, 1),
    (b3_n537, 1),
    (b3_n533, 1),
    (b3_n525, 1),
    (b3_n523, 1),
    (b3_n519, 1),
    (b3_n515, 2),
    (b3_n513, 2)
  ]
def ch3_15 : List (Box × Nat) :=
  [
    (b3_n511, 2),
    (b3_n473, 2),
    (b3_n427, 1),
    (b3_n550, 2),
    (b3_n558, 1),
    (b3_n566, 1),
    (b3_n578, 3),
    (b3_n579, 1),
    (b3_n586, 1),
    (b3_n588, 1),
    (b3_n590, 1),
    (b3_n591, 1),
    (b3_n585, 1),
    (b3_n583, 1),
    (b3_n581, 2),
    (b3_n575, 1)
  ]
def ch3_16 : List (Box × Nat) :=
  [
    (b3_n573, 1),
    (b3_n571, 1),
    (b3_n604, 1),
    (b3_n606, 1),
    (b3_n608, 2),
    (b3_n609, 1),
    (b3_n603, 1),
    (b3_n601, 1),
    (b3_n599, 1),
    (b3_n597, 1),
    (b3_n595, 1),
    (b3_n614, 3),
    (b3_n620, 1),
    (b3_n624, 1),
    (b3_n630, 2),
    (b3_n632, 1)
  ]
def ch3_17 : List (Box × Nat) :=
  [
    (b3_n634, 1),
    (b3_n635, 1),
    (b3_n629, 1),
    (b3_n627, 1),
    (b3_n623, 1),
    (b3_n619, 1),
    (b3_n617, 1),
    (b3_n613, 2),
    (b3_n611, 1),
    (b3_n565, 2),
    (b3_n563, 2),
    (b3_n561, 1),
    (b3_n557, 2),
    (b3_n555, 2),
    (b3_n660, 3),
    (b3_n661, 1)
  ]
def ch3_18 : List (Box × Nat) :=
  [
    (b3_n659, 1),
    (b3_n657, 1),
    (b3_n655, 1),
    (b3_n653, 1),
    (b3_n651, 1),
    (b3_n649, 1),
    (b3_n664, 1),
    (b3_n678, 1),
    (b3_n682, 1),
    (b3_n684, 1),
    (b3_n685, 1),
    (b3_n681, 1),
    (b3_n677, 1),
    (b3_n675, 1),
    (b3_n673, 1),
    (b3_n671, 2)
  ]
def ch3_19 : List (Box × Nat) :=
  [
    (b3_n669, 2),
    (b3_n667, 1),
    (b3_n692, 1),
    (b3_n694, 2),
    (b3_n695, 1),
    (b3_n691, 1),
    (b3_n689, 1),
    (b3_n696, 2),
    (b3_n698, 1),
    (b3_n700, 1),
    (b3_n706, 1),
    (b3_n710, 2),
    (b3_n711, 2),
    (b3_n709, 1),
    (b3_n705, 2),
    (b3_n703, 1)
  ]
def ch3_20 : List (Box × Nat) :=
  [
    (b3_n645, 1),
    (b3_n643, 1),
    (b3_n641, 1),
    (b3_n722, 1),
    (b3_n738, 2),
    (b3_n739, 2),
    (b3_n737, 1),
    (b3_n735, 1),
    (b3_n733, 1),
    (b3_n731, 1),
    (b3_n729, 1),
    (b3_n727, 2),
    (b3_n725, 1),
    (b3_n721, 2),
    (b3_n719, 1),
    (b3_n717, 1)
  ]
def ch3_21 : List (Box × Nat) :=
  [
    (b3_n715, 1),
    (b3_n742, 1),
    (b3_n752, 1),
    (b3_n754, 3),
    (b3_n760, 1),
    (b3_n764, 1),
    (b3_n768, 1),
    (b3_n774, 2),
    (b3_n775, 1),
    (b3_n773, 1),
    (b3_n771, 1),
    (b3_n767, 1),
    (b3_n763, 1),
    (b3_n759, 1),
    (b3_n757, 1),
    (b3_n751, 2)
  ]
def ch3_22 : List (Box × Nat) :=
  [
    (b3_n749, 2),
    (b3_n747, 2),
    (b3_n745, 1),
    (b3_n796, 1),
    (b3_n798, 2),
    (b3_n799, 1),
    (b3_n795, 1),
    (b3_n793, 1),
    (b3_n791, 1),
    (b3_n789, 1),
    (b3_n787, 1),
    (b3_n785, 1),
    (b3_n783, 2),
    (b3_n781, 2),
    (b3_n779, 1),
    (b3_n806, 2)
  ]
def ch3_23 : List (Box × Nat) :=
  [
    (b3_n808, 1),
    (b3_n814, 1),
    (b3_n816, 2),
    (b3_n817, 2),
    (b3_n813, 1),
    (b3_n811, 1),
    (b3_n805, 2),
    (b3_n803, 2),
    (b3_n801, 1),
    (b3_n637, 2),
    (b3_n822, 1),
    (b3_n838, 1),
    (b3_n840, 1),
    (b3_n842, 1),
    (b3_n843, 1),
    (b3_n837, 1)
  ]
def ch3_24 : List (Box × Nat) :=
  [
    (b3_n835, 1),
    (b3_n848, 1),
    (b3_n850, 1),
    (b3_n852, 1),
    (b3_n866, 1),
    (b3_n870, 1),
    (b3_n871, 1),
    (b3_n869, 1),
    (b3_n865, 1),
    (b3_n863, 1),
    (b3_n861, 1),
    (b3_n859, 2),
    (b3_n857, 2),
    (b3_n855, 1),
    (b3_n847, 1),
    (b3_n882, 1)
  ]
def ch3_25 : List (Box × Nat) :=
  [
    (b3_n888, 1),
    (b3_n894, 2),
    (b3_n896, 1),
    (b3_n898, 2),
    (b3_n899, 1),
    (b3_n893, 1),
    (b3_n891, 2),
    (b3_n887, 1),
    (b3_n885, 1),
    (b3_n881, 1),
    (b3_n879, 1),
    (b3_n877, 1),
    (b3_n875, 2),
    (b3_n873, 2),
    (b3_n831, 1),
    (b3_n829, 1)
  ]
def ch3_26 : List (Box × Nat) :=
  [
    (b3_n827, 1),
    (b3_n902, 2),
    (b3_n926, 1),
    (b3_n928, 2),
    (b3_n930, 1),
    (b3_n932, 2),
    (b3_n933, 1),
    (b3_n925, 1),
    (b3_n923, 1),
    (b3_n921, 1),
    (b3_n919, 1),
    (b3_n917, 2),
    (b3_n915, 1),
    (b3_n913, 1),
    (b3_n911, 1),
    (b3_n909, 1)
  ]
def ch3_27 : List (Box × Nat) :=
  [
    (b3_n940, 1),
    (b3_n942, 3),
    (b3_n948, 1),
    (b3_n952, 1),
    (b3_n956, 1),
    (b3_n958, 1),
    (b3_n960, 1),
    (b3_n962, 1),
    (b3_n968, 2),
    (b3_n969, 1),
    (b3_n967, 1),
    (b3_n965, 1),
    (b3_n955, 1),
    (b3_n951, 1),
    (b3_n947, 1),
    (b3_n945, 1)
  ]
def ch3_28 : List (Box × Nat) :=
  [
    (b3_n939, 2),
    (b3_n937, 2),
    (b3_n976, 2),
    (b3_n980, 1),
    (b3_n982, 2),
    (b3_n983, 1),
    (b3_n979, 1),
    (b3_n975, 1),
    (b3_n988, 2),
    (b3_n990, 1),
    (b3_n994, 2),
    (b3_n995, 1),
    (b3_n993, 1),
    (b3_n987, 2),
    (b3_n985, 1),
    (b3_n971, 1)
  ]
def ch3_29 : List (Box × Nat) :=
  [
    (b3_n905, 1),
    (b3_n901, 2),
    (b3_n998, 1),
    (b3_n1000, 2),
    (b3_n1018, 1),
    (b3_n1024, 2),
    (b3_n1025, 1),
    (b3_n1023, 1),
    (b3_n1026, 2),
    (b3_n1032, 1),
    (b3_n1034, 1),
    (b3_n1036, 1),
    (b3_n1037, 1),
    (b3_n1031, 1),
    (b3_n1029, 1),
    (b3_n1017, 2)
  ]
def ch3_30 : List (Box × Nat) :=
  [
    (b3_n1015, 2),
    (b3_n1013, 2),
    (b3_n1011, 1),
    (b3_n1009, 1),
    (b3_n1007, 1),
    (b3_n1044, 1),
    (b3_n1062, 1),
    (b3_n1066, 2),
    (b3_n1067, 2),
    (b3_n1065, 1),
    (b3_n1061, 1),
    (b3_n1059, 1),
    (b3_n1057, 1),
    (b3_n1055, 1),
    (b3_n1053, 1),
    (b3_n1051, 1)
  ]
def ch3_31 : List (Box × Nat) :=
  [
    (b3_n1049, 1),
    (b3_n1082, 2),
    (b3_n1083, 1),
    (b3_n1081, 1),
    (b3_n1079, 1),
    (b3_n1077, 1),
    (b3_n1075, 1),
    (b3_n1073, 1),
    (b3_n1071, 1),
    (b3_n1088, 2),
    (b3_n1092, 1),
    (b3_n1094, 2),
    (b3_n1095, 2),
    (b3_n1091, 1),
    (b3_n1087, 1),
    (b3_n1085, 1)
  ]
def ch3_32 : List (Box × Nat) :=
  [
    (b3_n1043, 3),
    (b3_n1041, 2),
    (b3_n1039, 2),
    (b3_n1003, 2),
    (b3_n1106, 1),
    (b3_n1114, 2),
    (b3_n1118, 1),
    (b3_n1120, 1),
    (b3_n1122, 1),
    (b3_n1124, 1),
    (b3_n1126, 1),
    (b3_n1127, 3),
    (b3_n1117, 1),
    (b3_n1113, 1),
    (b3_n1111, 1),
    (b3_n1109, 1)
  ]
def ch3_33 : List (Box × Nat) :=
  [
    (b3_n1128, 1),
    (b3_n1148, 1),
    (b3_n1154, 1),
    (b3_n1155, 1),
    (b3_n1153, 1),
    (b3_n1151, 1),
    (b3_n1147, 1),
    (b3_n1145, 1),
    (b3_n1143, 1),
    (b3_n1141, 2),
    (b3_n1139, 2),
    (b3_n1137, 1),
    (b3_n1135, 1),
    (b3_n1162, 1),
    (b3_n1164, 2),
    (b3_n1165, 2)
  ]
def ch3_34 : List (Box × Nat) :=
  [
    (b3_n1161, 1),
    (b3_n1159, 1),
    (b3_n1168, 2),
    (b3_n1170, 1),
    (b3_n1172, 1),
    (b3_n1178, 2),
    (b3_n1182, 1),
    (b3_n1184, 1),
    (b3_n1186, 2),
    (b3_n1187, 2),
    (b3_n1181, 2),
    (b3_n1177, 2),
    (b3_n1175, 1),
    (b3_n1167, 2),
    (b3_n1131, 1),
    (b3_n1103, 1)
  ]
def ch3_35 : List (Box × Nat) :=
  [
    (b3_n1101, 1),
    (b3_n1099, 1),
    (b3_n1190, 1),
    (b3_n1214, 1),
    (b3_n1218, 1),
    (b3_n1220, 2),
    (b3_n1224, 1),
    (b3_n1226, 2),
    (b3_n1227, 1),
    (b3_n1223, 1),
    (b3_n1217, 2),
    (b3_n1213, 1),
    (b3_n1211, 1),
    (b3_n1209, 1),
    (b3_n1207, 1),
    (b3_n1205, 1)
  ]
def ch3_36 : List (Box × Nat) :=
  [
    (b3_n1203, 2),
    (b3_n1201, 2),
    (b3_n1199, 2),
    (b3_n1197, 1),
    (b3_n1195, 1),
    (b3_n1193, 1),
    (b3_n1228, 1),
    (b3_n1244, 1),
    (b3_n1256, 1),
    (b3_n1258, 1),
    (b3_n1260, 1),
    (b3_n1261, 1),
    (b3_n1255, 1),
    (b3_n1253, 1),
    (b3_n1251, 1),
    (b3_n1249, 2)
  ]
def ch3_37 : List (Box × Nat) :=
  [
    (b3_n1247, 1),
    (b3_n1243, 1),
    (b3_n1241, 1),
    (b3_n1266, 1),
    (b3_n1270, 2),
    (b3_n1272, 1),
    (b3_n1276, 2),
    (b3_n1277, 1),
    (b3_n1275, 1),
    (b3_n1269, 1),
    (b3_n1265, 2),
    (b3_n1263, 1),
    (b3_n1237, 2),
    (b3_n1235, 2),
    (b3_n1284, 3),
    (b3_n1286, 1)
  ]
def ch3_38 : List (Box × Nat) :=
  [
    (b3_n1288, 1),
    (b3_n1292, 2),
    (b3_n1300, 1),
    (b3_n1304, 1),
    (b3_n1306, 2),
    (b3_n1307, 1),
    (b3_n1303, 1),
    (b3_n1299, 1),
    (b3_n1297, 2),
    (b3_n1295, 2),
    (b3_n1291, 1),
    (b3_n1283, 1),
    (b3_n1310, 2),
    (b3_n1312, 1),
    (b3_n1314, 1),
    (b3_n1318, 2)
  ]
def ch3_39 : List (Box × Nat) :=
  [
    (b3_n1328, 2),
    (b3_n1330, 1),
    (b3_n1334, 2),
    (b3_n1335, 2),
    (b3_n1333, 1),
    (b3_n1327, 1),
    (b3_n1325, 1),
    (b3_n1323, 1),
    (b3_n1321, 2),
    (b3_n1317, 1),
    (b3_n1309, 2),
    (b3_n1279, 1),
    (b3_n1231, 1),
    (b3_n819, 1),
    (b3_n89, 2),
    (b3_n87, 2)
  ]
def ch3_40 : List (Box × Nat) :=
  [
    (b3_n81, 1),
    (b3_n79, 1),
    (b3_n77, 1),
    (b3_n71, 1),
    (b3_n69, 1),
    (b3_n67, 1),
    (b3_n65, 1),
    (b3_n63, 1),
    (b3_n61, 1),
    (b3_n57, 1),
    (b3_n55, 1),
    (b3_n45, 1),
    (b3_n43, 1),
    (b3_n41, 1),
    (b3_n39, 1),
    (b3_n35, 1)
  ]
def ch3_41 : List (Box × Nat) :=
  [
    (b3_n33, 1),
    (b3_n31, 1),
    (b3_n29, 1),
    (b3_n27, 1),
    (b3_n25, 1),
    (b3_n23, 1),
    (b3_n21, 1),
    (b3_n19, 1),
    (b3_n17, 1),
    (b3_n13, 1),
    (b3_n11, 1),
    (b3_n7, 1),
    (b3_n5, 1)
  ]
def greedyLeaves3 : List (Box × Nat) :=
  ch3_0 ++ ch3_1 ++ ch3_2 ++ ch3_3 ++ ch3_4 ++ ch3_5 ++ ch3_6 ++ ch3_7 ++ ch3_8 ++ ch3_9 ++ ch3_10 ++ ch3_11 ++ ch3_12 ++ ch3_13 ++ ch3_14 ++ ch3_15 ++ ch3_16 ++ ch3_17 ++ ch3_18 ++ ch3_19 ++ ch3_20 ++ ch3_21 ++ ch3_22 ++ ch3_23 ++ ch3_24 ++ ch3_25 ++ ch3_26 ++ ch3_27 ++ ch3_28 ++ ch3_29 ++ ch3_30 ++ ch3_31 ++ ch3_32 ++ ch3_33 ++ ch3_34 ++ ch3_35 ++ ch3_36 ++ ch3_37 ++ ch3_38 ++ ch3_39 ++ ch3_40 ++ ch3_41

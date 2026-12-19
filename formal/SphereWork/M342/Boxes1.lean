import SphereWork.M342.Canon.Cert
open Sphere.Work.M341.Cert
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def b1_n0 : Box := setCoordL (rootBox 1) 4 (-12582912)
def b1_n1 : Box := setCoordR (rootBox 1) 4 (-12582912)
def b1_n2 : Box := setCoordL b1_n1 9 (-12582912)
def b1_n3 : Box := setCoordR b1_n1 9 (-12582912)
def b1_n4 : Box := setCoordL b1_n3 1 8388608
def b1_n5 : Box := setCoordR b1_n3 1 8388608
def b1_n6 : Box := setCoordL b1_n4 6 8388608
def b1_n7 : Box := setCoordR b1_n4 6 8388608
def b1_n8 : Box := setCoordL b1_n6 4 (-3145728)
def b1_n9 : Box := setCoordR b1_n6 4 (-3145728)
def b1_n10 : Box := setCoordL b1_n9 9 (-3145728)
def b1_n11 : Box := setCoordR b1_n9 9 (-3145728)
def b1_n12 : Box := setCoordL b1_n11 4 3932160
def b1_n13 : Box := setCoordR b1_n11 4 3932160
def b1_n14 : Box := setCoordL b1_n12 9 3932160
def b1_n15 : Box := setCoordR b1_n12 9 3932160
def b1_n16 : Box := setCoordL b1_n14 5 10485760
def b1_n17 : Box := setCoordR b1_n14 5 10485760
def b1_n18 : Box := setCoordL b1_n16 10 20971520
def b1_n19 : Box := setCoordR b1_n16 10 20971520
def b1_n20 : Box := setCoordL b1_n18 2 12582912
def b1_n21 : Box := setCoordR b1_n18 2 12582912
def b1_n22 : Box := setCoordL b1_n20 7 12582912
def b1_n23 : Box := setCoordR b1_n20 7 12582912
def b1_n24 : Box := setCoordL b1_n22 3 4194304
def b1_n25 : Box := setCoordR b1_n22 3 4194304
def b1_n26 : Box := setCoordL b1_n24 8 4194304
def b1_n27 : Box := setCoordR b1_n24 8 4194304
def b1_n28 : Box := setCoordL b1_n26 10 5242880
def b1_n29 : Box := setCoordR b1_n26 10 5242880
def b1_n30 : Box := setCoordL b1_n29 1 2097152
def b1_n31 : Box := setCoordR b1_n29 1 2097152
def b1_n32 : Box := setCoordL b1_n30 6 2097152
def b1_n33 : Box := setCoordR b1_n30 6 2097152
def b1_n34 : Box := setCoordL b1_n32 10 13107200
def b1_n35 : Box := setCoordR b1_n32 10 13107200
def b1_n36 : Box := setCoordL b1_n34 4 (-1376256)
def b1_n37 : Box := setCoordR b1_n34 4 (-1376256)
def b1_n38 : Box := setCoordL b1_n37 9 2162688
def b1_n39 : Box := setCoordR b1_n37 9 2162688
def b1_n40 : Box := setCoordL b1_n38 5 2621440
def b1_n41 : Box := setCoordR b1_n38 5 2621440
def b1_n42 : Box := setCoordL b1_n41 2 3145728
def b1_n43 : Box := setCoordR b1_n41 2 3145728
def b1_n44 : Box := setCoordL b1_n42 7 3145728
def b1_n45 : Box := setCoordR b1_n42 7 3145728
def b1_n46 : Box := setCoordL b1_n44 4 2605056
def b1_n47 : Box := setCoordR b1_n44 4 2605056
def b1_n48 : Box := setCoordL b1_n46 9 (-1818624)
def b1_n49 : Box := setCoordR b1_n46 9 (-1818624)
def b1_n50 : Box := setCoordL b1_n49 5 4587520
def b1_n51 : Box := setCoordR b1_n49 5 4587520
def b1_n52 : Box := setCoordL b1_n51 10 11141120
def b1_n53 : Box := setCoordR b1_n51 10 11141120
def b1_n54 : Box := setCoordL b1_n52 3 1048576
def b1_n55 : Box := setCoordR b1_n52 3 1048576
def b1_n56 : Box := setCoordL b1_n54 8 1048576
def b1_n57 : Box := setCoordR b1_n54 8 1048576
def b1_n58 : Box := setCoordL b1_n56 4 1609728
def b1_n59 : Box := setCoordR b1_n56 4 1609728
def b1_n60 : Box := setCoordL b1_n58 1 1572864
def b1_n61 : Box := setCoordR b1_n58 1 1572864
def b1_n62 : Box := setCoordL b1_n60 6 1572864
def b1_n63 : Box := setCoordR b1_n60 6 1572864
def b1_n64 : Box := setCoordL b1_n62 5 6062080
def b1_n65 : Box := setCoordR b1_n62 5 6062080
def b1_n66 : Box := setCoordL b1_n65 2 1572864
def b1_n67 : Box := setCoordR b1_n65 2 1572864
def b1_n68 : Box := setCoordL b1_n66 7 2359296
def b1_n69 : Box := setCoordR b1_n66 7 2359296
def b1_n70 : Box := setCoordL b1_n68 3 786432
def b1_n71 : Box := setCoordR b1_n68 3 786432
def b1_n72 : Box := setCoordL b1_n70 8 786432
def b1_n73 : Box := setCoordR b1_n70 8 786432
def b1_n74 : Box := setCoordL b1_n72 7 589824
def b1_n75 : Box := setCoordR b1_n72 7 589824
def b1_n76 : Box := setCoordL b1_n75 7 1916928
def b1_n77 : Box := setCoordR b1_n75 7 1916928
def b1_n78 : Box := setCoordL b1_n76 2 393216
def b1_n79 : Box := setCoordR b1_n76 2 393216
def b1_n80 : Box := setCoordL b1_n79 7 1585152
def b1_n81 : Box := setCoordR b1_n79 7 1585152
def b1_n82 : Box := setCoordL b1_n80 9 (-823296)
def b1_n83 : Box := setCoordR b1_n80 9 (-823296)
def b1_n84 : Box := setCoordL b1_n82 6 1179648
def b1_n85 : Box := setCoordR b1_n82 6 1179648
def b1_n86 : Box := setCoordL b1_n84 9 (-1569792)
def b1_n87 : Box := setCoordR b1_n84 9 (-1569792)
def b1_n88 : Box := setCoordL b1_n87 8 589824
def b1_n89 : Box := setCoordR b1_n87 8 589824
def b1_n90 : Box := setCoordL b1_n88 10 9666560
def b1_n91 : Box := setCoordR b1_n88 10 9666560
def b1_n92 : Box := setCoordL b1_n90 10 6348800
def b1_n93 : Box := setCoordR b1_n90 10 6348800
def b1_n94 : Box := setCoordL b1_n93 9 (-1383168)
def b1_n95 : Box := setCoordR b1_n93 9 (-1383168)
def b1_n96 : Box := setCoordL b1_n95 4 (-629760)
def b1_n97 : Box := setCoordR b1_n95 4 (-629760)
def b1_n98 : Box := setCoordL b1_n96 3 393216
def b1_n99 : Box := setCoordR b1_n96 3 393216
def b1_n100 : Box := setCoordL b1_n98 0 838860
def b1_n101 : Box := setCoordR b1_n98 0 838860
def b1_n102 : Box := setCoordL b1_n101 10 7178240
def b1_n103 : Box := setCoordR b1_n101 10 7178240
def b1_n104 : Box := setCoordL b1_n103 8 294912
def b1_n105 : Box := setCoordR b1_n103 8 294912
def b1_n106 : Box := setCoordL b1_n104 5 7168000
def b1_n107 : Box := setCoordR b1_n104 5 7168000
def b1_n108 : Box := setCoordL b1_n107 5 9656320
def b1_n109 : Box := setCoordR b1_n107 5 9656320
def b1_n110 : Box := setCoordL b1_n108 6 884736
def b1_n111 : Box := setCoordR b1_n108 6 884736
def b1_n112 : Box := setCoordL b1_n110 0 964689
def b1_n113 : Box := setCoordR b1_n110 0 964689
def b1_n114 : Box := setCoordL b1_n113 10 7800320
def b1_n115 : Box := setCoordR b1_n113 10 7800320
def b1_n116 : Box := setCoordL b1_n115 2 688128
def b1_n117 : Box := setCoordR b1_n115 2 688128
def b1_n118 : Box := setCoordL b1_n117 7 838656
def b1_n119 : Box := setCoordR b1_n117 7 838656
def b1_n120 : Box := setCoordL b1_n119 3 196608
def b1_n121 : Box := setCoordR b1_n119 3 196608
def b1_n122 : Box := setCoordL b1_n120 1 1179648
def b1_n123 : Box := setCoordR b1_n120 1 1179648
def b1_n124 : Box := setCoordL b1_n122 2 909312
def b1_n125 : Box := setCoordR b1_n122 2 909312
def b1_n126 : Box := setCoordL b1_n125 0 1059061
def b1_n127 : Box := setCoordR b1_n125 0 1059061
def b1_n128 : Box := setCoordL b1_n127 5 7790080
def b1_n129 : Box := setCoordR b1_n127 5 7790080
def b1_n130 : Box := setCoordL b1_n129 10 8266880
def b1_n131 : Box := setCoordR b1_n129 10 8266880
def b1_n132 : Box := setCoordL b1_n131 6 663552
def b1_n133 : Box := setCoordR b1_n131 6 663552
def b1_n134 : Box := setCoordL b1_n132 4 (-1189632)
def b1_n135 : Box := setCoordR b1_n132 4 (-1189632)
def b1_n136 : Box := setCoordL b1_n135 9 (-963264)
def b1_n137 : Box := setCoordR b1_n135 9 (-963264)
def b1_n138 : Box := setCoordL b1_n136 1 884736
def b1_n139 : Box := setCoordR b1_n136 1 884736
def b1_n140 : Box := setCoordL b1_n138 6 497664
def b1_n141 : Box := setCoordR b1_n138 6 497664
def b1_n142 : Box := setCoordL b1_n140 4 (-769728)
def b1_n143 : Box := setCoordR b1_n140 4 (-769728)
def b1_n144 : Box := setCoordL b1_n142 5 9189760
def b1_n145 : Box := setCoordR b1_n142 5 9189760
def b1_n146 : Box := setCoordL b1_n144 1 663552
def b1_n147 : Box := setCoordR b1_n144 1 663552
def b1_n148 : Box := setCoordL b1_n146 0 1200619
def b1_n149 : Box := setCoordR b1_n146 0 1200619
def b1_n150 : Box := setCoordL b1_n97 5 7168000
def b1_n151 : Box := setCoordR b1_n97 5 7168000
def b1_n152 : Box := setCoordL b1_n150 10 8007680
def b1_n153 : Box := setCoordR b1_n150 10 8007680
def b1_n154 : Box := setCoordL b1_n152 1 1179648
def b1_n155 : Box := setCoordR b1_n152 1 1179648
def b1_n156 : Box := setCoordL b1_n154 4 (-69888)
def b1_n157 : Box := setCoordR b1_n154 4 (-69888)
def b1_n158 : Box := setCoordL b1_n157 4 350016
def b1_n159 : Box := setCoordR b1_n157 4 350016
def b1_n160 : Box := setCoordL b1_n159 0 838860
def b1_n161 : Box := setCoordR b1_n159 0 838860
def b1_n162 : Box := setCoordL b1_n151 5 9656320
def b1_n163 : Box := setCoordR b1_n151 5 9656320
def b1_n164 : Box := setCoordL b1_n162 2 688128
def b1_n165 : Box := setCoordR b1_n162 2 688128
def b1_n166 : Box := setCoordL b1_n165 4 (-69888)
def b1_n167 : Box := setCoordR b1_n165 4 (-69888)
def b1_n168 : Box := setCoordL b1_n166 0 1006633
def b1_n169 : Box := setCoordR b1_n166 0 1006633
def b1_n170 : Box := setCoordL b1_n167 3 589824
def b1_n171 : Box := setCoordR b1_n167 3 589824
def b1_n172 : Box := setCoordL b1_n170 10 7178240
def b1_n173 : Box := setCoordR b1_n170 10 7178240
def b1_n174 : Box := setCoordL b1_n172 0 838860
def b1_n175 : Box := setCoordR b1_n172 0 838860
def b1_n176 : Box := setCoordL b1_n173 1 393216
def b1_n177 : Box := setCoordR b1_n173 1 393216
def b1_n178 : Box := setCoordL b1_n176 4 350016
def b1_n179 : Box := setCoordR b1_n176 4 350016
def b1_n180 : Box := setCoordL b1_n179 4 664944
def b1_n181 : Box := setCoordR b1_n179 4 664944
def b1_n182 : Box := setCoordL b1_n181 4 1373532
def b1_n183 : Box := setCoordR b1_n181 4 1373532
def b1_n184 : Box := setCoordL b1_n182 0 838860
def b1_n185 : Box := setCoordR b1_n182 0 838860
def b1_n186 : Box := setCoordL b1_n185 3 294912
def b1_n187 : Box := setCoordR b1_n185 3 294912
def b1_n188 : Box := setCoordL b1_n186 8 294912
def b1_n189 : Box := setCoordR b1_n186 8 294912
def b1_n190 : Box := setCoordL b1_n188 3 221184
def b1_n191 : Box := setCoordR b1_n188 3 221184
def b1_n192 : Box := setCoordL b1_n190 0 964689
def b1_n193 : Box := setCoordR b1_n190 0 964689
def b1_n194 : Box := setCoordL b1_n193 10 7800320
def b1_n195 : Box := setCoordR b1_n193 10 7800320
def b1_n196 : Box := setCoordL b1_n195 7 838656
def b1_n197 : Box := setCoordR b1_n195 7 838656
def b1_n198 : Box := setCoordL b1_n197 2 909312
def b1_n199 : Box := setCoordR b1_n197 2 909312
def b1_n200 : Box := setCoordL b1_n199 0 1059061
def b1_n201 : Box := setCoordR b1_n199 0 1059061
def b1_n202 : Box := setCoordL b1_n201 5 7790080
def b1_n203 : Box := setCoordR b1_n201 5 7790080
def b1_n204 : Box := setCoordL b1_n203 6 884736
def b1_n205 : Box := setCoordR b1_n203 6 884736
def b1_n206 : Box := setCoordL b1_n204 0 1271398
def b1_n207 : Box := setCoordR b1_n204 0 1271398
def b1_n208 : Box := setCoordL b1_n206 5 9189760
def b1_n209 : Box := setCoordR b1_n206 5 9189760
def b1_n210 : Box := setCoordL b1_n208 10 8266880
def b1_n211 : Box := setCoordR b1_n208 10 8266880
def b1_n212 : Box := setCoordL b1_n211 6 663552
def b1_n213 : Box := setCoordR b1_n211 6 663552
def b1_n214 : Box := setCoordL b1_n212 0 1165229
def b1_n215 : Box := setCoordR b1_n212 0 1165229
def b1_n216 : Box := setCoordL b1_n177 4 350016
def b1_n217 : Box := setCoordR b1_n177 4 350016
def b1_n218 : Box := setCoordL b1_n217 1 1277952
def b1_n219 : Box := setCoordR b1_n217 1 1277952
def b1_n220 : Box := setCoordL b1_n218 4 664944
def b1_n221 : Box := setCoordR b1_n218 4 664944
def b1_n222 : Box := setCoordL b1_n221 4 1373532
def b1_n223 : Box := setCoordR b1_n221 4 1373532
def b1_n224 : Box := setCoordL b1_n222 0 838860
def b1_n225 : Box := setCoordR b1_n222 0 838860
def b1_n226 : Box := setCoordL b1_n225 4 1196385
def b1_n227 : Box := setCoordR b1_n225 4 1196385
def b1_n228 : Box := setCoordL b1_n226 0 964689
def b1_n229 : Box := setCoordR b1_n226 0 964689
def b1_n230 : Box := setCoordL b1_n229 10 7800320
def b1_n231 : Box := setCoordR b1_n229 10 7800320
def b1_n232 : Box := setCoordL b1_n231 9 (-1243200)
def b1_n233 : Box := setCoordR b1_n231 9 (-1243200)
def b1_n234 : Box := setCoordL b1_n233 7 838656
def b1_n235 : Box := setCoordR b1_n233 7 838656
def b1_n236 : Box := setCoordL b1_n235 2 909312
def b1_n237 : Box := setCoordR b1_n235 2 909312
def b1_n238 : Box := setCoordL b1_n237 0 1059061
def b1_n239 : Box := setCoordR b1_n237 0 1059061
def b1_n240 : Box := setCoordL b1_n239 5 7790080
def b1_n241 : Box := setCoordR b1_n239 5 7790080
def b1_n242 : Box := setCoordL b1_n241 8 442368
def b1_n243 : Box := setCoordR b1_n241 8 442368
def b1_n244 : Box := setCoordL b1_n242 7 1025280
def b1_n245 : Box := setCoordR b1_n242 7 1025280
def b1_n246 : Box := setCoordL b1_n245 2 1406976
def b1_n247 : Box := setCoordR b1_n245 2 1406976
def b1_n248 : Box := setCoordL b1_n246 7 1445184
def b1_n249 : Box := setCoordR b1_n246 7 1445184
def b1_n250 : Box := setCoordL b1_n248 10 8266880
def b1_n251 : Box := setCoordR b1_n248 10 8266880
def b1_n252 : Box := setCoordL b1_n251 0 1129840
def b1_n253 : Box := setCoordR b1_n251 0 1129840
def b1_n254 : Box := setCoordL b1_n253 5 8256640
def b1_n255 : Box := setCoordR b1_n253 5 8256640
def b1_n256 : Box := setCoordL b1_n255 6 884736
def b1_n257 : Box := setCoordR b1_n255 6 884736
def b1_n258 : Box := setCoordL b1_n256 4 1063524
def b1_n259 : Box := setCoordR b1_n256 4 1063524
def b1_n260 : Box := setCoordL b1_n258 8 331776
def b1_n261 : Box := setCoordR b1_n258 8 331776
def b1_n262 : Box := setCoordL b1_n260 9 (-1138224)
def b1_n263 : Box := setCoordR b1_n260 9 (-1138224)
def b1_n264 : Box := setCoordL b1_n263 5 8606560
def b1_n265 : Box := setCoordR b1_n263 5 8606560
def b1_n266 : Box := setCoordL b1_n265 1 614400
def b1_n267 : Box := setCoordR b1_n265 1 614400
def b1_n268 : Box := setCoordL b1_n267 6 442368
def b1_n269 : Box := setCoordR b1_n267 6 442368
def b1_n270 : Box := setCoordL b1_n83 9 1416192
def b1_n271 : Box := setCoordR b1_n83 9 1416192
def b1_n272 : Box := setCoordL b1_n270 10 6717440
def b1_n273 : Box := setCoordR b1_n270 10 6717440
def b1_n274 : Box := setCoordL b1_n272 5 8273920
def b1_n275 : Box := setCoordR b1_n272 5 8273920
def b1_n276 : Box := setCoordL b1_n274 1 1179648
def b1_n277 : Box := setCoordR b1_n274 1 1179648
def b1_n278 : Box := setCoordL b1_n276 6 1179648
def b1_n279 : Box := setCoordR b1_n276 6 1179648
def b1_n280 : Box := setCoordL b1_n278 5 7168000
def b1_n281 : Box := setCoordR b1_n278 5 7168000
def b1_n282 : Box := setCoordL b1_n280 10 5611520
def b1_n283 : Box := setCoordR b1_n280 10 5611520
def b1_n284 : Box := setCoordL b1_n283 3 589824
def b1_n285 : Box := setCoordR b1_n283 3 589824
def b1_n286 : Box := setCoordL b1_n284 8 589824
def b1_n287 : Box := setCoordR b1_n284 8 589824
def b1_n288 : Box := setCoordL b1_n286 0 838860
def b1_n289 : Box := setCoordR b1_n286 0 838860
def b1_n290 : Box := setCoordL b1_n288 4 863232
def b1_n291 : Box := setCoordR b1_n288 4 863232
def b1_n292 : Box := setCoordL b1_n290 4 (-816384)
def b1_n293 : Box := setCoordR b1_n290 4 (-816384)
def b1_n294 : Box := setCoordL b1_n293 9 856320
def b1_n295 : Box := setCoordR b1_n293 9 856320
def b1_n296 : Box := setCoordL b1_n294 1 884736
def b1_n297 : Box := setCoordR b1_n294 1 884736
def b1_n298 : Box := setCoordL b1_n296 6 589824
def b1_n299 : Box := setCoordR b1_n296 6 589824
def b1_n300 : Box := setCoordL b1_n298 1 663552
def b1_n301 : Box := setCoordR b1_n298 1 663552
def b1_n302 : Box := setCoordL b1_n300 1 497664
def b1_n303 : Box := setCoordR b1_n300 1 497664
def b1_n304 : Box := setCoordL b1_n302 6 294912
def b1_n305 : Box := setCoordR b1_n302 6 294912
def b1_n306 : Box := setCoordL b1_n273 10 10035200
def b1_n307 : Box := setCoordR b1_n273 10 10035200
def b1_n308 : Box := setCoordL b1_n306 4 (-629760)
def b1_n309 : Box := setCoordR b1_n306 4 (-629760)
def b1_n310 : Box := setCoordL b1_n308 5 7168000
def b1_n311 : Box := setCoordR b1_n308 5 7168000
def b1_n312 : Box := setCoordL b1_n310 10 8376320
def b1_n313 : Box := setCoordR b1_n310 10 8376320
def b1_n314 : Box := setCoordL b1_n312 1 1179648
def b1_n315 : Box := setCoordR b1_n312 1 1179648
def b1_n316 : Box := setCoordL b1_n314 6 1179648
def b1_n317 : Box := setCoordR b1_n314 6 1179648
def b1_n318 : Box := setCoordL b1_n316 1 884736
def b1_n319 : Box := setCoordR b1_n316 1 884736
def b1_n320 : Box := setCoordL b1_n318 10 7546880
def b1_n321 : Box := setCoordR b1_n318 10 7546880
def b1_n322 : Box := setCoordL b1_n320 3 589824
def b1_n323 : Box := setCoordR b1_n320 3 589824
def b1_n324 : Box := setCoordL b1_n322 8 589824
def b1_n325 : Box := setCoordR b1_n322 8 589824
def b1_n326 : Box := setCoordL b1_n324 0 1006633
def b1_n327 : Box := setCoordR b1_n324 0 1006633
def b1_n328 : Box := setCoordL b1_n326 6 884736
def b1_n329 : Box := setCoordR b1_n326 6 884736
def b1_n330 : Box := setCoordL b1_n328 1 663552
def b1_n331 : Box := setCoordR b1_n328 1 663552
def b1_n332 : Box := setCoordL b1_n330 4 (-1189632)
def b1_n333 : Box := setCoordR b1_n330 4 (-1189632)
def b1_n334 : Box := setCoordL b1_n333 5 6338560
def b1_n335 : Box := setCoordR b1_n333 5 6338560
def b1_n336 : Box := setCoordL b1_n335 3 294912
def b1_n337 : Box := setCoordR b1_n335 3 294912
def b1_n338 : Box := setCoordL b1_n336 8 294912
def b1_n339 : Box := setCoordR b1_n336 8 294912
def b1_n340 : Box := setCoordL b1_n338 4 (-1049664)
def b1_n341 : Box := setCoordR b1_n338 4 (-1049664)
def b1_n342 : Box := setCoordL b1_n341 2 983040
def b1_n343 : Box := setCoordR b1_n341 2 983040
def b1_n344 : Box := setCoordL b1_n342 7 838656
def b1_n345 : Box := setCoordR b1_n342 7 838656
def b1_n346 : Box := setCoordL b1_n344 4 (-944688)
def b1_n347 : Box := setCoordR b1_n344 4 (-944688)
def b1_n348 : Box := setCoordL b1_n347 0 838860
def b1_n349 : Box := setCoordR b1_n347 0 838860
def b1_n350 : Box := setCoordL b1_n348 9 856320
def b1_n351 : Box := setCoordR b1_n348 9 856320
def b1_n352 : Box := setCoordL b1_n350 6 663552
def b1_n353 : Box := setCoordR b1_n350 6 663552
def b1_n354 : Box := setCoordL b1_n352 1 331776
def b1_n355 : Box := setCoordR b1_n352 1 331776
def b1_n356 : Box := setCoordL b1_n354 6 165888
def b1_n357 : Box := setCoordR b1_n354 6 165888
def b1_n358 : Box := setCoordL b1_n357 6 414720
def b1_n359 : Box := setCoordR b1_n357 6 414720
def b1_n360 : Box := setCoordL b1_n311 5 9656320
def b1_n361 : Box := setCoordR b1_n311 5 9656320
def b1_n362 : Box := setCoordL b1_n360 2 688128
def b1_n363 : Box := setCoordR b1_n360 2 688128
def b1_n364 : Box := setCoordL b1_n363 9 (-263424)
def b1_n365 : Box := setCoordR b1_n363 9 (-263424)
def b1_n366 : Box := setCoordL b1_n364 3 393216
def b1_n367 : Box := setCoordR b1_n364 3 393216
def b1_n368 : Box := setCoordL b1_n366 8 393216
def b1_n369 : Box := setCoordR b1_n366 8 393216
def b1_n370 : Box := setCoordL b1_n368 3 196608
def b1_n371 : Box := setCoordR b1_n368 3 196608
def b1_n372 : Box := setCoordL b1_n370 8 196608
def b1_n373 : Box := setCoordR b1_n370 8 196608
def b1_n374 : Box := setCoordL b1_n372 4 (-1189632)
def b1_n375 : Box := setCoordR b1_n372 4 (-1189632)
def b1_n376 : Box := setCoordL b1_n375 9 (-403392)
def b1_n377 : Box := setCoordR b1_n375 9 (-403392)
def b1_n378 : Box := setCoordL b1_n376 0 838860
def b1_n379 : Box := setCoordR b1_n376 0 838860
def b1_n380 : Box := setCoordL b1_n379 9 (-508368)
def b1_n381 : Box := setCoordR b1_n379 9 (-508368)
def b1_n382 : Box := setCoordL b1_n380 1 1179648
def b1_n383 : Box := setCoordR b1_n380 1 1179648
def b1_n384 : Box := setCoordL b1_n382 6 1179648
def b1_n385 : Box := setCoordR b1_n382 6 1179648
def b1_n386 : Box := setCoordL b1_n384 0 964689
def b1_n387 : Box := setCoordR b1_n384 0 964689
def b1_n388 : Box := setCoordL b1_n387 10 7546880
def b1_n389 : Box := setCoordR b1_n387 10 7546880
def b1_n390 : Box := setCoordL b1_n389 5 7790080
def b1_n391 : Box := setCoordR b1_n389 5 7790080
def b1_n392 : Box := setCoordL b1_n391 10 9413120
def b1_n393 : Box := setCoordR b1_n391 10 9413120
def b1_n394 : Box := setCoordL b1_n392 9 (-665832)
def b1_n395 : Box := setCoordR b1_n392 9 (-665832)
def b1_n396 : Box := setCoordL b1_n365 10 7546880
def b1_n397 : Box := setCoordR b1_n365 10 7546880
def b1_n398 : Box := setCoordL b1_n396 1 1179648
def b1_n399 : Box := setCoordR b1_n396 1 1179648
def b1_n400 : Box := setCoordL b1_n398 6 1179648
def b1_n401 : Box := setCoordR b1_n398 6 1179648
def b1_n402 : Box := setCoordL b1_n400 5 8412160
def b1_n403 : Box := setCoordR b1_n400 5 8412160
def b1_n404 : Box := setCoordL b1_n402 3 589824
def b1_n405 : Box := setCoordR b1_n402 3 589824
def b1_n406 : Box := setCoordL b1_n404 8 589824
def b1_n407 : Box := setCoordR b1_n404 8 589824
def b1_n408 : Box := setCoordL b1_n406 0 1006633
def b1_n409 : Box := setCoordR b1_n406 0 1006633
def b1_n410 : Box := setCoordL b1_n408 9 996288
def b1_n411 : Box := setCoordR b1_n408 9 996288
def b1_n412 : Box := setCoordL b1_n410 1 884736
def b1_n413 : Box := setCoordR b1_n410 1 884736
def b1_n414 : Box := setCoordL b1_n412 1 663552
def b1_n415 : Box := setCoordR b1_n412 1 663552
def b1_n416 : Box := setCoordL b1_n414 6 884736
def b1_n417 : Box := setCoordR b1_n414 6 884736
def b1_n418 : Box := setCoordL b1_n416 9 51504
def b1_n419 : Box := setCoordR b1_n416 9 51504
def b1_n420 : Box := setCoordL b1_n419 9 287700
def b1_n421 : Box := setCoordR b1_n419 9 287700
def b1_n422 : Box := setCoordL b1_n421 4 (-1189632)
def b1_n423 : Box := setCoordR b1_n421 4 (-1189632)
def b1_n424 : Box := setCoordL b1_n423 5 7790080
def b1_n425 : Box := setCoordR b1_n423 5 7790080
def b1_n426 : Box := setCoordL b1_n424 9 464847
def b1_n427 : Box := setCoordR b1_n424 9 464847
def b1_n428 : Box := setCoordL b1_n427 3 294912
def b1_n429 : Box := setCoordR b1_n427 3 294912
def b1_n430 : Box := setCoordL b1_n428 8 294912
def b1_n431 : Box := setCoordR b1_n428 8 294912
def b1_n432 : Box := setCoordL b1_n430 4 (-1049664)
def b1_n433 : Box := setCoordR b1_n430 4 (-1049664)
def b1_n434 : Box := setCoordL b1_n433 10 6924800
def b1_n435 : Box := setCoordR b1_n433 10 6924800
def b1_n436 : Box := setCoordL b1_n435 7 1087488
def b1_n437 : Box := setCoordR b1_n435 7 1087488
def b1_n438 : Box := setCoordL b1_n436 4 (-944688)
def b1_n439 : Box := setCoordR b1_n436 4 (-944688)
def b1_n440 : Box := setCoordL b1_n439 0 754974
def b1_n441 : Box := setCoordR b1_n439 0 754974
def b1_n442 : Box := setCoordL b1_n441 6 663552
def b1_n443 : Box := setCoordR b1_n441 6 663552
def b1_n444 : Box := setCoordL b1_n442 2 1130496
def b1_n445 : Box := setCoordR b1_n442 2 1130496
def b1_n446 : Box := setCoordL b1_n444 3 221184
def b1_n447 : Box := setCoordR b1_n444 3 221184
def b1_n448 : Box := setCoordL b1_n446 9 863427
def b1_n449 : Box := setCoordR b1_n446 9 863427
def b1_n450 : Box := setCoordL b1_n448 9 564492
def b1_n451 : Box := setCoordR b1_n448 9 564492
def b1_n452 : Box := setCoordL b1_n451 1 497664
def b1_n453 : Box := setCoordR b1_n451 1 497664
def b1_n454 : Box := setCoordL b1_n452 6 165888
def b1_n455 : Box := setCoordR b1_n452 6 165888
def b1_n456 : Box := setCoordL b1_n455 1 248832
def b1_n457 : Box := setCoordR b1_n455 1 248832
def b1_n458 : Box := setCoordL b1_n397 7 838656
def b1_n459 : Box := setCoordR b1_n397 7 838656
def b1_n460 : Box := setCoordL b1_n459 0 838860
def b1_n461 : Box := setCoordR b1_n459 0 838860
def b1_n462 : Box := setCoordL b1_n461 1 393216
def b1_n463 : Box := setCoordR b1_n461 1 393216
def b1_n464 : Box := setCoordL b1_n462 3 393216
def b1_n465 : Box := setCoordR b1_n462 3 393216
def b1_n466 : Box := setCoordL b1_n464 3 294912
def b1_n467 : Box := setCoordR b1_n464 3 294912
def b1_n468 : Box := setCoordL b1_n466 3 221184
def b1_n469 : Box := setCoordR b1_n466 3 221184
def b1_n470 : Box := setCoordL b1_n468 6 393216
def b1_n471 : Box := setCoordR b1_n468 6 393216
def b1_n472 : Box := setCoordL b1_n470 9 156480
def b1_n473 : Box := setCoordR b1_n470 9 156480
def b1_n474 : Box := setCoordL b1_n473 9 471408
def b1_n475 : Box := setCoordR b1_n473 9 471408
def b1_n476 : Box := setCoordL b1_n475 8 393216
def b1_n477 : Box := setCoordR b1_n475 8 393216
def b1_n478 : Box := setCoordL b1_n476 8 294912
def b1_n479 : Box := setCoordR b1_n476 8 294912
def b1_n480 : Box := setCoordL b1_n478 8 221184
def b1_n481 : Box := setCoordR b1_n478 8 221184
def b1_n482 : Box := setCoordL b1_n480 0 964689
def b1_n483 : Box := setCoordR b1_n480 0 964689
def b1_n484 : Box := setCoordL b1_n483 0 1247805
def b1_n485 : Box := setCoordR b1_n483 0 1247805
def b1_n486 : Box := setCoordL b1_n484 5 9034240
def b1_n487 : Box := setCoordR b1_n484 5 9034240
def b1_n488 : Box := setCoordL b1_n486 10 9413120
def b1_n489 : Box := setCoordR b1_n486 10 9413120
def b1_n490 : Box := setCoordL b1_n488 5 7634560
def b1_n491 : Box := setCoordR b1_n488 5 7634560
def b1_n492 : Box := setCoordL b1_n491 0 1106247
def b1_n493 : Box := setCoordR b1_n491 0 1106247
def b1_n494 : Box := setCoordL b1_n471 9 156480
def b1_n495 : Box := setCoordR b1_n471 9 156480
def b1_n496 : Box := setCoordL b1_n494 6 688128
def b1_n497 : Box := setCoordR b1_n494 6 688128
def b1_n498 : Box := setCoordL b1_n497 8 196608
def b1_n499 : Box := setCoordR b1_n497 8 196608
def b1_n500 : Box := setCoordL b1_n499 4 (-1189632)
def b1_n501 : Box := setCoordR b1_n499 4 (-1189632)
def b1_n502 : Box := setCoordL b1_n501 8 344064
def b1_n503 : Box := setCoordR b1_n501 8 344064
def b1_n504 : Box := setCoordL b1_n503 0 1216348
def b1_n505 : Box := setCoordR b1_n503 0 1216348
def b1_n506 : Box := setCoordL b1_n504 0 1027604
def b1_n507 : Box := setCoordR b1_n504 0 1027604
def b1_n508 : Box := setCoordL b1_n495 5 7790080
def b1_n509 : Box := setCoordR b1_n495 5 7790080
def b1_n510 : Box := setCoordL b1_n508 10 8168960
def b1_n511 : Box := setCoordR b1_n508 10 8168960
def b1_n512 : Box := setCoordL b1_n510 0 964689
def b1_n513 : Box := setCoordR b1_n510 0 964689
def b1_n514 : Box := setCoordL b1_n509 2 909312
def b1_n515 : Box := setCoordR b1_n509 2 909312
def b1_n516 : Box := setCoordL b1_n515 2 1406976
def b1_n517 : Box := setCoordR b1_n515 2 1406976
def b1_n518 : Box := setCoordL b1_n516 0 964689
def b1_n519 : Box := setCoordR b1_n516 0 964689
def b1_n520 : Box := setCoordL b1_n519 0 1059061
def b1_n521 : Box := setCoordR b1_n519 0 1059061
def b1_n522 : Box := setCoordL b1_n521 10 8168960
def b1_n523 : Box := setCoordR b1_n521 10 8168960
def b1_n524 : Box := setCoordL b1_n523 7 1025280
def b1_n525 : Box := setCoordR b1_n523 7 1025280
def b1_n526 : Box := setCoordL b1_n525 6 1277952
def b1_n527 : Box := setCoordR b1_n525 6 1277952
def b1_n528 : Box := setCoordL b1_n526 9 471408
def b1_n529 : Box := setCoordR b1_n526 9 471408
def b1_n530 : Box := setCoordL b1_n529 9 1179996
def b1_n531 : Box := setCoordR b1_n529 9 1179996
def b1_n532 : Box := setCoordL b1_n530 0 1271398
def b1_n533 : Box := setCoordR b1_n530 0 1271398
def b1_n534 : Box := setCoordL b1_n532 5 9189760
def b1_n535 : Box := setCoordR b1_n532 5 9189760
def b1_n536 : Box := setCoordL b1_n534 10 9568640
def b1_n537 : Box := setCoordR b1_n534 10 9568640
def b1_n538 : Box := setCoordL b1_n536 0 1165229
def b1_n539 : Box := setCoordR b1_n536 0 1165229
def b1_n540 : Box := setCoordL b1_n463 4 (-1189632)
def b1_n541 : Box := setCoordR b1_n463 4 (-1189632)
def b1_n542 : Box := setCoordL b1_n541 6 393216
def b1_n543 : Box := setCoordR b1_n541 6 393216
def b1_n544 : Box := setCoordL b1_n542 9 156480
def b1_n545 : Box := setCoordR b1_n542 9 156480
def b1_n546 : Box := setCoordL b1_n545 9 471408
def b1_n547 : Box := setCoordR b1_n545 9 471408
def b1_n548 : Box := setCoordL b1_n547 3 589824
def b1_n549 : Box := setCoordR b1_n547 3 589824
def b1_n550 : Box := setCoordL b1_n548 8 393216
def b1_n551 : Box := setCoordR b1_n548 8 393216
def b1_n552 : Box := setCoordL b1_n550 3 442368
def b1_n553 : Box := setCoordR b1_n550 3 442368
def b1_n554 : Box := setCoordL b1_n552 0 964689
def b1_n555 : Box := setCoordR b1_n552 0 964689
def b1_n556 : Box := setCoordL b1_n555 8 294912
def b1_n557 : Box := setCoordR b1_n555 8 294912
def b1_n558 : Box := setCoordL b1_n556 2 909312
def b1_n559 : Box := setCoordR b1_n556 2 909312
def b1_n560 : Box := setCoordL b1_n559 0 1059061
def b1_n561 : Box := setCoordR b1_n559 0 1059061
def b1_n562 : Box := setCoordL b1_n561 5 7790080
def b1_n563 : Box := setCoordR b1_n561 5 7790080
def b1_n564 : Box := setCoordL b1_n563 10 8168960
def b1_n565 : Box := setCoordR b1_n563 10 8168960
def b1_n566 : Box := setCoordL b1_n565 1 1277952
def b1_n567 : Box := setCoordR b1_n565 1 1277952
def b1_n568 : Box := setCoordL b1_n566 0 1129840
def b1_n569 : Box := setCoordR b1_n566 0 1129840
def b1_n570 : Box := setCoordL b1_n569 0 1236009
def b1_n571 : Box := setCoordR b1_n569 0 1236009
def b1_n572 : Box := setCoordL b1_n543 0 964689
def b1_n573 : Box := setCoordR b1_n543 0 964689
def b1_n574 : Box := setCoordL b1_n573 9 156480
def b1_n575 : Box := setCoordR b1_n573 9 156480
def b1_n576 : Box := setCoordL b1_n574 5 7790080
def b1_n577 : Box := setCoordR b1_n574 5 7790080
def b1_n578 : Box := setCoordL b1_n577 6 688128
def b1_n579 : Box := setCoordR b1_n577 6 688128
def b1_n580 : Box := setCoordL b1_n579 0 1153433
def b1_n581 : Box := setCoordR b1_n579 0 1153433
def b1_n582 : Box := setCoordL b1_n575 5 7790080
def b1_n583 : Box := setCoordR b1_n575 5 7790080
def b1_n584 : Box := setCoordL b1_n582 10 8168960
def b1_n585 : Box := setCoordR b1_n582 10 8168960
def b1_n586 : Box := setCoordL b1_n583 2 909312
def b1_n587 : Box := setCoordR b1_n583 2 909312
def b1_n588 : Box := setCoordL b1_n587 2 1406976
def b1_n589 : Box := setCoordR b1_n587 2 1406976
def b1_n590 : Box := setCoordL b1_n588 0 1059061
def b1_n591 : Box := setCoordR b1_n588 0 1059061
def b1_n592 : Box := setCoordL b1_n591 10 8168960
def b1_n593 : Box := setCoordR b1_n591 10 8168960
def b1_n594 : Box := setCoordL b1_n593 1 1277952
def b1_n595 : Box := setCoordR b1_n593 1 1277952
def b1_n596 : Box := setCoordL b1_n594 7 1025280
def b1_n597 : Box := setCoordR b1_n594 7 1025280
def b1_n598 : Box := setCoordL b1_n597 10 9568640
def b1_n599 : Box := setCoordR b1_n597 10 9568640
def b1_n600 : Box := setCoordL b1_n598 6 1277952
def b1_n601 : Box := setCoordR b1_n598 6 1277952
def b1_n602 : Box := setCoordL b1_n600 9 471408
def b1_n603 : Box := setCoordR b1_n600 9 471408
def b1_n604 : Box := setCoordL b1_n603 9 1179996
def b1_n605 : Box := setCoordR b1_n603 9 1179996
def b1_n606 : Box := setCoordL b1_n604 3 589824
def b1_n607 : Box := setCoordR b1_n604 3 589824
def b1_n608 : Box := setCoordL b1_n606 8 589824
def b1_n609 : Box := setCoordR b1_n606 8 589824
def b1_n610 : Box := setCoordL b1_n608 7 1445184
def b1_n611 : Box := setCoordR b1_n608 7 1445184
def b1_n612 : Box := setCoordL b1_n610 0 1129840
def b1_n613 : Box := setCoordR b1_n610 0 1129840
def b1_n614 : Box := setCoordL b1_n613 5 8256640
def b1_n615 : Box := setCoordR b1_n613 5 8256640
def b1_n616 : Box := setCoordL b1_n615 1 835584
def b1_n617 : Box := setCoordR b1_n615 1 835584
def b1_n618 : Box := setCoordL b1_n616 6 614400
def b1_n619 : Box := setCoordR b1_n616 6 614400
def b1_n620 : Box := setCoordL b1_n309 5 7168000
def b1_n621 : Box := setCoordR b1_n309 5 7168000
def b1_n622 : Box := setCoordL b1_n620 10 8376320
def b1_n623 : Box := setCoordR b1_n620 10 8376320
def b1_n624 : Box := setCoordL b1_n622 1 1179648
def b1_n625 : Box := setCoordR b1_n622 1 1179648
def b1_n626 : Box := setCoordL b1_n624 6 1179648
def b1_n627 : Box := setCoordR b1_n624 6 1179648
def b1_n628 : Box := setCoordL b1_n626 10 7961600
def b1_n629 : Box := setCoordR b1_n626 10 7961600
def b1_n630 : Box := setCoordL b1_n628 3 589824
def b1_n631 : Box := setCoordR b1_n628 3 589824
def b1_n632 : Box := setCoordL b1_n630 8 589824
def b1_n633 : Box := setCoordR b1_n630 8 589824
def b1_n634 : Box := setCoordL b1_n632 0 1006633
def b1_n635 : Box := setCoordR b1_n632 0 1006633
def b1_n636 : Box := setCoordL b1_n634 4 1049856
def b1_n637 : Box := setCoordR b1_n634 4 1049856
def b1_n638 : Box := setCoordL b1_n636 10 7650560
def b1_n639 : Box := setCoordR b1_n636 10 7650560
def b1_n640 : Box := setCoordL b1_n638 5 6338560
def b1_n641 : Box := setCoordR b1_n638 5 6338560
def b1_n642 : Box := setCoordL b1_n641 2 983040
def b1_n643 : Box := setCoordR b1_n641 2 983040
def b1_n644 : Box := setCoordL b1_n642 7 1087488
def b1_n645 : Box := setCoordR b1_n642 7 1087488
def b1_n646 : Box := setCoordL b1_n644 0 838860
def b1_n647 : Box := setCoordR b1_n644 0 838860
def b1_n648 : Box := setCoordL b1_n646 9 856320
def b1_n649 : Box := setCoordR b1_n646 9 856320
def b1_n650 : Box := setCoordL b1_n648 1 884736
def b1_n651 : Box := setCoordR b1_n648 1 884736
def b1_n652 : Box := setCoordL b1_n650 6 884736
def b1_n653 : Box := setCoordR b1_n650 6 884736
def b1_n654 : Box := setCoordL b1_n652 3 442368
def b1_n655 : Box := setCoordR b1_n652 3 442368
def b1_n656 : Box := setCoordL b1_n654 8 442368
def b1_n657 : Box := setCoordR b1_n654 8 442368
def b1_n658 : Box := setCoordL b1_n656 10 7417280
def b1_n659 : Box := setCoordR b1_n656 10 7417280
def b1_n660 : Box := setCoordL b1_n658 2 540672
def b1_n661 : Box := setCoordR b1_n658 2 540672
def b1_n662 : Box := setCoordL b1_n661 7 963072
def b1_n663 : Box := setCoordR b1_n661 7 963072
def b1_n664 : Box := setCoordL b1_n662 2 872448
def b1_n665 : Box := setCoordR b1_n662 2 872448
def b1_n666 : Box := setCoordL b1_n664 7 869760
def b1_n667 : Box := setCoordR b1_n664 7 869760
def b1_n668 : Box := setCoordL b1_n666 2 623616
def b1_n669 : Box := setCoordR b1_n666 2 623616
def b1_n670 : Box := setCoordL b1_n669 7 659808
def b1_n671 : Box := setCoordR b1_n669 7 659808
def b1_n672 : Box := setCoordL b1_n671 2 810240
def b1_n673 : Box := setCoordR b1_n671 2 810240
def b1_n674 : Box := setCoordL b1_n672 4 (-209856)
def b1_n675 : Box := setCoordR b1_n672 4 (-209856)
def b1_n676 : Box := setCoordL b1_n674 9 (-403392)
def b1_n677 : Box := setCoordR b1_n674 9 (-403392)
def b1_n678 : Box := setCoordL b1_n676 6 663552
def b1_n679 : Box := setCoordR b1_n676 6 663552
def b1_n680 : Box := setCoordL b1_n678 5 6545920
def b1_n681 : Box := setCoordR b1_n678 5 6545920
def b1_n682 : Box := setCoordL b1_n681 1 663552
def b1_n683 : Box := setCoordR b1_n681 1 663552
def b1_n684 : Box := setCoordL b1_n682 3 110592
def b1_n685 : Box := setCoordR b1_n682 3 110592
def b1_n686 : Box := setCoordL b1_n684 8 110592
def b1_n687 : Box := setCoordR b1_n684 8 110592
def b1_n688 : Box := setCoordL b1_n686 4 (-314832)
def b1_n689 : Box := setCoordR b1_n686 4 (-314832)
def b1_n690 : Box := setCoordL b1_n688 6 497664
def b1_n691 : Box := setCoordR b1_n688 6 497664
def b1_n692 : Box := setCoordL b1_n690 1 497664
def b1_n693 : Box := setCoordR b1_n690 1 497664
def b1_n694 : Box := setCoordL b1_n692 1 124416
def b1_n695 : Box := setCoordR b1_n692 1 124416
def b1_n696 : Box := setCoordL b1_n695 6 248832
def b1_n697 : Box := setCoordR b1_n695 6 248832
def b1_n698 : Box := setCoordL b1_n677 9 (-88464)
def b1_n699 : Box := setCoordR b1_n677 9 (-88464)
def b1_n700 : Box := setCoordL b1_n698 5 6545920
def b1_n701 : Box := setCoordR b1_n698 5 6545920
def b1_n702 : Box := setCoordL b1_n701 3 110592
def b1_n703 : Box := setCoordR b1_n701 3 110592
def b1_n704 : Box := setCoordL b1_n702 8 110592
def b1_n705 : Box := setCoordR b1_n702 8 110592
def b1_n706 : Box := setCoordL b1_n704 4 (-524784)
def b1_n707 : Box := setCoordR b1_n704 4 (-524784)
def b1_n708 : Box := setCoordL b1_n707 4 (-446052)
def b1_n709 : Box := setCoordR b1_n707 4 (-446052)
def b1_n710 : Box := setCoordL b1_n709 10 7242320
def b1_n711 : Box := setCoordR b1_n709 10 7242320
def b1_n712 : Box := setCoordL b1_n710 1 663552
def b1_n713 : Box := setCoordR b1_n710 1 663552
def b1_n714 : Box := setCoordL b1_n712 6 663552
def b1_n715 : Box := setCoordR b1_n712 6 663552
def b1_n716 : Box := setCoordL b1_n714 1 497664
def b1_n717 : Box := setCoordR b1_n714 1 497664
def b1_n718 : Box := setCoordL b1_n716 6 165888
def b1_n719 : Box := setCoordR b1_n716 6 165888
def b1_n720 : Box := setCoordL b1_n719 1 248832
def b1_n721 : Box := setCoordR b1_n719 1 248832
def b1_n722 : Box := setCoordL b1_n699 1 221184
def b1_n723 : Box := setCoordR b1_n699 1 221184
def b1_n724 : Box := setCoordL b1_n722 6 221184
def b1_n725 : Box := setCoordR b1_n722 6 221184
def b1_n726 : Box := setCoordL b1_n725 6 552960
def b1_n727 : Box := setCoordR b1_n725 6 552960
def b1_n728 : Box := setCoordL b1_n723 6 663552
def b1_n729 : Box := setCoordR b1_n723 6 663552
def b1_n730 : Box := setCoordL b1_n728 1 718848
def b1_n731 : Box := setCoordR b1_n728 1 718848
def b1_n732 : Box := setCoordL b1_n730 6 497664
def b1_n733 : Box := setCoordR b1_n730 6 497664
def b1_n734 : Box := setCoordL b1_n732 9 147732
def b1_n735 : Box := setCoordR b1_n732 9 147732
def b1_n736 : Box := setCoordL b1_n735 1 345600
def b1_n737 : Box := setCoordR b1_n735 1 345600
def b1_n738 : Box := setCoordL b1_n737 6 248832
def b1_n739 : Box := setCoordR b1_n737 6 248832
def b1_n740 : Box := setCoordL b1_n675 9 (-403392)
def b1_n741 : Box := setCoordR b1_n675 9 (-403392)
def b1_n742 : Box := setCoordL b1_n740 4 105072
def b1_n743 : Box := setCoordR b1_n740 4 105072
def b1_n744 : Box := setCoordL b1_n742 1 442368
def b1_n745 : Box := setCoordR b1_n742 1 442368
def b1_n746 : Box := setCoordL b1_n743 4 813660
def b1_n747 : Box := setCoordR b1_n743 4 813660
def b1_n748 : Box := setCoordL b1_n746 1 221184
def b1_n749 : Box := setCoordR b1_n746 1 221184
def b1_n750 : Box := setCoordL b1_n748 6 221184
def b1_n751 : Box := setCoordR b1_n748 6 221184
def b1_n752 : Box := setCoordL b1_n751 6 552960
def b1_n753 : Box := setCoordR b1_n751 6 552960
def b1_n754 : Box := setCoordL b1_n749 6 663552
def b1_n755 : Box := setCoordR b1_n749 6 663552
def b1_n756 : Box := setCoordL b1_n754 1 718848
def b1_n757 : Box := setCoordR b1_n754 1 718848
def b1_n758 : Box := setCoordL b1_n756 6 497664
def b1_n759 : Box := setCoordR b1_n756 6 497664
def b1_n760 : Box := setCoordL b1_n758 4 282219
def b1_n761 : Box := setCoordR b1_n758 4 282219
def b1_n762 : Box := setCoordL b1_n761 1 345600
def b1_n763 : Box := setCoordR b1_n761 1 345600
def b1_n764 : Box := setCoordL b1_n763 6 248832
def b1_n765 : Box := setCoordR b1_n763 6 248832
def b1_n766 : Box := setCoordL b1_n741 4 105072
def b1_n767 : Box := setCoordR b1_n741 4 105072
def b1_n768 : Box := setCoordL b1_n766 5 6545920
def b1_n769 : Box := setCoordR b1_n766 5 6545920
def b1_n770 : Box := setCoordL b1_n769 9 541392
def b1_n771 : Box := setCoordR b1_n769 9 541392
def b1_n772 : Box := setCoordL b1_n770 0 796917
def b1_n773 : Box := setCoordR b1_n770 0 796917
def b1_n774 : Box := setCoordL b1_n772 7 817272
def b1_n775 : Box := setCoordR b1_n772 7 817272
def b1_n776 : Box := setCoordL b1_n774 1 663552
def b1_n777 : Box := setCoordR b1_n774 1 663552
def b1_n778 : Box := setCoordL b1_n776 6 663552
def b1_n779 : Box := setCoordR b1_n776 6 663552
def b1_n780 : Box := setCoordL b1_n778 3 331776
def b1_n781 : Box := setCoordR b1_n778 3 331776
def b1_n782 : Box := setCoordL b1_n780 8 331776
def b1_n783 : Box := setCoordR b1_n780 8 331776
def b1_n784 : Box := setCoordL b1_n782 0 765459
def b1_n785 : Box := setCoordR b1_n782 0 765459
def b1_n786 : Box := setCoordL b1_n784 1 497664
def b1_n787 : Box := setCoordR b1_n784 1 497664
def b1_n788 : Box := setCoordL b1_n786 6 165888
def b1_n789 : Box := setCoordR b1_n786 6 165888
def b1_n790 : Box := setCoordL b1_n789 1 248832
def b1_n791 : Box := setCoordR b1_n789 1 248832
def b1_n792 : Box := setCoordL b1_n767 4 813660
def b1_n793 : Box := setCoordR b1_n767 4 813660
def b1_n794 : Box := setCoordL b1_n792 9 (-88464)
def b1_n795 : Box := setCoordR b1_n792 9 (-88464)
def b1_n796 : Box := setCoordL b1_n794 4 636513
def b1_n797 : Box := setCoordR b1_n794 4 636513
def b1_n798 : Box := setCoordL b1_n796 5 6545920
def b1_n799 : Box := setCoordR b1_n796 5 6545920
def b1_n800 : Box := setCoordL b1_n799 0 796917
def b1_n801 : Box := setCoordR b1_n799 0 796917
def b1_n802 : Box := setCoordL b1_n800 7 817272
def b1_n803 : Box := setCoordR b1_n800 7 817272
def b1_n804 : Box := setCoordL b1_n802 1 663552
def b1_n805 : Box := setCoordR b1_n802 1 663552
def b1_n806 : Box := setCoordL b1_n804 6 663552
def b1_n807 : Box := setCoordR b1_n804 6 663552
def b1_n808 : Box := setCoordL b1_n806 3 331776
def b1_n809 : Box := setCoordR b1_n806 3 331776
def b1_n810 : Box := setCoordL b1_n808 8 331776
def b1_n811 : Box := setCoordR b1_n808 8 331776
def b1_n812 : Box := setCoordL b1_n810 1 165888
def b1_n813 : Box := setCoordR b1_n810 1 165888
def b1_n814 : Box := setCoordL b1_n812 6 165888
def b1_n815 : Box := setCoordR b1_n812 6 165888
def b1_n816 : Box := setCoordL b1_n813 6 165888
def b1_n817 : Box := setCoordR b1_n813 6 165888
def b1_n818 : Box := setCoordL b1_n817 1 414720
def b1_n819 : Box := setCoordR b1_n817 1 414720
def b1_n820 : Box := setCoordL b1_n795 1 221184
def b1_n821 : Box := setCoordR b1_n795 1 221184
def b1_n822 : Box := setCoordL b1_n820 6 221184
def b1_n823 : Box := setCoordR b1_n820 6 221184
def b1_n824 : Box := setCoordL b1_n823 6 552960
def b1_n825 : Box := setCoordR b1_n823 6 552960
def b1_n826 : Box := setCoordL b1_n821 6 663552
def b1_n827 : Box := setCoordR b1_n821 6 663552
def b1_n828 : Box := setCoordL b1_n826 1 718848
def b1_n829 : Box := setCoordR b1_n826 1 718848
def b1_n830 : Box := setCoordL b1_n828 6 497664
def b1_n831 : Box := setCoordR b1_n828 6 497664
def b1_n832 : Box := setCoordL b1_n830 4 636513
def b1_n833 : Box := setCoordR b1_n830 4 636513
def b1_n834 : Box := setCoordL b1_n832 1 345600
def b1_n835 : Box := setCoordR b1_n832 1 345600
def b1_n836 : Box := setCoordL b1_n835 6 248832
def b1_n837 : Box := setCoordR b1_n835 6 248832
def b1_n838 : Box := setCoordL b1_n621 5 9656320
def b1_n839 : Box := setCoordR b1_n621 5 9656320
def b1_n840 : Box := setCoordL b1_n838 2 688128
def b1_n841 : Box := setCoordR b1_n838 2 688128
def b1_n842 : Box := setCoordL b1_n841 4 (-69888)
def b1_n843 : Box := setCoordR b1_n841 4 (-69888)
def b1_n844 : Box := setCoordL b1_n842 9 (-263424)
def b1_n845 : Box := setCoordR b1_n842 9 (-263424)
def b1_n846 : Box := setCoordL b1_n844 3 589824
def b1_n847 : Box := setCoordR b1_n844 3 589824
def b1_n848 : Box := setCoordL b1_n846 8 393216
def b1_n849 : Box := setCoordR b1_n846 8 393216
def b1_n850 : Box := setCoordL b1_n848 10 7546880
def b1_n851 : Box := setCoordR b1_n848 10 7546880
def b1_n852 : Box := setCoordL b1_n850 1 1179648
def b1_n853 : Box := setCoordR b1_n850 1 1179648
def b1_n854 : Box := setCoordL b1_n852 6 1179648
def b1_n855 : Box := setCoordR b1_n852 6 1179648
def b1_n856 : Box := setCoordL b1_n854 5 7790080
def b1_n857 : Box := setCoordR b1_n854 5 7790080
def b1_n858 : Box := setCoordL b1_n856 0 1006633
def b1_n859 : Box := setCoordR b1_n856 0 1006633
def b1_n860 : Box := setCoordL b1_n858 3 294912
def b1_n861 : Box := setCoordR b1_n858 3 294912
def b1_n862 : Box := setCoordL b1_n860 10 6924800
def b1_n863 : Box := setCoordR b1_n860 10 6924800
def b1_n864 : Box := setCoordL b1_n863 7 1087488
def b1_n865 : Box := setCoordR b1_n863 7 1087488
def b1_n866 : Box := setCoordL b1_n864 8 196608
def b1_n867 : Box := setCoordR b1_n864 8 196608
def b1_n868 : Box := setCoordL b1_n866 0 754974
def b1_n869 : Box := setCoordR b1_n866 0 754974
def b1_n870 : Box := setCoordL b1_n869 1 884736
def b1_n871 : Box := setCoordR b1_n869 1 884736
def b1_n872 : Box := setCoordL b1_n870 6 884736
def b1_n873 : Box := setCoordR b1_n870 6 884736
def b1_n874 : Box := setCoordL b1_n872 6 663552
def b1_n875 : Box := setCoordR b1_n872 6 663552
def b1_n876 : Box := setCoordL b1_n874 1 663552
def b1_n877 : Box := setCoordR b1_n874 1 663552
def b1_n878 : Box := setCoordL b1_n876 4 (-209856)
def b1_n879 : Box := setCoordR b1_n876 4 (-209856)
def b1_n880 : Box := setCoordL b1_n878 9 (-683328)
def b1_n881 : Box := setCoordR b1_n878 9 (-683328)
def b1_n882 : Box := setCoordL b1_n881 2 909312
def b1_n883 : Box := setCoordR b1_n881 2 909312
def b1_n884 : Box := setCoordL b1_n882 1 497664
def b1_n885 : Box := setCoordR b1_n882 1 497664
def b1_n886 : Box := setCoordL b1_n884 6 165888
def b1_n887 : Box := setCoordR b1_n884 6 165888
def b1_n888 : Box := setCoordL b1_n887 1 248832
def b1_n889 : Box := setCoordR b1_n887 1 248832
def b1_n890 : Box := setCoordL b1_n851 7 838656
def b1_n891 : Box := setCoordR b1_n851 7 838656
def b1_n892 : Box := setCoordL b1_n891 8 294912
def b1_n893 : Box := setCoordR b1_n891 8 294912
def b1_n894 : Box := setCoordL b1_n892 0 838860
def b1_n895 : Box := setCoordR b1_n892 0 838860
def b1_n896 : Box := setCoordL b1_n895 3 442368
def b1_n897 : Box := setCoordR b1_n895 3 442368
def b1_n898 : Box := setCoordL b1_n896 7 1398528
def b1_n899 : Box := setCoordR b1_n896 7 1398528
def b1_n900 : Box := setCoordL b1_n898 3 331776
def b1_n901 : Box := setCoordR b1_n898 3 331776
def b1_n902 : Box := setCoordL b1_n900 1 393216
def b1_n903 : Box := setCoordR b1_n900 1 393216
def b1_n904 : Box := setCoordL b1_n902 3 248832
def b1_n905 : Box := setCoordR b1_n902 3 248832
def b1_n906 : Box := setCoordL b1_n904 6 393216
def b1_n907 : Box := setCoordR b1_n904 6 393216
def b1_n908 : Box := setCoordL b1_n906 0 1216348
def b1_n909 : Box := setCoordR b1_n906 0 1216348
def b1_n910 : Box := setCoordL b1_n908 5 9034240
def b1_n911 : Box := setCoordR b1_n908 5 9034240
def b1_n912 : Box := setCoordL b1_n910 10 9413120
def b1_n913 : Box := setCoordR b1_n910 10 9413120
def b1_n914 : Box := setCoordL b1_n912 0 933232
def b1_n915 : Box := setCoordR b1_n912 0 933232
def b1_n916 : Box := setCoordL b1_n915 5 7634560
def b1_n917 : Box := setCoordR b1_n915 5 7634560
def b1_n918 : Box := setCoordL b1_n917 0 1074790
def b1_n919 : Box := setCoordR b1_n917 0 1074790
def b1_n920 : Box := setCoordL b1_n907 0 1216348
def b1_n921 : Box := setCoordR b1_n907 0 1216348
def b1_n922 : Box := setCoordL b1_n920 5 9034240
def b1_n923 : Box := setCoordR b1_n920 5 9034240
def b1_n924 : Box := setCoordL b1_n922 10 9413120
def b1_n925 : Box := setCoordR b1_n922 10 9413120
def b1_n926 : Box := setCoordL b1_n924 6 1277952
def b1_n927 : Box := setCoordR b1_n924 6 1277952
def b1_n928 : Box := setCoordL b1_n926 2 1351680
def b1_n929 : Box := setCoordR b1_n926 2 1351680
def b1_n930 : Box := setCoordL b1_n928 8 221184
def b1_n931 : Box := setCoordR b1_n928 8 221184
def b1_n932 : Box := setCoordL b1_n930 3 186624
def b1_n933 : Box := setCoordR b1_n930 3 186624
def b1_n934 : Box := setCoordL b1_n932 0 933232
def b1_n935 : Box := setCoordR b1_n932 0 933232
def b1_n936 : Box := setCoordL b1_n935 5 7634560
def b1_n937 : Box := setCoordR b1_n935 5 7634560
def b1_n938 : Box := setCoordL b1_n937 9 (-683328)
def b1_n939 : Box := setCoordR b1_n937 9 (-683328)
def b1_n940 : Box := setCoordL b1_n939 4 (-209856)
def b1_n941 : Box := setCoordR b1_n939 4 (-209856)
def b1_n942 : Box := setCoordL b1_n940 0 1004011
def b1_n943 : Box := setCoordR b1_n940 0 1004011
def b1_n944 : Box := setCoordL b1_n943 0 1110179
def b1_n945 : Box := setCoordR b1_n943 0 1110179
def b1_n946 : Box := setCoordL b1_n903 6 393216
def b1_n947 : Box := setCoordR b1_n903 6 393216
def b1_n948 : Box := setCoordL b1_n946 8 221184
def b1_n949 : Box := setCoordR b1_n946 8 221184
def b1_n950 : Box := setCoordL b1_n948 0 1216348
def b1_n951 : Box := setCoordR b1_n948 0 1216348
def b1_n952 : Box := setCoordL b1_n950 5 9034240
def b1_n953 : Box := setCoordR b1_n950 5 9034240
def b1_n954 : Box := setCoordL b1_n952 10 9413120
def b1_n955 : Box := setCoordR b1_n952 10 9413120
def b1_n956 : Box := setCoordL b1_n954 1 1277952
def b1_n957 : Box := setCoordR b1_n954 1 1277952
def b1_n958 : Box := setCoordL b1_n956 2 1351680
def b1_n959 : Box := setCoordR b1_n956 2 1351680
def b1_n960 : Box := setCoordL b1_n958 3 248832
def b1_n961 : Box := setCoordR b1_n958 3 248832
def b1_n962 : Box := setCoordL b1_n960 7 1258560
def b1_n963 : Box := setCoordR b1_n960 7 1258560
def b1_n964 : Box := setCoordL b1_n962 0 1121976
def b1_n965 : Box := setCoordR b1_n962 0 1121976
def b1_n966 : Box := setCoordL b1_n964 10 8946560
def b1_n967 : Box := setCoordR b1_n964 10 8946560
def b1_n968 : Box := setCoordL b1_n966 1 1056768
def b1_n969 : Box := setCoordR b1_n966 1 1056768
def b1_n970 : Box := setCoordL b1_n968 0 909639
def b1_n971 : Box := setCoordR b1_n968 0 909639
def b1_n972 : Box := setCoordL b1_n971 0 1015807
def b1_n973 : Box := setCoordR b1_n971 0 1015807
def b1_n974 : Box := setCoordL b1_n947 3 248832
def b1_n975 : Box := setCoordR b1_n947 3 248832
def b1_n976 : Box := setCoordL b1_n974 5 7790080
def b1_n977 : Box := setCoordR b1_n974 5 7790080
def b1_n978 : Box := setCoordL b1_n976 0 964689
def b1_n979 : Box := setCoordR b1_n976 0 964689
def b1_n980 : Box := setCoordL b1_n977 2 909312
def b1_n981 : Box := setCoordR b1_n977 2 909312
def b1_n982 : Box := setCoordL b1_n981 8 221184
def b1_n983 : Box := setCoordR b1_n981 8 221184
def b1_n984 : Box := setCoordL b1_n982 2 1406976
def b1_n985 : Box := setCoordR b1_n982 2 1406976
def b1_n986 : Box := setCoordL b1_n984 0 964689
def b1_n987 : Box := setCoordR b1_n984 0 964689
def b1_n988 : Box := setCoordL b1_n987 0 1059061
def b1_n989 : Box := setCoordR b1_n987 0 1059061
def b1_n990 : Box := setCoordL b1_n989 10 8168960
def b1_n991 : Box := setCoordR b1_n989 10 8168960
def b1_n992 : Box := setCoordL b1_n991 1 1277952
def b1_n993 : Box := setCoordR b1_n991 1 1277952
def b1_n994 : Box := setCoordL b1_n992 6 1277952
def b1_n995 : Box := setCoordR b1_n992 6 1277952
def b1_n996 : Box := setCoordL b1_n994 10 9568640
def b1_n997 : Box := setCoordR b1_n994 10 9568640
def b1_n998 : Box := setCoordL b1_n996 3 186624
def b1_n999 : Box := setCoordR b1_n996 3 186624
def b1_n1000 : Box := setCoordL b1_n998 7 978624
def b1_n1001 : Box := setCoordR b1_n998 7 978624
def b1_n1002 : Box := setCoordL b1_n1001 2 1033728
def b1_n1003 : Box := setCoordR b1_n1001 2 1033728
def b1_n1004 : Box := setCoordL b1_n1003 1 1056768
def b1_n1005 : Box := setCoordR b1_n1003 1 1056768
def b1_n1006 : Box := setCoordL b1_n1004 5 8256640
def b1_n1007 : Box := setCoordR b1_n1004 5 8256640
def b1_n1008 : Box := setCoordL b1_n1007 6 1056768
def b1_n1009 : Box := setCoordR b1_n1007 6 1056768
def b1_n1010 : Box := setCoordL b1_n1008 0 1200619
def b1_n1011 : Box := setCoordR b1_n1008 0 1200619
def b1_n1012 : Box := setCoordL b1_n845 10 7546880
def b1_n1013 : Box := setCoordR b1_n845 10 7546880
def b1_n1014 : Box := setCoordL b1_n1012 1 1179648
def b1_n1015 : Box := setCoordR b1_n1012 1 1179648
def b1_n1016 : Box := setCoordL b1_n1014 6 1179648
def b1_n1017 : Box := setCoordR b1_n1014 6 1179648
def b1_n1018 : Box := setCoordL b1_n1016 9 996288
def b1_n1019 : Box := setCoordR b1_n1016 9 996288
def b1_n1020 : Box := setCoordL b1_n1018 5 8412160
def b1_n1021 : Box := setCoordR b1_n1018 5 8412160
def b1_n1022 : Box := setCoordL b1_n1020 3 589824
def b1_n1023 : Box := setCoordR b1_n1020 3 589824
def b1_n1024 : Box := setCoordL b1_n1022 8 589824
def b1_n1025 : Box := setCoordR b1_n1022 8 589824
def b1_n1026 : Box := setCoordL b1_n1024 0 1006633
def b1_n1027 : Box := setCoordR b1_n1024 0 1006633
def b1_n1028 : Box := setCoordL b1_n1026 5 7790080
def b1_n1029 : Box := setCoordR b1_n1026 5 7790080
def b1_n1030 : Box := setCoordL b1_n1028 10 6924800
def b1_n1031 : Box := setCoordR b1_n1028 10 6924800
def b1_n1032 : Box := setCoordL b1_n1031 7 1087488
def b1_n1033 : Box := setCoordR b1_n1031 7 1087488
def b1_n1034 : Box := setCoordL b1_n1032 0 754974
def b1_n1035 : Box := setCoordR b1_n1032 0 754974
def b1_n1036 : Box := setCoordL b1_n1035 1 884736
def b1_n1037 : Box := setCoordR b1_n1035 1 884736
def b1_n1038 : Box := setCoordL b1_n1036 6 884736
def b1_n1039 : Box := setCoordR b1_n1036 6 884736
def b1_n1040 : Box := setCoordL b1_n1038 3 442368
def b1_n1041 : Box := setCoordR b1_n1038 3 442368
def b1_n1042 : Box := setCoordL b1_n1040 8 442368
def b1_n1043 : Box := setCoordR b1_n1040 8 442368
def b1_n1044 : Box := setCoordL b1_n1042 2 1130496
def b1_n1045 : Box := setCoordR b1_n1042 2 1130496
def b1_n1046 : Box := setCoordL b1_n1044 0 880803
def b1_n1047 : Box := setCoordR b1_n1044 0 880803
def b1_n1048 : Box := setCoordL b1_n1046 1 663552
def b1_n1049 : Box := setCoordR b1_n1046 1 663552
def b1_n1050 : Box := setCoordL b1_n1048 6 221184
def b1_n1051 : Box := setCoordR b1_n1048 6 221184
def b1_n1052 : Box := setCoordL b1_n1051 9 681360
def b1_n1053 : Box := setCoordR b1_n1051 9 681360
def b1_n1054 : Box := setCoordL b1_n1052 6 552960
def b1_n1055 : Box := setCoordR b1_n1052 6 552960
def b1_n1056 : Box := setCoordL b1_n1013 7 838656
def b1_n1057 : Box := setCoordR b1_n1013 7 838656
def b1_n1058 : Box := setCoordL b1_n1057 1 393216
def b1_n1059 : Box := setCoordR b1_n1057 1 393216
def b1_n1060 : Box := setCoordL b1_n1058 9 996288
def b1_n1061 : Box := setCoordR b1_n1058 9 996288
def b1_n1062 : Box := setCoordL b1_n1060 3 393216
def b1_n1063 : Box := setCoordR b1_n1060 3 393216
def b1_n1064 : Box := setCoordL b1_n1062 3 294912
def b1_n1065 : Box := setCoordR b1_n1062 3 294912
def b1_n1066 : Box := setCoordL b1_n1064 3 221184
def b1_n1067 : Box := setCoordR b1_n1064 3 221184
def b1_n1068 : Box := setCoordL b1_n1066 0 838860
def b1_n1069 : Box := setCoordR b1_n1066 0 838860
def b1_n1070 : Box := setCoordL b1_n1069 6 393216
def b1_n1071 : Box := setCoordR b1_n1069 6 393216
def b1_n1072 : Box := setCoordL b1_n1070 8 393216
def b1_n1073 : Box := setCoordR b1_n1070 8 393216
def b1_n1074 : Box := setCoordL b1_n1072 0 1216348
def b1_n1075 : Box := setCoordR b1_n1072 0 1216348
def b1_n1076 : Box := setCoordL b1_n1074 5 9034240
def b1_n1077 : Box := setCoordR b1_n1074 5 9034240
def b1_n1078 : Box := setCoordL b1_n1076 10 9413120
def b1_n1079 : Box := setCoordR b1_n1076 10 9413120
def b1_n1080 : Box := setCoordL b1_n1078 0 933232
def b1_n1081 : Box := setCoordR b1_n1078 0 933232
def b1_n1082 : Box := setCoordL b1_n1081 5 7634560
def b1_n1083 : Box := setCoordR b1_n1081 5 7634560
def b1_n1084 : Box := setCoordL b1_n1083 0 1074790
def b1_n1085 : Box := setCoordR b1_n1083 0 1074790
def b1_n1086 : Box := setCoordL b1_n1071 5 7790080
def b1_n1087 : Box := setCoordR b1_n1071 5 7790080
def b1_n1088 : Box := setCoordL b1_n1086 10 8168960
def b1_n1089 : Box := setCoordR b1_n1086 10 8168960
def b1_n1090 : Box := setCoordL b1_n1088 0 964689
def b1_n1091 : Box := setCoordR b1_n1088 0 964689
def b1_n1092 : Box := setCoordL b1_n1087 2 909312
def b1_n1093 : Box := setCoordR b1_n1087 2 909312
def b1_n1094 : Box := setCoordL b1_n1093 2 1406976
def b1_n1095 : Box := setCoordR b1_n1093 2 1406976
def b1_n1096 : Box := setCoordL b1_n1094 0 964689
def b1_n1097 : Box := setCoordR b1_n1094 0 964689
def b1_n1098 : Box := setCoordL b1_n1097 0 1059061
def b1_n1099 : Box := setCoordR b1_n1097 0 1059061
def b1_n1100 : Box := setCoordL b1_n1099 10 8168960
def b1_n1101 : Box := setCoordR b1_n1099 10 8168960
def b1_n1102 : Box := setCoordL b1_n1101 7 1025280
def b1_n1103 : Box := setCoordR b1_n1101 7 1025280
def b1_n1104 : Box := setCoordL b1_n1103 6 1277952
def b1_n1105 : Box := setCoordR b1_n1103 6 1277952
def b1_n1106 : Box := setCoordL b1_n1104 0 1271398
def b1_n1107 : Box := setCoordR b1_n1104 0 1271398
def b1_n1108 : Box := setCoordL b1_n1106 5 9189760
def b1_n1109 : Box := setCoordR b1_n1106 5 9189760
def b1_n1110 : Box := setCoordL b1_n1108 10 9568640
def b1_n1111 : Box := setCoordR b1_n1108 10 9568640
def b1_n1112 : Box := setCoordL b1_n1110 0 1165229
def b1_n1113 : Box := setCoordR b1_n1110 0 1165229
def b1_n1114 : Box := setCoordL b1_n1059 0 838860
def b1_n1115 : Box := setCoordR b1_n1059 0 838860
def b1_n1116 : Box := setCoordL b1_n1115 6 393216
def b1_n1117 : Box := setCoordR b1_n1115 6 393216
def b1_n1118 : Box := setCoordL b1_n1116 8 393216
def b1_n1119 : Box := setCoordR b1_n1116 8 393216
def b1_n1120 : Box := setCoordL b1_n1118 8 294912
def b1_n1121 : Box := setCoordR b1_n1118 8 294912
def b1_n1122 : Box := setCoordL b1_n1120 8 221184
def b1_n1123 : Box := setCoordR b1_n1120 8 221184
def b1_n1124 : Box := setCoordL b1_n1122 9 996288
def b1_n1125 : Box := setCoordR b1_n1122 9 996288
def b1_n1126 : Box := setCoordL b1_n1124 7 1398528
def b1_n1127 : Box := setCoordR b1_n1124 7 1398528
def b1_n1128 : Box := setCoordL b1_n1126 0 1216348
def b1_n1129 : Box := setCoordR b1_n1126 0 1216348
def b1_n1130 : Box := setCoordL b1_n1128 5 9034240
def b1_n1131 : Box := setCoordR b1_n1128 5 9034240
def b1_n1132 : Box := setCoordL b1_n1130 10 9413120
def b1_n1133 : Box := setCoordR b1_n1130 10 9413120
def b1_n1134 : Box := setCoordL b1_n1132 1 1277952
def b1_n1135 : Box := setCoordR b1_n1132 1 1277952
def b1_n1136 : Box := setCoordL b1_n1134 3 589824
def b1_n1137 : Box := setCoordR b1_n1134 3 589824
def b1_n1138 : Box := setCoordL b1_n1136 2 1351680
def b1_n1139 : Box := setCoordR b1_n1136 2 1351680
def b1_n1140 : Box := setCoordL b1_n1138 0 933232
def b1_n1141 : Box := setCoordR b1_n1138 0 933232
def b1_n1142 : Box := setCoordL b1_n1141 5 7634560
def b1_n1143 : Box := setCoordR b1_n1141 5 7634560
def b1_n1144 : Box := setCoordL b1_n1143 0 1145569
def b1_n1145 : Box := setCoordR b1_n1143 0 1145569
def b1_n1146 : Box := setCoordL b1_n1144 0 1039400
def b1_n1147 : Box := setCoordR b1_n1144 0 1039400
def b1_n1148 : Box := setCoordL b1_n1117 9 156480
def b1_n1149 : Box := setCoordR b1_n1117 9 156480
def b1_n1150 : Box := setCoordL b1_n1148 7 1398528
def b1_n1151 : Box := setCoordR b1_n1148 7 1398528
def b1_n1152 : Box := setCoordL b1_n1150 5 7790080
def b1_n1153 : Box := setCoordR b1_n1150 5 7790080
def b1_n1154 : Box := setCoordL b1_n1152 0 964689
def b1_n1155 : Box := setCoordR b1_n1152 0 964689
def b1_n1156 : Box := setCoordL b1_n1153 2 909312
def b1_n1157 : Box := setCoordR b1_n1153 2 909312
def b1_n1158 : Box := setCoordL b1_n1157 2 1406976
def b1_n1159 : Box := setCoordR b1_n1157 2 1406976
def b1_n1160 : Box := setCoordL b1_n1158 0 964689
def b1_n1161 : Box := setCoordR b1_n1158 0 964689
def b1_n1162 : Box := setCoordL b1_n1161 8 589824
def b1_n1163 : Box := setCoordR b1_n1161 8 589824
def b1_n1164 : Box := setCoordL b1_n1162 0 1059061
def b1_n1165 : Box := setCoordR b1_n1162 0 1059061
def b1_n1166 : Box := setCoordL b1_n1165 10 8168960
def b1_n1167 : Box := setCoordR b1_n1165 10 8168960
def b1_n1168 : Box := setCoordL b1_n1167 1 1277952
def b1_n1169 : Box := setCoordR b1_n1167 1 1277952
def b1_n1170 : Box := setCoordL b1_n1168 6 1277952
def b1_n1171 : Box := setCoordR b1_n1168 6 1277952
def b1_n1172 : Box := setCoordL b1_n1170 10 9568640
def b1_n1173 : Box := setCoordR b1_n1170 10 9568640
def b1_n1174 : Box := setCoordL b1_n1172 3 589824
def b1_n1175 : Box := setCoordR b1_n1172 3 589824
def b1_n1176 : Box := setCoordL b1_n1174 8 442368
def b1_n1177 : Box := setCoordR b1_n1174 8 442368
def b1_n1178 : Box := setCoordL b1_n1176 5 8256640
def b1_n1179 : Box := setCoordR b1_n1176 5 8256640
def b1_n1180 : Box := setCoordL b1_n1179 1 1056768
def b1_n1181 : Box := setCoordR b1_n1179 1 1056768
def b1_n1182 : Box := setCoordL b1_n1180 6 1056768
def b1_n1183 : Box := setCoordR b1_n1180 6 1056768
def b1_n1184 : Box := setCoordL b1_n1182 0 1200619
def b1_n1185 : Box := setCoordR b1_n1182 0 1200619
def b1_n1186 : Box := setCoordL b1_n1149 9 1101264
def b1_n1187 : Box := setCoordR b1_n1149 9 1101264
def b1_n1188 : Box := setCoordL b1_n1186 5 7790080
def b1_n1189 : Box := setCoordR b1_n1186 5 7790080
def b1_n1190 : Box := setCoordL b1_n1188 10 8168960
def b1_n1191 : Box := setCoordR b1_n1188 10 8168960
def b1_n1192 : Box := setCoordL b1_n1190 0 1090519
def b1_n1193 : Box := setCoordR b1_n1190 0 1090519
def b1_n1194 : Box := setCoordL b1_n1189 2 909312
def b1_n1195 : Box := setCoordR b1_n1189 2 909312
def b1_n1196 : Box := setCoordL b1_n1195 2 1406976
def b1_n1197 : Box := setCoordR b1_n1195 2 1406976
def b1_n1198 : Box := setCoordL b1_n1196 0 964689
def b1_n1199 : Box := setCoordR b1_n1196 0 964689
def b1_n1200 : Box := setCoordL b1_n1199 0 1059061
def b1_n1201 : Box := setCoordR b1_n1199 0 1059061
def b1_n1202 : Box := setCoordL b1_n1201 10 8168960
def b1_n1203 : Box := setCoordR b1_n1201 10 8168960
def b1_n1204 : Box := setCoordL b1_n1203 1 1277952
def b1_n1205 : Box := setCoordR b1_n1203 1 1277952
def b1_n1206 : Box := setCoordL b1_n1204 7 1025280
def b1_n1207 : Box := setCoordR b1_n1204 7 1025280
def b1_n1208 : Box := setCoordL b1_n1207 10 9568640
def b1_n1209 : Box := setCoordR b1_n1207 10 9568640
def b1_n1210 : Box := setCoordL b1_n1208 6 1277952
def b1_n1211 : Box := setCoordR b1_n1208 6 1277952
def b1_n1212 : Box := setCoordL b1_n1210 3 589824
def b1_n1213 : Box := setCoordR b1_n1210 3 589824
def b1_n1214 : Box := setCoordL b1_n1212 8 589824
def b1_n1215 : Box := setCoordR b1_n1212 8 589824
def b1_n1216 : Box := setCoordL b1_n1214 7 1445184
def b1_n1217 : Box := setCoordR b1_n1214 7 1445184
def b1_n1218 : Box := setCoordL b1_n1216 0 1129840
def b1_n1219 : Box := setCoordR b1_n1216 0 1129840
def b1_n1220 : Box := setCoordL b1_n1219 5 8256640
def b1_n1221 : Box := setCoordR b1_n1219 5 8256640
def b1_n1222 : Box := setCoordL b1_n1221 1 614400
def b1_n1223 : Box := setCoordR b1_n1221 1 614400
def b1_n1224 : Box := setCoordL b1_n1223 6 614400
def b1_n1225 : Box := setCoordR b1_n1223 6 614400
def b1_n1226 : Box := setCoordL b1_n843 9 (-263424)
def b1_n1227 : Box := setCoordR b1_n843 9 (-263424)
def b1_n1228 : Box := setCoordL b1_n1226 10 7546880
def b1_n1229 : Box := setCoordR b1_n1226 10 7546880
def b1_n1230 : Box := setCoordL b1_n1228 1 1179648
def b1_n1231 : Box := setCoordR b1_n1228 1 1179648
def b1_n1232 : Box := setCoordL b1_n1230 6 1179648
def b1_n1233 : Box := setCoordR b1_n1230 6 1179648
def b1_n1234 : Box := setCoordL b1_n1232 4 1189824
def b1_n1235 : Box := setCoordR b1_n1232 4 1189824
def b1_n1236 : Box := setCoordL b1_n1234 5 8412160
def b1_n1237 : Box := setCoordR b1_n1234 5 8412160
def b1_n1238 : Box := setCoordL b1_n1236 3 589824
def b1_n1239 : Box := setCoordR b1_n1236 3 589824
def b1_n1240 : Box := setCoordL b1_n1238 8 589824
def b1_n1241 : Box := setCoordR b1_n1238 8 589824
def b1_n1242 : Box := setCoordL b1_n1240 0 1006633
def b1_n1243 : Box := setCoordR b1_n1240 0 1006633
def b1_n1244 : Box := setCoordL b1_n1242 5 8101120
def b1_n1245 : Box := setCoordR b1_n1242 5 8101120
def b1_n1246 : Box := setCoordL b1_n1244 5 7867840
def b1_n1247 : Box := setCoordR b1_n1244 5 7867840
def b1_n1248 : Box := setCoordL b1_n1246 7 1087488
def b1_n1249 : Box := setCoordR b1_n1246 7 1087488
def b1_n1250 : Box := setCoordL b1_n1248 0 754974
def b1_n1251 : Box := setCoordR b1_n1248 0 754974
def b1_n1252 : Box := setCoordL b1_n1251 6 884736
def b1_n1253 : Box := setCoordR b1_n1251 6 884736
def b1_n1254 : Box := setCoordL b1_n1252 1 884736
def b1_n1255 : Box := setCoordR b1_n1252 1 884736
def b1_n1256 : Box := setCoordL b1_n1254 3 442368
def b1_n1257 : Box := setCoordR b1_n1254 3 442368
def b1_n1258 : Box := setCoordL b1_n1256 8 442368
def b1_n1259 : Box := setCoordR b1_n1256 8 442368
def b1_n1260 : Box := setCoordL b1_n1258 10 6924800
def b1_n1261 : Box := setCoordR b1_n1258 10 6924800
def b1_n1262 : Box := setCoordL b1_n1261 2 1130496
def b1_n1263 : Box := setCoordR b1_n1261 2 1130496
def b1_n1264 : Box := setCoordL b1_n1262 0 880803
def b1_n1265 : Box := setCoordR b1_n1262 0 880803
def b1_n1266 : Box := setCoordL b1_n1264 4 874896
def b1_n1267 : Box := setCoordR b1_n1264 4 874896
def b1_n1268 : Box := setCoordL b1_n1266 1 663552
def b1_n1269 : Box := setCoordR b1_n1266 1 663552
def b1_n1270 : Box := setCoordL b1_n1268 6 221184
def b1_n1271 : Box := setCoordR b1_n1268 6 221184
def b1_n1272 : Box := setCoordL b1_n1271 4 166308
def b1_n1273 : Box := setCoordR b1_n1271 4 166308
def b1_n1274 : Box := setCoordL b1_n1273 1 165888
def b1_n1275 : Box := setCoordR b1_n1273 1 165888
def b1_n1276 : Box := setCoordL b1_n1275 6 387072
def b1_n1277 : Box := setCoordR b1_n1275 6 387072
def b1_n1278 : Box := setCoordL b1_n1229 7 838656
def b1_n1279 : Box := setCoordR b1_n1229 7 838656
def b1_n1280 : Box := setCoordL b1_n1279 1 393216
def b1_n1281 : Box := setCoordR b1_n1279 1 393216
def b1_n1282 : Box := setCoordL b1_n1280 3 393216
def b1_n1283 : Box := setCoordR b1_n1280 3 393216
def b1_n1284 : Box := setCoordL b1_n1282 3 294912
def b1_n1285 : Box := setCoordR b1_n1282 3 294912
def b1_n1286 : Box := setCoordL b1_n1284 3 221184
def b1_n1287 : Box := setCoordR b1_n1284 3 221184
def b1_n1288 : Box := setCoordL b1_n1286 0 838860
def b1_n1289 : Box := setCoordR b1_n1286 0 838860
def b1_n1290 : Box := setCoordL b1_n1289 6 393216
def b1_n1291 : Box := setCoordR b1_n1289 6 393216
def b1_n1292 : Box := setCoordL b1_n1290 4 1189824
def b1_n1293 : Box := setCoordR b1_n1290 4 1189824
def b1_n1294 : Box := setCoordL b1_n1292 8 393216
def b1_n1295 : Box := setCoordR b1_n1292 8 393216
def b1_n1296 : Box := setCoordL b1_n1294 0 1216348
def b1_n1297 : Box := setCoordR b1_n1294 0 1216348
def b1_n1298 : Box := setCoordL b1_n1296 5 9034240
def b1_n1299 : Box := setCoordR b1_n1296 5 9034240
def b1_n1300 : Box := setCoordL b1_n1298 10 9413120
def b1_n1301 : Box := setCoordR b1_n1298 10 9413120
def b1_n1302 : Box := setCoordL b1_n1300 0 933232
def b1_n1303 : Box := setCoordR b1_n1300 0 933232
def b1_n1304 : Box := setCoordL b1_n1303 5 7634560
def b1_n1305 : Box := setCoordR b1_n1303 5 7634560
def b1_n1306 : Box := setCoordL b1_n1305 0 1074790
def b1_n1307 : Box := setCoordR b1_n1305 0 1074790
def b1_n1308 : Box := setCoordL b1_n1291 4 350016
def b1_n1309 : Box := setCoordR b1_n1291 4 350016
def b1_n1310 : Box := setCoordL b1_n1308 8 589824
def b1_n1311 : Box := setCoordR b1_n1308 8 589824
def b1_n1312 : Box := setCoordL b1_n1310 8 442368
def b1_n1313 : Box := setCoordR b1_n1310 8 442368
def b1_n1314 : Box := setCoordL b1_n1312 9 (-683328)
def b1_n1315 : Box := setCoordR b1_n1312 9 (-683328)
def b1_n1316 : Box := setCoordL b1_n1315 4 35088
def b1_n1317 : Box := setCoordR b1_n1315 4 35088
def b1_n1318 : Box := setCoordL b1_n1317 9 (-578352)
def b1_n1319 : Box := setCoordR b1_n1317 9 (-578352)
def b1_n1320 : Box := setCoordL b1_n1319 9 (-499620)
def b1_n1321 : Box := setCoordR b1_n1319 9 (-499620)
def b1_n1322 : Box := setCoordL b1_n1321 9 (-440571)
def b1_n1323 : Box := setCoordR b1_n1321 9 (-440571)
def b1_n1324 : Box := setCoordL b1_n1323 7 1398528
def b1_n1325 : Box := setCoordR b1_n1323 7 1398528
def b1_n1326 : Box := setCoordL b1_n1324 8 331776
def b1_n1327 : Box := setCoordR b1_n1324 8 331776
def b1_n1328 : Box := setCoordL b1_n1326 9 (-396285)
def b1_n1329 : Box := setCoordR b1_n1326 9 (-396285)
def b1_n1330 : Box := setCoordL b1_n1329 0 1216348
def b1_n1331 : Box := setCoordR b1_n1329 0 1216348
def b1_n1332 : Box := setCoordL b1_n1330 5 9034240
def b1_n1333 : Box := setCoordR b1_n1330 5 9034240
def b1_n1334 : Box := setCoordL b1_n1332 10 9413120
def b1_n1335 : Box := setCoordR b1_n1332 10 9413120
def b1_n1336 : Box := setCoordL b1_n1334 6 1277952
def b1_n1337 : Box := setCoordR b1_n1334 6 1277952
def b1_n1338 : Box := setCoordL b1_n1336 2 1351680
def b1_n1339 : Box := setCoordR b1_n1336 2 1351680
def b1_n1340 : Box := setCoordL b1_n1338 7 1258560
def b1_n1341 : Box := setCoordR b1_n1338 7 1258560
def b1_n1342 : Box := setCoordL b1_n1340 0 1121976
def b1_n1343 : Box := setCoordR b1_n1340 0 1121976
def b1_n1344 : Box := setCoordL b1_n1342 10 8946560
def b1_n1345 : Box := setCoordR b1_n1342 10 8946560
def b1_n1346 : Box := setCoordL b1_n1344 0 1051197
def b1_n1347 : Box := setCoordR b1_n1344 0 1051197
def b1_n1348 : Box := setCoordL b1_n1346 5 8567680
def b1_n1349 : Box := setCoordR b1_n1346 5 8567680
def b1_n1350 : Box := setCoordL b1_n1348 6 1056768
def b1_n1351 : Box := setCoordR b1_n1348 6 1056768
def b1_n1352 : Box := setCoordL b1_n1350 0 945028
def b1_n1353 : Box := setCoordR b1_n1350 0 945028
def b1_n1354 : Box := setCoordL b1_n1309 4 1294800
def b1_n1355 : Box := setCoordR b1_n1309 4 1294800
def b1_n1356 : Box := setCoordL b1_n1354 8 589824
def b1_n1357 : Box := setCoordR b1_n1354 8 589824
def b1_n1358 : Box := setCoordL b1_n1356 8 442368
def b1_n1359 : Box := setCoordR b1_n1356 8 442368
def b1_n1360 : Box := setCoordL b1_n1358 7 1398528
def b1_n1361 : Box := setCoordR b1_n1358 7 1398528
def b1_n1362 : Box := setCoordL b1_n1360 0 1216348
def b1_n1363 : Box := setCoordR b1_n1360 0 1216348
def b1_n1364 : Box := setCoordL b1_n1362 5 9034240
def b1_n1365 : Box := setCoordR b1_n1362 5 9034240
def b1_n1366 : Box := setCoordL b1_n1364 10 9413120
def b1_n1367 : Box := setCoordR b1_n1364 10 9413120
def b1_n1368 : Box := setCoordL b1_n1366 6 1277952
def b1_n1369 : Box := setCoordR b1_n1366 6 1277952
def b1_n1370 : Box := setCoordL b1_n1368 2 1351680
def b1_n1371 : Box := setCoordR b1_n1368 2 1351680
def b1_n1372 : Box := setCoordL b1_n1370 0 933232
def b1_n1373 : Box := setCoordR b1_n1370 0 933232
def b1_n1374 : Box := setCoordL b1_n1373 5 7634560
def b1_n1375 : Box := setCoordR b1_n1373 5 7634560
def b1_n1376 : Box := setCoordL b1_n1375 0 1145569
def b1_n1377 : Box := setCoordR b1_n1375 0 1145569
def b1_n1378 : Box := setCoordL b1_n1376 10 8946560
def b1_n1379 : Box := setCoordR b1_n1376 10 8946560
def b1_n1380 : Box := setCoordL b1_n1378 0 1039400
def b1_n1381 : Box := setCoordR b1_n1378 0 1039400
def b1_n1382 : Box := setCoordL b1_n1281 4 1189824
def b1_n1383 : Box := setCoordR b1_n1281 4 1189824
def b1_n1384 : Box := setCoordL b1_n1382 0 838860
def b1_n1385 : Box := setCoordR b1_n1382 0 838860
def b1_n1386 : Box := setCoordL b1_n1385 6 393216
def b1_n1387 : Box := setCoordR b1_n1385 6 393216
def b1_n1388 : Box := setCoordL b1_n1386 8 393216
def b1_n1389 : Box := setCoordR b1_n1386 8 393216
def b1_n1390 : Box := setCoordL b1_n1388 8 294912
def b1_n1391 : Box := setCoordR b1_n1388 8 294912
def b1_n1392 : Box := setCoordL b1_n1390 8 221184
def b1_n1393 : Box := setCoordR b1_n1390 8 221184
def b1_n1394 : Box := setCoordL b1_n1392 7 1398528
def b1_n1395 : Box := setCoordR b1_n1392 7 1398528
def b1_n1396 : Box := setCoordL b1_n1394 0 1216348
def b1_n1397 : Box := setCoordR b1_n1394 0 1216348
def b1_n1398 : Box := setCoordL b1_n1396 5 9034240
def b1_n1399 : Box := setCoordR b1_n1396 5 9034240
def b1_n1400 : Box := setCoordL b1_n1398 10 9413120
def b1_n1401 : Box := setCoordR b1_n1398 10 9413120
def b1_n1402 : Box := setCoordL b1_n1400 1 1277952
def b1_n1403 : Box := setCoordR b1_n1400 1 1277952
def b1_n1404 : Box := setCoordL b1_n1402 3 589824
def b1_n1405 : Box := setCoordR b1_n1402 3 589824
def b1_n1406 : Box := setCoordL b1_n1404 2 1351680
def b1_n1407 : Box := setCoordR b1_n1404 2 1351680
def b1_n1408 : Box := setCoordL b1_n1406 0 933232
def b1_n1409 : Box := setCoordR b1_n1406 0 933232
def b1_n1410 : Box := setCoordL b1_n1409 5 7634560
def b1_n1411 : Box := setCoordR b1_n1409 5 7634560
def b1_n1412 : Box := setCoordL b1_n1411 0 1145569
def b1_n1413 : Box := setCoordR b1_n1411 0 1145569
def b1_n1414 : Box := setCoordL b1_n1412 0 1039400
def b1_n1415 : Box := setCoordR b1_n1412 0 1039400
def b1_n1416 : Box := setCoordL b1_n1387 5 7790080
def b1_n1417 : Box := setCoordR b1_n1387 5 7790080
def b1_n1418 : Box := setCoordL b1_n1416 10 8168960
def b1_n1419 : Box := setCoordR b1_n1416 10 8168960
def b1_n1420 : Box := setCoordL b1_n1418 0 1090519
def b1_n1421 : Box := setCoordR b1_n1418 0 1090519
def b1_n1422 : Box := setCoordL b1_n1417 2 909312
def b1_n1423 : Box := setCoordR b1_n1417 2 909312
def b1_n1424 : Box := setCoordL b1_n1423 2 1406976
def b1_n1425 : Box := setCoordR b1_n1423 2 1406976
def b1_n1426 : Box := setCoordL b1_n1424 0 964689
def b1_n1427 : Box := setCoordR b1_n1424 0 964689
def b1_n1428 : Box := setCoordL b1_n1427 0 1059061
def b1_n1429 : Box := setCoordR b1_n1427 0 1059061
def b1_n1430 : Box := setCoordL b1_n1429 10 8168960
def b1_n1431 : Box := setCoordR b1_n1429 10 8168960
def b1_n1432 : Box := setCoordL b1_n1431 1 1277952
def b1_n1433 : Box := setCoordR b1_n1431 1 1277952
def b1_n1434 : Box := setCoordL b1_n1432 7 1025280
def b1_n1435 : Box := setCoordR b1_n1432 7 1025280
def b1_n1436 : Box := setCoordL b1_n1435 10 9568640
def b1_n1437 : Box := setCoordR b1_n1435 10 9568640
def b1_n1438 : Box := setCoordL b1_n1436 6 1277952
def b1_n1439 : Box := setCoordR b1_n1436 6 1277952
def b1_n1440 : Box := setCoordL b1_n1438 3 589824
def b1_n1441 : Box := setCoordR b1_n1438 3 589824
def b1_n1442 : Box := setCoordL b1_n1440 8 589824
def b1_n1443 : Box := setCoordR b1_n1440 8 589824
def b1_n1444 : Box := setCoordL b1_n1442 7 1445184
def b1_n1445 : Box := setCoordR b1_n1442 7 1445184
def b1_n1446 : Box := setCoordL b1_n1444 0 1129840
def b1_n1447 : Box := setCoordR b1_n1444 0 1129840
def b1_n1448 : Box := setCoordL b1_n1447 5 8256640
def b1_n1449 : Box := setCoordR b1_n1447 5 8256640
def b1_n1450 : Box := setCoordL b1_n1449 1 614400
def b1_n1451 : Box := setCoordR b1_n1449 1 614400
def b1_n1452 : Box := setCoordL b1_n1451 6 614400
def b1_n1453 : Box := setCoordR b1_n1451 6 614400
def b1_n1454 : Box := setCoordL b1_n1227 10 7546880
def b1_n1455 : Box := setCoordR b1_n1227 10 7546880
def b1_n1456 : Box := setCoordL b1_n1454 1 1179648
def b1_n1457 : Box := setCoordR b1_n1454 1 1179648
def b1_n1458 : Box := setCoordL b1_n1456 6 1179648
def b1_n1459 : Box := setCoordR b1_n1456 6 1179648
def b1_n1460 : Box := setCoordL b1_n1458 4 1189824
def b1_n1461 : Box := setCoordR b1_n1458 4 1189824
def b1_n1462 : Box := setCoordL b1_n1460 5 8412160
def b1_n1463 : Box := setCoordR b1_n1460 5 8412160
def b1_n1464 : Box := setCoordL b1_n1462 3 589824
def b1_n1465 : Box := setCoordR b1_n1462 3 589824
def b1_n1466 : Box := setCoordL b1_n1464 8 589824
def b1_n1467 : Box := setCoordR b1_n1464 8 589824
def b1_n1468 : Box := setCoordL b1_n1466 0 1006633
def b1_n1469 : Box := setCoordR b1_n1466 0 1006633
def b1_n1470 : Box := setCoordL b1_n1468 9 996288
def b1_n1471 : Box := setCoordR b1_n1468 9 996288
def b1_n1472 : Box := setCoordL b1_n1470 5 8101120
def b1_n1473 : Box := setCoordR b1_n1470 5 8101120
def b1_n1474 : Box := setCoordL b1_n1472 5 7867840
def b1_n1475 : Box := setCoordR b1_n1472 5 7867840
def b1_n1476 : Box := setCoordL b1_n1474 7 1087488
def b1_n1477 : Box := setCoordR b1_n1474 7 1087488
def b1_n1478 : Box := setCoordL b1_n1476 0 754974
def b1_n1479 : Box := setCoordR b1_n1476 0 754974
def b1_n1480 : Box := setCoordL b1_n1479 6 884736
def b1_n1481 : Box := setCoordR b1_n1479 6 884736
def b1_n1482 : Box := setCoordL b1_n1480 1 884736
def b1_n1483 : Box := setCoordR b1_n1480 1 884736
def b1_n1484 : Box := setCoordL b1_n1482 3 442368
def b1_n1485 : Box := setCoordR b1_n1482 3 442368
def b1_n1486 : Box := setCoordL b1_n1484 8 442368
def b1_n1487 : Box := setCoordR b1_n1484 8 442368
def b1_n1488 : Box := setCoordL b1_n1486 10 6924800
def b1_n1489 : Box := setCoordR b1_n1486 10 6924800
def b1_n1490 : Box := setCoordL b1_n1489 2 1130496
def b1_n1491 : Box := setCoordR b1_n1489 2 1130496
def b1_n1492 : Box := setCoordL b1_n1490 0 880803
def b1_n1493 : Box := setCoordR b1_n1490 0 880803
def b1_n1494 : Box := setCoordL b1_n1492 4 874896
def b1_n1495 : Box := setCoordR b1_n1492 4 874896
def b1_n1496 : Box := setCoordL b1_n1494 1 663552
def b1_n1497 : Box := setCoordR b1_n1494 1 663552
def b1_n1498 : Box := setCoordL b1_n1496 6 221184
def b1_n1499 : Box := setCoordR b1_n1496 6 221184
def b1_n1500 : Box := setCoordL b1_n1499 9 681360
def b1_n1501 : Box := setCoordR b1_n1499 9 681360
def b1_n1502 : Box := setCoordL b1_n1500 1 165888
def b1_n1503 : Box := setCoordR b1_n1500 1 165888
def b1_n1504 : Box := setCoordL b1_n1503 6 387072
def b1_n1505 : Box := setCoordR b1_n1503 6 387072
def b1_n1506 : Box := setCoordL b1_n1455 7 838656
def b1_n1507 : Box := setCoordR b1_n1455 7 838656
def b1_n1508 : Box := setCoordL b1_n1507 1 393216
def b1_n1509 : Box := setCoordR b1_n1507 1 393216
def b1_n1510 : Box := setCoordL b1_n1508 3 393216
def b1_n1511 : Box := setCoordR b1_n1508 3 393216
def b1_n1512 : Box := setCoordL b1_n1510 3 294912
def b1_n1513 : Box := setCoordR b1_n1510 3 294912
def b1_n1514 : Box := setCoordL b1_n1512 3 221184
def b1_n1515 : Box := setCoordR b1_n1512 3 221184
def b1_n1516 : Box := setCoordL b1_n1514 6 393216
def b1_n1517 : Box := setCoordR b1_n1514 6 393216
def b1_n1518 : Box := setCoordL b1_n1516 8 393216
def b1_n1519 : Box := setCoordR b1_n1516 8 393216
def b1_n1520 : Box := setCoordL b1_n1518 0 838860
def b1_n1521 : Box := setCoordR b1_n1518 0 838860
def b1_n1522 : Box := setCoordL b1_n1521 8 294912
def b1_n1523 : Box := setCoordR b1_n1521 8 294912
def b1_n1524 : Box := setCoordL b1_n1522 8 221184
def b1_n1525 : Box := setCoordR b1_n1522 8 221184
def b1_n1526 : Box := setCoordL b1_n1524 0 964689
def b1_n1527 : Box := setCoordR b1_n1524 0 964689
def b1_n1528 : Box := setCoordL b1_n1527 0 1247805
def b1_n1529 : Box := setCoordR b1_n1527 0 1247805
def b1_n1530 : Box := setCoordL b1_n1528 5 9034240
def b1_n1531 : Box := setCoordR b1_n1528 5 9034240
def b1_n1532 : Box := setCoordL b1_n1530 10 9413120
def b1_n1533 : Box := setCoordR b1_n1530 10 9413120
def b1_n1534 : Box := setCoordL b1_n1532 4 1189824
def b1_n1535 : Box := setCoordR b1_n1532 4 1189824
def b1_n1536 : Box := setCoordL b1_n1534 5 7634560
def b1_n1537 : Box := setCoordR b1_n1534 5 7634560
def b1_n1538 : Box := setCoordL b1_n1537 0 1106247
def b1_n1539 : Box := setCoordR b1_n1537 0 1106247
def b1_n1540 : Box := setCoordL b1_n1517 4 350016
def b1_n1541 : Box := setCoordR b1_n1517 4 350016
def b1_n1542 : Box := setCoordL b1_n1540 9 996288
def b1_n1543 : Box := setCoordR b1_n1540 9 996288
def b1_n1544 : Box := setCoordL b1_n1542 0 838860
def b1_n1545 : Box := setCoordR b1_n1542 0 838860
def b1_n1546 : Box := setCoordL b1_n1545 5 7790080
def b1_n1547 : Box := setCoordR b1_n1545 5 7790080
def b1_n1548 : Box := setCoordL b1_n1546 10 8168960
def b1_n1549 : Box := setCoordR b1_n1546 10 8168960
def b1_n1550 : Box := setCoordL b1_n1548 0 964689
def b1_n1551 : Box := setCoordR b1_n1548 0 964689
def b1_n1552 : Box := setCoordL b1_n1547 2 909312
def b1_n1553 : Box := setCoordR b1_n1547 2 909312
def b1_n1554 : Box := setCoordL b1_n1553 2 1406976
def b1_n1555 : Box := setCoordR b1_n1553 2 1406976
def b1_n1556 : Box := setCoordL b1_n1554 0 964689
def b1_n1557 : Box := setCoordR b1_n1554 0 964689
def b1_n1558 : Box := setCoordL b1_n1557 0 1059061
def b1_n1559 : Box := setCoordR b1_n1557 0 1059061
def b1_n1560 : Box := setCoordL b1_n1559 10 8168960
def b1_n1561 : Box := setCoordR b1_n1559 10 8168960
def b1_n1562 : Box := setCoordL b1_n1561 7 1025280
def b1_n1563 : Box := setCoordR b1_n1561 7 1025280
def b1_n1564 : Box := setCoordL b1_n1563 6 1277952
def b1_n1565 : Box := setCoordR b1_n1563 6 1277952
def b1_n1566 : Box := setCoordL b1_n1564 0 1271398
def b1_n1567 : Box := setCoordR b1_n1564 0 1271398
def b1_n1568 : Box := setCoordL b1_n1566 5 9189760
def b1_n1569 : Box := setCoordR b1_n1566 5 9189760
def b1_n1570 : Box := setCoordL b1_n1568 10 9568640
def b1_n1571 : Box := setCoordR b1_n1568 10 9568640
def b1_n1572 : Box := setCoordL b1_n1570 0 1165229
def b1_n1573 : Box := setCoordR b1_n1570 0 1165229
def b1_n1574 : Box := setCoordL b1_n1541 0 838860
def b1_n1575 : Box := setCoordR b1_n1541 0 838860
def b1_n1576 : Box := setCoordL b1_n1575 9 156480
def b1_n1577 : Box := setCoordR b1_n1575 9 156480
def b1_n1578 : Box := setCoordL b1_n1576 4 1294800
def b1_n1579 : Box := setCoordR b1_n1576 4 1294800
def b1_n1580 : Box := setCoordL b1_n1578 4 1058604
def b1_n1581 : Box := setCoordR b1_n1578 4 1058604
def b1_n1582 : Box := setCoordL b1_n1580 7 1398528
def b1_n1583 : Box := setCoordR b1_n1580 7 1398528
def b1_n1584 : Box := setCoordL b1_n1582 0 1216348
def b1_n1585 : Box := setCoordR b1_n1582 0 1216348
def b1_n1586 : Box := setCoordL b1_n1584 5 9034240
def b1_n1587 : Box := setCoordR b1_n1584 5 9034240
def b1_n1588 : Box := setCoordL b1_n1586 10 9413120
def b1_n1589 : Box := setCoordR b1_n1586 10 9413120
def b1_n1590 : Box := setCoordL b1_n1588 6 1277952
def b1_n1591 : Box := setCoordR b1_n1588 6 1277952
def b1_n1592 : Box := setCoordL b1_n1590 8 589824
def b1_n1593 : Box := setCoordR b1_n1590 8 589824
def b1_n1594 : Box := setCoordL b1_n1592 4 881457
def b1_n1595 : Box := setCoordR b1_n1592 4 881457
def b1_n1596 : Box := setCoordL b1_n1594 2 1351680
def b1_n1597 : Box := setCoordR b1_n1594 2 1351680
def b1_n1598 : Box := setCoordL b1_n1596 0 933232
def b1_n1599 : Box := setCoordR b1_n1596 0 933232
def b1_n1600 : Box := setCoordL b1_n1599 5 7634560
def b1_n1601 : Box := setCoordR b1_n1599 5 7634560
def b1_n1602 : Box := setCoordL b1_n1601 8 442368
def b1_n1603 : Box := setCoordR b1_n1601 8 442368
def b1_n1604 : Box := setCoordL b1_n1602 4 748596
def b1_n1605 : Box := setCoordR b1_n1602 4 748596
def b1_n1606 : Box := setCoordL b1_n1604 4 648951
def b1_n1607 : Box := setCoordR b1_n1604 4 648951
def b1_n1608 : Box := setCoordL b1_n1606 0 1004011
def b1_n1609 : Box := setCoordR b1_n1606 0 1004011
def b1_n1610 : Box := setCoordL b1_n1609 0 1110179
def b1_n1611 : Box := setCoordR b1_n1609 0 1110179
def b1_n1612 : Box := setCoordL b1_n1577 5 7790080
def b1_n1613 : Box := setCoordR b1_n1577 5 7790080
def b1_n1614 : Box := setCoordL b1_n1612 10 8791040
def b1_n1615 : Box := setCoordR b1_n1612 10 8791040
def b1_n1616 : Box := setCoordL b1_n1614 6 1277952
def b1_n1617 : Box := setCoordR b1_n1614 6 1277952
def b1_n1618 : Box := setCoordL b1_n1616 4 1294800
def b1_n1619 : Box := setCoordR b1_n1616 4 1294800
def b1_n1620 : Box := setCoordL b1_n1618 9 1101264
def b1_n1621 : Box := setCoordR b1_n1618 9 1101264
def b1_n1622 : Box := setCoordL b1_n1620 6 1056768
def b1_n1623 : Box := setCoordR b1_n1620 6 1056768
def b1_n1624 : Box := setCoordL b1_n1622 8 589824
def b1_n1625 : Box := setCoordR b1_n1622 8 589824
def b1_n1626 : Box := setCoordL b1_n1624 10 8168960
def b1_n1627 : Box := setCoordR b1_n1624 10 8168960
def b1_n1628 : Box := setCoordL b1_n1626 0 964689
def b1_n1629 : Box := setCoordR b1_n1626 0 964689
def b1_n1630 : Box := setCoordL b1_n1613 2 909312
def b1_n1631 : Box := setCoordR b1_n1613 2 909312
def b1_n1632 : Box := setCoordL b1_n1631 2 1406976
def b1_n1633 : Box := setCoordR b1_n1631 2 1406976
def b1_n1634 : Box := setCoordL b1_n1632 0 964689
def b1_n1635 : Box := setCoordR b1_n1632 0 964689
def b1_n1636 : Box := setCoordL b1_n1635 0 1059061
def b1_n1637 : Box := setCoordR b1_n1635 0 1059061
def b1_n1638 : Box := setCoordL b1_n1637 10 8168960
def b1_n1639 : Box := setCoordR b1_n1637 10 8168960
def b1_n1640 : Box := setCoordL b1_n1639 7 1025280
def b1_n1641 : Box := setCoordR b1_n1639 7 1025280
def b1_n1642 : Box := setCoordL b1_n1641 6 1277952
def b1_n1643 : Box := setCoordR b1_n1641 6 1277952
def b1_n1644 : Box := setCoordL b1_n1642 0 1271398
def b1_n1645 : Box := setCoordR b1_n1642 0 1271398
def b1_n1646 : Box := setCoordL b1_n1644 4 1294800
def b1_n1647 : Box := setCoordR b1_n1644 4 1294800
def b1_n1648 : Box := setCoordL b1_n1646 9 1101264
def b1_n1649 : Box := setCoordR b1_n1646 9 1101264
def b1_n1650 : Box := setCoordL b1_n1648 5 9189760
def b1_n1651 : Box := setCoordR b1_n1648 5 9189760
def b1_n1652 : Box := setCoordL b1_n1650 10 9568640
def b1_n1653 : Box := setCoordR b1_n1650 10 9568640
def b1_n1654 : Box := setCoordL b1_n1652 6 614400
def b1_n1655 : Box := setCoordR b1_n1652 6 614400
def b1_n1656 : Box := setCoordL b1_n1655 6 946176
def b1_n1657 : Box := setCoordR b1_n1655 6 946176
def b1_n1658 : Box := setCoordL b1_n1509 4 1189824
def b1_n1659 : Box := setCoordR b1_n1509 4 1189824
def b1_n1660 : Box := setCoordL b1_n1658 0 838860
def b1_n1661 : Box := setCoordR b1_n1658 0 838860
def b1_n1662 : Box := setCoordL b1_n1661 6 393216
def b1_n1663 : Box := setCoordR b1_n1661 6 393216
def b1_n1664 : Box := setCoordL b1_n1662 8 393216
def b1_n1665 : Box := setCoordR b1_n1662 8 393216
def b1_n1666 : Box := setCoordL b1_n1664 8 294912
def b1_n1667 : Box := setCoordR b1_n1664 8 294912
def b1_n1668 : Box := setCoordL b1_n1666 8 221184
def b1_n1669 : Box := setCoordR b1_n1666 8 221184
def b1_n1670 : Box := setCoordL b1_n1668 9 156480
def b1_n1671 : Box := setCoordR b1_n1668 9 156480
def b1_n1672 : Box := setCoordL b1_n1670 4 874896
def b1_n1673 : Box := setCoordR b1_n1670 4 874896
def b1_n1674 : Box := setCoordL b1_n1672 4 638700
def b1_n1675 : Box := setCoordR b1_n1672 4 638700
def b1_n1676 : Box := setCoordL b1_n1674 3 589824
def b1_n1677 : Box := setCoordR b1_n1674 3 589824
def b1_n1678 : Box := setCoordL b1_n1676 7 1398528
def b1_n1679 : Box := setCoordR b1_n1676 7 1398528
def b1_n1680 : Box := setCoordL b1_n1678 0 1216348
def b1_n1681 : Box := setCoordR b1_n1678 0 1216348
def b1_n1682 : Box := setCoordL b1_n1680 5 9034240
def b1_n1683 : Box := setCoordR b1_n1680 5 9034240
def b1_n1684 : Box := setCoordL b1_n1682 10 9413120
def b1_n1685 : Box := setCoordR b1_n1682 10 9413120
def b1_n1686 : Box := setCoordL b1_n1684 1 1277952
def b1_n1687 : Box := setCoordR b1_n1684 1 1277952
def b1_n1688 : Box := setCoordL b1_n1686 2 1351680
def b1_n1689 : Box := setCoordR b1_n1686 2 1351680
def b1_n1690 : Box := setCoordL b1_n1688 7 1258560
def b1_n1691 : Box := setCoordR b1_n1688 7 1258560
def b1_n1692 : Box := setCoordL b1_n1690 0 1121976
def b1_n1693 : Box := setCoordR b1_n1690 0 1121976
def b1_n1694 : Box := setCoordL b1_n1692 10 8946560
def b1_n1695 : Box := setCoordR b1_n1692 10 8946560
def b1_n1696 : Box := setCoordL b1_n1694 1 1056768
def b1_n1697 : Box := setCoordR b1_n1694 1 1056768
def b1_n1698 : Box := setCoordL b1_n1696 4 461553
def b1_n1699 : Box := setCoordR b1_n1696 4 461553
def b1_n1700 : Box := setCoordL b1_n1698 3 442368
def b1_n1701 : Box := setCoordR b1_n1698 3 442368
def b1_n1702 : Box := setCoordL b1_n1700 0 909639
def b1_n1703 : Box := setCoordR b1_n1700 0 909639
def b1_n1704 : Box := setCoordL b1_n1703 0 1015807
def b1_n1705 : Box := setCoordR b1_n1703 0 1015807
def b1_n1706 : Box := setCoordL b1_n1671 5 7790080
def b1_n1707 : Box := setCoordR b1_n1671 5 7790080
def b1_n1708 : Box := setCoordL b1_n1706 10 8168960
def b1_n1709 : Box := setCoordR b1_n1706 10 8168960
def b1_n1710 : Box := setCoordL b1_n1708 0 964689
def b1_n1711 : Box := setCoordR b1_n1708 0 964689
def b1_n1712 : Box := setCoordL b1_n1707 2 909312
def b1_n1713 : Box := setCoordR b1_n1707 2 909312
def b1_n1714 : Box := setCoordL b1_n1713 2 1406976
def b1_n1715 : Box := setCoordR b1_n1713 2 1406976
def b1_n1716 : Box := setCoordL b1_n1714 0 964689
def b1_n1717 : Box := setCoordR b1_n1714 0 964689
def b1_n1718 : Box := setCoordL b1_n1717 0 1059061
def b1_n1719 : Box := setCoordR b1_n1717 0 1059061
def b1_n1720 : Box := setCoordL b1_n1719 10 8168960
def b1_n1721 : Box := setCoordR b1_n1719 10 8168960
def b1_n1722 : Box := setCoordL b1_n1721 1 1277952
def b1_n1723 : Box := setCoordR b1_n1721 1 1277952
def b1_n1724 : Box := setCoordL b1_n1722 3 589824
def b1_n1725 : Box := setCoordR b1_n1722 3 589824
def b1_n1726 : Box := setCoordL b1_n1724 0 1271398
def b1_n1727 : Box := setCoordR b1_n1724 0 1271398
def b1_n1728 : Box := setCoordL b1_n1726 5 9189760
def b1_n1729 : Box := setCoordR b1_n1726 5 9189760
def b1_n1730 : Box := setCoordL b1_n1728 10 9568640
def b1_n1731 : Box := setCoordR b1_n1728 10 9568640
def b1_n1732 : Box := setCoordL b1_n1730 0 1165229
def b1_n1733 : Box := setCoordR b1_n1730 0 1165229
def b1_n1734 : Box := setCoordL b1_n1663 9 156480
def b1_n1735 : Box := setCoordR b1_n1663 9 156480
def b1_n1736 : Box := setCoordL b1_n1734 7 1398528
def b1_n1737 : Box := setCoordR b1_n1734 7 1398528
def b1_n1738 : Box := setCoordL b1_n1736 5 7790080
def b1_n1739 : Box := setCoordR b1_n1736 5 7790080
def b1_n1740 : Box := setCoordL b1_n1738 10 8168960
def b1_n1741 : Box := setCoordR b1_n1738 10 8168960
def b1_n1742 : Box := setCoordL b1_n1740 0 1090519
def b1_n1743 : Box := setCoordR b1_n1740 0 1090519
def b1_n1744 : Box := setCoordL b1_n1739 2 909312
def b1_n1745 : Box := setCoordR b1_n1739 2 909312
def b1_n1746 : Box := setCoordL b1_n1745 2 1406976
def b1_n1747 : Box := setCoordR b1_n1745 2 1406976
def b1_n1748 : Box := setCoordL b1_n1746 0 964689
def b1_n1749 : Box := setCoordR b1_n1746 0 964689
def b1_n1750 : Box := setCoordL b1_n1749 0 1059061
def b1_n1751 : Box := setCoordR b1_n1749 0 1059061
def b1_n1752 : Box := setCoordL b1_n1751 10 8168960
def b1_n1753 : Box := setCoordR b1_n1751 10 8168960
def b1_n1754 : Box := setCoordL b1_n1753 1 1277952
def b1_n1755 : Box := setCoordR b1_n1753 1 1277952
def b1_n1756 : Box := setCoordL b1_n1754 6 1277952
def b1_n1757 : Box := setCoordR b1_n1754 6 1277952
def b1_n1758 : Box := setCoordL b1_n1756 4 874896
def b1_n1759 : Box := setCoordR b1_n1756 4 874896
def b1_n1760 : Box := setCoordL b1_n1758 3 589824
def b1_n1761 : Box := setCoordR b1_n1758 3 589824
def b1_n1762 : Box := setCoordL b1_n1760 8 589824
def b1_n1763 : Box := setCoordR b1_n1760 8 589824
def b1_n1764 : Box := setCoordL b1_n1762 7 978624
def b1_n1765 : Box := setCoordR b1_n1762 7 978624
def b1_n1766 : Box := setCoordL b1_n1765 10 9568640
def b1_n1767 : Box := setCoordR b1_n1765 10 9568640
def b1_n1768 : Box := setCoordL b1_n1766 0 1129840
def b1_n1769 : Box := setCoordR b1_n1766 0 1129840
def b1_n1770 : Box := setCoordL b1_n1769 5 8256640
def b1_n1771 : Box := setCoordR b1_n1769 5 8256640
def b1_n1772 : Box := setCoordL b1_n1771 1 614400
def b1_n1773 : Box := setCoordR b1_n1771 1 614400
def b1_n1774 : Box := setCoordL b1_n1773 6 614400
def b1_n1775 : Box := setCoordR b1_n1773 6 614400
def b1_n1776 : Box := setCoordL b1_n1735 5 7790080
def b1_n1777 : Box := setCoordR b1_n1735 5 7790080
def b1_n1778 : Box := setCoordL b1_n1776 10 8791040
def b1_n1779 : Box := setCoordR b1_n1776 10 8791040
def b1_n1780 : Box := setCoordL b1_n1778 1 1277952
def b1_n1781 : Box := setCoordR b1_n1778 1 1277952
def b1_n1782 : Box := setCoordL b1_n1780 6 1277952
def b1_n1783 : Box := setCoordR b1_n1780 6 1277952
def b1_n1784 : Box := setCoordL b1_n1782 9 1101264
def b1_n1785 : Box := setCoordR b1_n1782 9 1101264
def b1_n1786 : Box := setCoordL b1_n1784 1 1056768
def b1_n1787 : Box := setCoordR b1_n1784 1 1056768
def b1_n1788 : Box := setCoordL b1_n1786 6 1056768
def b1_n1789 : Box := setCoordR b1_n1786 6 1056768
def b1_n1790 : Box := setCoordL b1_n1788 0 964689
def b1_n1791 : Box := setCoordR b1_n1788 0 964689
def b1_n1792 : Box := setCoordL b1_n1777 2 909312
def b1_n1793 : Box := setCoordR b1_n1777 2 909312
def b1_n1794 : Box := setCoordL b1_n1793 2 1406976
def b1_n1795 : Box := setCoordR b1_n1793 2 1406976
def b1_n1796 : Box := setCoordL b1_n1794 0 964689
def b1_n1797 : Box := setCoordR b1_n1794 0 964689
def b1_n1798 : Box := setCoordL b1_n1797 0 1059061
def b1_n1799 : Box := setCoordR b1_n1797 0 1059061
def b1_n1800 : Box := setCoordL b1_n1799 10 8168960
def b1_n1801 : Box := setCoordR b1_n1799 10 8168960
def b1_n1802 : Box := setCoordL b1_n1801 7 1025280
def b1_n1803 : Box := setCoordR b1_n1801 7 1025280
def b1_n1804 : Box := setCoordL b1_n1803 1 1277952
def b1_n1805 : Box := setCoordR b1_n1803 1 1277952
def b1_n1806 : Box := setCoordL b1_n1804 7 1445184
def b1_n1807 : Box := setCoordR b1_n1804 7 1445184
def b1_n1808 : Box := setCoordL b1_n1806 6 1277952
def b1_n1809 : Box := setCoordR b1_n1806 6 1277952
def b1_n1810 : Box := setCoordL b1_n1808 0 1271398
def b1_n1811 : Box := setCoordR b1_n1808 0 1271398
def b1_n1812 : Box := setCoordL b1_n1810 9 1101264
def b1_n1813 : Box := setCoordR b1_n1810 9 1101264
def b1_n1814 : Box := setCoordL b1_n1812 5 9189760
def b1_n1815 : Box := setCoordR b1_n1812 5 9189760
def b1_n1816 : Box := setCoordL b1_n1814 10 9568640
def b1_n1817 : Box := setCoordR b1_n1814 10 9568640
def b1_n1818 : Box := setCoordL b1_n1816 1 1056768
def b1_n1819 : Box := setCoordR b1_n1816 1 1056768
def b1_n1820 : Box := setCoordL b1_n1818 6 1056768
def b1_n1821 : Box := setCoordR b1_n1818 6 1056768
def b1_n1822 : Box := setCoordL b1_n1820 3 589824
def b1_n1823 : Box := setCoordR b1_n1820 3 589824
def b1_n1824 : Box := setCoordL b1_n1822 8 589824
def b1_n1825 : Box := setCoordR b1_n1822 8 589824
def b1_n1826 : Box := setCoordL b1_n1824 1 890880
def b1_n1827 : Box := setCoordR b1_n1824 1 890880
def b1_n1828 : Box := setCoordL b1_n1826 0 1165229
def b1_n1829 : Box := setCoordR b1_n1826 0 1165229

def ch1_0 : List (Box × Nat) :=
  [
    (b1_n0, 1),
    (b1_n2, 1),
    (b1_n8, 1),
    (b1_n10, 1),
    (b1_n28, 1),
    (b1_n36, 1),
    (b1_n40, 1),
    (b1_n48, 1),
    (b1_n50, 1),
    (b1_n64, 1),
    (b1_n74, 1),
    (b1_n78, 1),
    (b1_n86, 1),
    (b1_n92, 1),
    (b1_n94, 2),
    (b1_n100, 1)
  ]
def ch1_1 : List (Box × Nat) :=
  [
    (b1_n102, 1),
    (b1_n106, 1),
    (b1_n112, 1),
    (b1_n114, 1),
    (b1_n116, 1),
    (b1_n118, 1),
    (b1_n124, 1),
    (b1_n126, 1),
    (b1_n128, 1),
    (b1_n130, 1),
    (b1_n134, 1),
    (b1_n148, 2),
    (b1_n149, 1),
    (b1_n147, 1),
    (b1_n145, 1),
    (b1_n143, 1)
  ]
def ch1_2 : List (Box × Nat) :=
  [
    (b1_n141, 1),
    (b1_n139, 1),
    (b1_n137, 1),
    (b1_n133, 1),
    (b1_n123, 1),
    (b1_n121, 1),
    (b1_n111, 1),
    (b1_n109, 1),
    (b1_n105, 1),
    (b1_n99, 1),
    (b1_n156, 1),
    (b1_n158, 1),
    (b1_n160, 2),
    (b1_n161, 1),
    (b1_n155, 1),
    (b1_n153, 1)
  ]
def ch1_3 : List (Box × Nat) :=
  [
    (b1_n164, 1),
    (b1_n168, 1),
    (b1_n169, 2),
    (b1_n174, 1),
    (b1_n175, 1),
    (b1_n178, 1),
    (b1_n180, 1),
    (b1_n184, 1),
    (b1_n192, 2),
    (b1_n194, 1),
    (b1_n196, 1),
    (b1_n198, 1),
    (b1_n200, 1),
    (b1_n202, 1),
    (b1_n210, 1),
    (b1_n214, 2)
  ]
def ch1_4 : List (Box × Nat) :=
  [
    (b1_n215, 1),
    (b1_n213, 1),
    (b1_n209, 1),
    (b1_n207, 1),
    (b1_n205, 1),
    (b1_n191, 1),
    (b1_n189, 1),
    (b1_n187, 1),
    (b1_n183, 1),
    (b1_n216, 1),
    (b1_n220, 1),
    (b1_n224, 1),
    (b1_n228, 1),
    (b1_n230, 1),
    (b1_n232, 1),
    (b1_n234, 1)
  ]
def ch1_5 : List (Box × Nat) :=
  [
    (b1_n236, 1),
    (b1_n238, 1),
    (b1_n240, 1),
    (b1_n244, 1),
    (b1_n250, 2),
    (b1_n252, 2),
    (b1_n254, 1),
    (b1_n262, 1),
    (b1_n264, 1),
    (b1_n266, 1),
    (b1_n268, 1),
    (b1_n269, 1),
    (b1_n261, 1),
    (b1_n259, 1),
    (b1_n257, 1),
    (b1_n249, 1)
  ]
def ch1_6 : List (Box × Nat) :=
  [
    (b1_n247, 1),
    (b1_n243, 1),
    (b1_n227, 1),
    (b1_n223, 1),
    (b1_n219, 1),
    (b1_n171, 2),
    (b1_n163, 1),
    (b1_n91, 2),
    (b1_n89, 1),
    (b1_n85, 1),
    (b1_n282, 1),
    (b1_n292, 1),
    (b1_n304, 2),
    (b1_n305, 1),
    (b1_n303, 1),
    (b1_n301, 1)
  ]
def ch1_7 : List (Box × Nat) :=
  [
    (b1_n299, 1),
    (b1_n297, 1),
    (b1_n295, 1),
    (b1_n291, 1),
    (b1_n289, 1),
    (b1_n287, 1),
    (b1_n285, 1),
    (b1_n281, 1),
    (b1_n279, 1),
    (b1_n277, 1),
    (b1_n275, 1),
    (b1_n332, 1),
    (b1_n334, 1),
    (b1_n340, 1),
    (b1_n346, 1),
    (b1_n356, 1)
  ]
def ch1_8 : List (Box × Nat) :=
  [
    (b1_n358, 1),
    (b1_n359, 1),
    (b1_n355, 1),
    (b1_n353, 1),
    (b1_n351, 1),
    (b1_n349, 1),
    (b1_n345, 1),
    (b1_n343, 1),
    (b1_n339, 1),
    (b1_n337, 1),
    (b1_n331, 1),
    (b1_n329, 1),
    (b1_n327, 1),
    (b1_n325, 1),
    (b1_n323, 1),
    (b1_n321, 1)
  ]
def ch1_9 : List (Box × Nat) :=
  [
    (b1_n319, 1),
    (b1_n317, 1),
    (b1_n315, 1),
    (b1_n313, 1),
    (b1_n362, 1),
    (b1_n374, 1),
    (b1_n378, 1),
    (b1_n386, 1),
    (b1_n388, 1),
    (b1_n390, 1),
    (b1_n394, 1),
    (b1_n395, 1),
    (b1_n393, 1),
    (b1_n385, 1),
    (b1_n383, 1),
    (b1_n381, 1)
  ]
def ch1_10 : List (Box × Nat) :=
  [
    (b1_n377, 1),
    (b1_n373, 1),
    (b1_n371, 1),
    (b1_n369, 1),
    (b1_n367, 1),
    (b1_n418, 1),
    (b1_n420, 1),
    (b1_n422, 1),
    (b1_n426, 1),
    (b1_n432, 1),
    (b1_n434, 1),
    (b1_n438, 1),
    (b1_n440, 1),
    (b1_n450, 1),
    (b1_n454, 1),
    (b1_n456, 1)
  ]
def ch1_11 : List (Box × Nat) :=
  [
    (b1_n457, 1),
    (b1_n453, 1),
    (b1_n449, 1),
    (b1_n447, 1),
    (b1_n445, 1),
    (b1_n443, 1),
    (b1_n437, 1),
    (b1_n431, 1),
    (b1_n429, 1),
    (b1_n425, 1),
    (b1_n417, 1),
    (b1_n415, 1),
    (b1_n413, 1),
    (b1_n411, 1),
    (b1_n409, 1),
    (b1_n407, 1)
  ]
def ch1_12 : List (Box × Nat) :=
  [
    (b1_n405, 1),
    (b1_n403, 1),
    (b1_n401, 1),
    (b1_n399, 1),
    (b1_n458, 1),
    (b1_n460, 2),
    (b1_n472, 1),
    (b1_n474, 1),
    (b1_n482, 2),
    (b1_n490, 1),
    (b1_n492, 2),
    (b1_n493, 1),
    (b1_n489, 1),
    (b1_n487, 1),
    (b1_n485, 1),
    (b1_n481, 1)
  ]
def ch1_13 : List (Box × Nat) :=
  [
    (b1_n479, 1),
    (b1_n477, 1),
    (b1_n496, 1),
    (b1_n498, 1),
    (b1_n500, 1),
    (b1_n502, 1),
    (b1_n506, 2),
    (b1_n507, 2),
    (b1_n505, 1),
    (b1_n512, 2),
    (b1_n513, 2),
    (b1_n511, 1),
    (b1_n514, 1),
    (b1_n518, 2),
    (b1_n520, 2),
    (b1_n522, 1)
  ]
def ch1_14 : List (Box × Nat) :=
  [
    (b1_n524, 1),
    (b1_n528, 1),
    (b1_n538, 3),
    (b1_n539, 1),
    (b1_n537, 1),
    (b1_n535, 1),
    (b1_n533, 1),
    (b1_n531, 1),
    (b1_n527, 2),
    (b1_n517, 1),
    (b1_n469, 1),
    (b1_n467, 1),
    (b1_n465, 1),
    (b1_n540, 1),
    (b1_n544, 1),
    (b1_n546, 1)
  ]
def ch1_15 : List (Box × Nat) :=
  [
    (b1_n554, 1),
    (b1_n558, 1),
    (b1_n560, 1),
    (b1_n562, 1),
    (b1_n564, 1),
    (b1_n568, 1),
    (b1_n570, 2),
    (b1_n571, 2),
    (b1_n567, 1),
    (b1_n557, 1),
    (b1_n553, 1),
    (b1_n551, 1),
    (b1_n549, 1),
    (b1_n572, 3),
    (b1_n576, 1),
    (b1_n578, 1)
  ]
def ch1_16 : List (Box × Nat) :=
  [
    (b1_n580, 1),
    (b1_n581, 3),
    (b1_n584, 1),
    (b1_n585, 1),
    (b1_n586, 1),
    (b1_n590, 2),
    (b1_n592, 1),
    (b1_n596, 1),
    (b1_n602, 1),
    (b1_n612, 2),
    (b1_n614, 1),
    (b1_n618, 1),
    (b1_n619, 1),
    (b1_n617, 1),
    (b1_n611, 1),
    (b1_n609, 1)
  ]
def ch1_17 : List (Box × Nat) :=
  [
    (b1_n607, 1),
    (b1_n605, 1),
    (b1_n601, 1),
    (b1_n599, 2),
    (b1_n595, 1),
    (b1_n589, 1),
    (b1_n361, 1),
    (b1_n640, 1),
    (b1_n660, 1),
    (b1_n668, 1),
    (b1_n670, 1),
    (b1_n680, 1),
    (b1_n694, 1),
    (b1_n696, 1),
    (b1_n697, 1),
    (b1_n693, 1)
  ]
def ch1_18 : List (Box × Nat) :=
  [
    (b1_n691, 1),
    (b1_n689, 1),
    (b1_n687, 1),
    (b1_n685, 1),
    (b1_n683, 1),
    (b1_n679, 1),
    (b1_n700, 1),
    (b1_n706, 1),
    (b1_n708, 1),
    (b1_n718, 1),
    (b1_n720, 1),
    (b1_n721, 1),
    (b1_n717, 1),
    (b1_n715, 1),
    (b1_n713, 1),
    (b1_n711, 1)
  ]
def ch1_19 : List (Box × Nat) :=
  [
    (b1_n705, 1),
    (b1_n703, 1),
    (b1_n724, 1),
    (b1_n726, 1),
    (b1_n727, 1),
    (b1_n734, 1),
    (b1_n736, 1),
    (b1_n738, 1),
    (b1_n739, 1),
    (b1_n733, 1),
    (b1_n731, 1),
    (b1_n729, 1),
    (b1_n744, 1),
    (b1_n745, 2),
    (b1_n750, 1),
    (b1_n752, 1)
  ]
def ch1_20 : List (Box × Nat) :=
  [
    (b1_n753, 1),
    (b1_n760, 1),
    (b1_n762, 1),
    (b1_n764, 1),
    (b1_n765, 1),
    (b1_n759, 1),
    (b1_n757, 1),
    (b1_n755, 1),
    (b1_n747, 1),
    (b1_n768, 1),
    (b1_n788, 1),
    (b1_n790, 1),
    (b1_n791, 1),
    (b1_n787, 1),
    (b1_n785, 3),
    (b1_n783, 1)
  ]
def ch1_21 : List (Box × Nat) :=
  [
    (b1_n781, 1),
    (b1_n779, 1),
    (b1_n777, 1),
    (b1_n775, 1),
    (b1_n773, 1),
    (b1_n771, 2),
    (b1_n798, 1),
    (b1_n814, 1),
    (b1_n815, 1),
    (b1_n816, 1),
    (b1_n818, 1),
    (b1_n819, 1),
    (b1_n811, 1),
    (b1_n809, 1),
    (b1_n807, 1),
    (b1_n805, 2)
  ]
def ch1_22 : List (Box × Nat) :=
  [
    (b1_n803, 1),
    (b1_n801, 1),
    (b1_n797, 1),
    (b1_n822, 1),
    (b1_n824, 1),
    (b1_n825, 1),
    (b1_n834, 1),
    (b1_n836, 1),
    (b1_n837, 1),
    (b1_n833, 1),
    (b1_n831, 1),
    (b1_n829, 1),
    (b1_n827, 1),
    (b1_n793, 1),
    (b1_n673, 1),
    (b1_n667, 1)
  ]
def ch1_23 : List (Box × Nat) :=
  [
    (b1_n665, 1),
    (b1_n663, 1),
    (b1_n659, 1),
    (b1_n657, 1),
    (b1_n655, 1),
    (b1_n653, 1),
    (b1_n651, 1),
    (b1_n649, 1),
    (b1_n647, 1),
    (b1_n645, 1),
    (b1_n643, 1),
    (b1_n639, 1),
    (b1_n637, 1),
    (b1_n635, 1),
    (b1_n633, 1),
    (b1_n631, 1)
  ]
def ch1_24 : List (Box × Nat) :=
  [
    (b1_n629, 1),
    (b1_n627, 1),
    (b1_n625, 1),
    (b1_n623, 1),
    (b1_n840, 1),
    (b1_n862, 1),
    (b1_n868, 1),
    (b1_n880, 1),
    (b1_n886, 1),
    (b1_n888, 1),
    (b1_n889, 1),
    (b1_n885, 1),
    (b1_n883, 1),
    (b1_n879, 1),
    (b1_n877, 1),
    (b1_n875, 1)
  ]
def ch1_25 : List (Box × Nat) :=
  [
    (b1_n873, 1),
    (b1_n871, 1),
    (b1_n867, 1),
    (b1_n865, 1),
    (b1_n861, 1),
    (b1_n859, 1),
    (b1_n857, 1),
    (b1_n855, 1),
    (b1_n853, 1),
    (b1_n890, 1),
    (b1_n894, 2),
    (b1_n914, 1),
    (b1_n916, 1),
    (b1_n918, 1),
    (b1_n919, 1),
    (b1_n913, 1)
  ]
def ch1_26 : List (Box × Nat) :=
  [
    (b1_n911, 1),
    (b1_n909, 1),
    (b1_n934, 2),
    (b1_n936, 1),
    (b1_n938, 1),
    (b1_n942, 1),
    (b1_n944, 3),
    (b1_n945, 1),
    (b1_n941, 1),
    (b1_n933, 1),
    (b1_n931, 1),
    (b1_n929, 1),
    (b1_n927, 1),
    (b1_n925, 1),
    (b1_n923, 1),
    (b1_n921, 2)
  ]
def ch1_27 : List (Box × Nat) :=
  [
    (b1_n905, 1),
    (b1_n970, 1),
    (b1_n972, 3),
    (b1_n973, 1),
    (b1_n969, 1),
    (b1_n967, 1),
    (b1_n965, 1),
    (b1_n963, 1),
    (b1_n961, 1),
    (b1_n959, 1),
    (b1_n957, 1),
    (b1_n955, 1),
    (b1_n953, 1),
    (b1_n951, 2),
    (b1_n949, 1),
    (b1_n978, 2)
  ]
def ch1_28 : List (Box × Nat) :=
  [
    (b1_n979, 1),
    (b1_n980, 1),
    (b1_n986, 2),
    (b1_n988, 2),
    (b1_n990, 1),
    (b1_n1000, 1),
    (b1_n1002, 1),
    (b1_n1006, 1),
    (b1_n1010, 2),
    (b1_n1011, 1),
    (b1_n1009, 1),
    (b1_n1005, 1),
    (b1_n999, 1),
    (b1_n997, 1),
    (b1_n995, 1),
    (b1_n993, 1)
  ]
def ch1_29 : List (Box × Nat) :=
  [
    (b1_n985, 1),
    (b1_n983, 1),
    (b1_n975, 1),
    (b1_n901, 2),
    (b1_n899, 2),
    (b1_n897, 2),
    (b1_n893, 1),
    (b1_n849, 1),
    (b1_n847, 1),
    (b1_n1030, 1),
    (b1_n1034, 1),
    (b1_n1050, 1),
    (b1_n1054, 1),
    (b1_n1055, 1),
    (b1_n1053, 1),
    (b1_n1049, 1)
  ]
def ch1_30 : List (Box × Nat) :=
  [
    (b1_n1047, 1),
    (b1_n1045, 1),
    (b1_n1043, 1),
    (b1_n1041, 1),
    (b1_n1039, 1),
    (b1_n1037, 1),
    (b1_n1033, 1),
    (b1_n1029, 1),
    (b1_n1027, 1),
    (b1_n1025, 1),
    (b1_n1023, 1),
    (b1_n1021, 1),
    (b1_n1019, 1),
    (b1_n1017, 1),
    (b1_n1015, 1),
    (b1_n1056, 1)
  ]
def ch1_31 : List (Box × Nat) :=
  [
    (b1_n1068, 2),
    (b1_n1080, 1),
    (b1_n1082, 1),
    (b1_n1084, 2),
    (b1_n1085, 1),
    (b1_n1079, 1),
    (b1_n1077, 1),
    (b1_n1075, 1),
    (b1_n1073, 1),
    (b1_n1090, 2),
    (b1_n1091, 2),
    (b1_n1089, 1),
    (b1_n1092, 1),
    (b1_n1096, 2),
    (b1_n1098, 2),
    (b1_n1100, 1)
  ]
def ch1_32 : List (Box × Nat) :=
  [
    (b1_n1102, 1),
    (b1_n1112, 3),
    (b1_n1113, 1),
    (b1_n1111, 1),
    (b1_n1109, 1),
    (b1_n1107, 1),
    (b1_n1105, 2),
    (b1_n1095, 1),
    (b1_n1067, 1),
    (b1_n1065, 1),
    (b1_n1063, 1),
    (b1_n1061, 1),
    (b1_n1114, 2),
    (b1_n1140, 2),
    (b1_n1142, 1),
    (b1_n1146, 2)
  ]
def ch1_33 : List (Box × Nat) :=
  [
    (b1_n1147, 2),
    (b1_n1145, 1),
    (b1_n1139, 1),
    (b1_n1137, 1),
    (b1_n1135, 1),
    (b1_n1133, 1),
    (b1_n1131, 1),
    (b1_n1129, 2),
    (b1_n1127, 2),
    (b1_n1125, 2),
    (b1_n1123, 1),
    (b1_n1121, 1),
    (b1_n1119, 1),
    (b1_n1154, 2),
    (b1_n1155, 1),
    (b1_n1156, 1)
  ]
def ch1_34 : List (Box × Nat) :=
  [
    (b1_n1160, 2),
    (b1_n1164, 2),
    (b1_n1166, 1),
    (b1_n1178, 1),
    (b1_n1184, 2),
    (b1_n1185, 1),
    (b1_n1183, 1),
    (b1_n1181, 1),
    (b1_n1177, 1),
    (b1_n1175, 1),
    (b1_n1173, 1),
    (b1_n1171, 1),
    (b1_n1169, 1),
    (b1_n1163, 2),
    (b1_n1159, 1),
    (b1_n1151, 2)
  ]
def ch1_35 : List (Box × Nat) :=
  [
    (b1_n1192, 2),
    (b1_n1193, 1),
    (b1_n1191, 1),
    (b1_n1194, 1),
    (b1_n1198, 2),
    (b1_n1200, 2),
    (b1_n1202, 1),
    (b1_n1206, 1),
    (b1_n1218, 2),
    (b1_n1220, 1),
    (b1_n1222, 1),
    (b1_n1224, 1),
    (b1_n1225, 1),
    (b1_n1217, 1),
    (b1_n1215, 1),
    (b1_n1213, 1)
  ]
def ch1_36 : List (Box × Nat) :=
  [
    (b1_n1211, 1),
    (b1_n1209, 2),
    (b1_n1205, 1),
    (b1_n1197, 1),
    (b1_n1187, 2),
    (b1_n1250, 1),
    (b1_n1260, 1),
    (b1_n1270, 1),
    (b1_n1272, 1),
    (b1_n1274, 1),
    (b1_n1276, 1),
    (b1_n1277, 1),
    (b1_n1269, 1),
    (b1_n1267, 1),
    (b1_n1265, 1),
    (b1_n1263, 1)
  ]
def ch1_37 : List (Box × Nat) :=
  [
    (b1_n1259, 1),
    (b1_n1257, 1),
    (b1_n1255, 1),
    (b1_n1253, 1),
    (b1_n1249, 1),
    (b1_n1247, 1),
    (b1_n1245, 1),
    (b1_n1243, 1),
    (b1_n1241, 1),
    (b1_n1239, 1),
    (b1_n1237, 1),
    (b1_n1235, 1),
    (b1_n1233, 1),
    (b1_n1231, 1),
    (b1_n1278, 1),
    (b1_n1288, 3)
  ]
def ch1_38 : List (Box × Nat) :=
  [
    (b1_n1302, 1),
    (b1_n1304, 1),
    (b1_n1306, 2),
    (b1_n1307, 1),
    (b1_n1301, 1),
    (b1_n1299, 1),
    (b1_n1297, 1),
    (b1_n1295, 1),
    (b1_n1293, 1),
    (b1_n1314, 1),
    (b1_n1316, 1),
    (b1_n1318, 1),
    (b1_n1320, 1),
    (b1_n1322, 1),
    (b1_n1328, 1),
    (b1_n1352, 2)
  ]
def ch1_39 : List (Box × Nat) :=
  [
    (b1_n1353, 2),
    (b1_n1351, 1),
    (b1_n1349, 1),
    (b1_n1347, 1),
    (b1_n1345, 1),
    (b1_n1343, 1),
    (b1_n1341, 1),
    (b1_n1339, 1),
    (b1_n1337, 1),
    (b1_n1335, 1),
    (b1_n1333, 1),
    (b1_n1331, 2),
    (b1_n1327, 1),
    (b1_n1325, 1),
    (b1_n1313, 1),
    (b1_n1311, 1)
  ]
def ch1_40 : List (Box × Nat) :=
  [
    (b1_n1372, 2),
    (b1_n1374, 1),
    (b1_n1380, 2),
    (b1_n1381, 1),
    (b1_n1379, 1),
    (b1_n1377, 1),
    (b1_n1371, 1),
    (b1_n1369, 1),
    (b1_n1367, 1),
    (b1_n1365, 1),
    (b1_n1363, 2),
    (b1_n1361, 2),
    (b1_n1359, 1),
    (b1_n1357, 1),
    (b1_n1355, 1),
    (b1_n1287, 1)
  ]
def ch1_41 : List (Box × Nat) :=
  [
    (b1_n1285, 1),
    (b1_n1283, 1),
    (b1_n1384, 2),
    (b1_n1408, 2),
    (b1_n1410, 1),
    (b1_n1414, 2),
    (b1_n1415, 2),
    (b1_n1413, 1),
    (b1_n1407, 1),
    (b1_n1405, 1),
    (b1_n1403, 1),
    (b1_n1401, 1),
    (b1_n1399, 1),
    (b1_n1397, 2),
    (b1_n1395, 2),
    (b1_n1393, 1)
  ]
def ch1_42 : List (Box × Nat) :=
  [
    (b1_n1391, 1),
    (b1_n1389, 1),
    (b1_n1420, 2),
    (b1_n1421, 1),
    (b1_n1419, 1),
    (b1_n1422, 1),
    (b1_n1426, 2),
    (b1_n1428, 2),
    (b1_n1430, 1),
    (b1_n1434, 1),
    (b1_n1446, 2),
    (b1_n1448, 1),
    (b1_n1450, 1),
    (b1_n1452, 1),
    (b1_n1453, 1),
    (b1_n1445, 1)
  ]
def ch1_43 : List (Box × Nat) :=
  [
    (b1_n1443, 1),
    (b1_n1441, 1),
    (b1_n1439, 1),
    (b1_n1437, 2),
    (b1_n1433, 1),
    (b1_n1425, 1),
    (b1_n1383, 1),
    (b1_n1478, 1),
    (b1_n1488, 1),
    (b1_n1498, 1),
    (b1_n1502, 1),
    (b1_n1504, 1),
    (b1_n1505, 1),
    (b1_n1501, 1),
    (b1_n1497, 1),
    (b1_n1495, 1)
  ]
def ch1_44 : List (Box × Nat) :=
  [
    (b1_n1493, 1),
    (b1_n1491, 1),
    (b1_n1487, 1),
    (b1_n1485, 1),
    (b1_n1483, 1),
    (b1_n1481, 1),
    (b1_n1477, 1),
    (b1_n1475, 1),
    (b1_n1473, 1),
    (b1_n1471, 1),
    (b1_n1469, 1),
    (b1_n1467, 1),
    (b1_n1465, 1),
    (b1_n1463, 1),
    (b1_n1461, 1),
    (b1_n1459, 1)
  ]
def ch1_45 : List (Box × Nat) :=
  [
    (b1_n1457, 1),
    (b1_n1506, 1),
    (b1_n1520, 1),
    (b1_n1526, 2),
    (b1_n1536, 1),
    (b1_n1538, 2),
    (b1_n1539, 1),
    (b1_n1535, 1),
    (b1_n1533, 1),
    (b1_n1531, 1),
    (b1_n1529, 1),
    (b1_n1525, 1),
    (b1_n1523, 1),
    (b1_n1519, 1),
    (b1_n1544, 2),
    (b1_n1550, 2)
  ]
def ch1_46 : List (Box × Nat) :=
  [
    (b1_n1551, 1),
    (b1_n1549, 1),
    (b1_n1552, 1),
    (b1_n1556, 2),
    (b1_n1558, 2),
    (b1_n1560, 1),
    (b1_n1562, 1),
    (b1_n1572, 3),
    (b1_n1573, 1),
    (b1_n1571, 1),
    (b1_n1569, 1),
    (b1_n1567, 1),
    (b1_n1565, 2),
    (b1_n1555, 1),
    (b1_n1543, 1),
    (b1_n1574, 2)
  ]
def ch1_47 : List (Box × Nat) :=
  [
    (b1_n1598, 2),
    (b1_n1600, 1),
    (b1_n1608, 1),
    (b1_n1610, 3),
    (b1_n1611, 1),
    (b1_n1607, 1),
    (b1_n1605, 1),
    (b1_n1603, 1),
    (b1_n1597, 1),
    (b1_n1595, 1),
    (b1_n1593, 1),
    (b1_n1591, 1),
    (b1_n1589, 1),
    (b1_n1587, 1),
    (b1_n1585, 2),
    (b1_n1583, 2)
  ]
def ch1_48 : List (Box × Nat) :=
  [
    (b1_n1581, 1),
    (b1_n1579, 1),
    (b1_n1628, 1),
    (b1_n1629, 1),
    (b1_n1627, 1),
    (b1_n1625, 1),
    (b1_n1623, 1),
    (b1_n1621, 1),
    (b1_n1619, 1),
    (b1_n1617, 1),
    (b1_n1615, 1),
    (b1_n1630, 1),
    (b1_n1634, 2),
    (b1_n1636, 2),
    (b1_n1638, 1),
    (b1_n1640, 1)
  ]
def ch1_49 : List (Box × Nat) :=
  [
    (b1_n1654, 1),
    (b1_n1656, 1),
    (b1_n1657, 1),
    (b1_n1653, 1),
    (b1_n1651, 1),
    (b1_n1649, 1),
    (b1_n1647, 1),
    (b1_n1645, 1),
    (b1_n1643, 2),
    (b1_n1633, 1),
    (b1_n1515, 1),
    (b1_n1513, 1),
    (b1_n1511, 1),
    (b1_n1660, 2),
    (b1_n1702, 1),
    (b1_n1704, 2)
  ]
def ch1_50 : List (Box × Nat) :=
  [
    (b1_n1705, 1),
    (b1_n1701, 1),
    (b1_n1699, 1),
    (b1_n1697, 1),
    (b1_n1695, 1),
    (b1_n1693, 1),
    (b1_n1691, 1),
    (b1_n1689, 1),
    (b1_n1687, 1),
    (b1_n1685, 1),
    (b1_n1683, 1),
    (b1_n1681, 2),
    (b1_n1679, 1),
    (b1_n1677, 1),
    (b1_n1675, 1),
    (b1_n1673, 1)
  ]
def ch1_51 : List (Box × Nat) :=
  [
    (b1_n1710, 2),
    (b1_n1711, 2),
    (b1_n1709, 1),
    (b1_n1712, 1),
    (b1_n1716, 2),
    (b1_n1718, 2),
    (b1_n1720, 1),
    (b1_n1732, 2),
    (b1_n1733, 2),
    (b1_n1731, 1),
    (b1_n1729, 1),
    (b1_n1727, 1),
    (b1_n1725, 1),
    (b1_n1723, 1),
    (b1_n1715, 1),
    (b1_n1669, 1)
  ]
def ch1_52 : List (Box × Nat) :=
  [
    (b1_n1667, 1),
    (b1_n1665, 1),
    (b1_n1742, 2),
    (b1_n1743, 1),
    (b1_n1741, 1),
    (b1_n1744, 1),
    (b1_n1748, 2),
    (b1_n1750, 2),
    (b1_n1752, 1),
    (b1_n1764, 1),
    (b1_n1768, 2),
    (b1_n1770, 1),
    (b1_n1772, 1),
    (b1_n1774, 1),
    (b1_n1775, 1),
    (b1_n1767, 2)
  ]
def ch1_53 : List (Box × Nat) :=
  [
    (b1_n1763, 1),
    (b1_n1761, 1),
    (b1_n1759, 1),
    (b1_n1757, 1),
    (b1_n1755, 1),
    (b1_n1747, 1),
    (b1_n1737, 2),
    (b1_n1790, 3),
    (b1_n1791, 1),
    (b1_n1789, 1),
    (b1_n1787, 1),
    (b1_n1785, 1),
    (b1_n1783, 1),
    (b1_n1781, 1),
    (b1_n1779, 1),
    (b1_n1792, 1)
  ]
def ch1_54 : List (Box × Nat) :=
  [
    (b1_n1796, 2),
    (b1_n1798, 2),
    (b1_n1800, 1),
    (b1_n1802, 1),
    (b1_n1828, 2),
    (b1_n1829, 1),
    (b1_n1827, 1),
    (b1_n1825, 1),
    (b1_n1823, 1),
    (b1_n1821, 1),
    (b1_n1819, 1),
    (b1_n1817, 1),
    (b1_n1815, 1),
    (b1_n1813, 1),
    (b1_n1811, 2),
    (b1_n1809, 1)
  ]
def ch1_55 : List (Box × Nat) :=
  [
    (b1_n1807, 2),
    (b1_n1805, 2),
    (b1_n1795, 1),
    (b1_n1659, 1),
    (b1_n839, 1),
    (b1_n307, 1),
    (b1_n271, 1),
    (b1_n81, 2),
    (b1_n77, 1),
    (b1_n73, 1),
    (b1_n71, 1),
    (b1_n69, 1),
    (b1_n67, 1),
    (b1_n63, 1),
    (b1_n61, 1),
    (b1_n59, 1)
  ]
def ch1_56 : List (Box × Nat) :=
  [
    (b1_n57, 1),
    (b1_n55, 1),
    (b1_n53, 1),
    (b1_n47, 1),
    (b1_n45, 1),
    (b1_n43, 1),
    (b1_n39, 1),
    (b1_n35, 1),
    (b1_n33, 1),
    (b1_n31, 1),
    (b1_n27, 1),
    (b1_n25, 1),
    (b1_n23, 1),
    (b1_n21, 1),
    (b1_n19, 1),
    (b1_n17, 1)
  ]
def ch1_57 : List (Box × Nat) :=
  [
    (b1_n15, 1),
    (b1_n13, 1),
    (b1_n7, 1),
    (b1_n5, 1)
  ]
def greedyLeaves1 : List (Box × Nat) :=
  ch1_0 ++ ch1_1 ++ ch1_2 ++ ch1_3 ++ ch1_4 ++ ch1_5 ++ ch1_6 ++ ch1_7 ++ ch1_8 ++ ch1_9 ++ ch1_10 ++ ch1_11 ++ ch1_12 ++ ch1_13 ++ ch1_14 ++ ch1_15 ++ ch1_16 ++ ch1_17 ++ ch1_18 ++ ch1_19 ++ ch1_20 ++ ch1_21 ++ ch1_22 ++ ch1_23 ++ ch1_24 ++ ch1_25 ++ ch1_26 ++ ch1_27 ++ ch1_28 ++ ch1_29 ++ ch1_30 ++ ch1_31 ++ ch1_32 ++ ch1_33 ++ ch1_34 ++ ch1_35 ++ ch1_36 ++ ch1_37 ++ ch1_38 ++ ch1_39 ++ ch1_40 ++ ch1_41 ++ ch1_42 ++ ch1_43 ++ ch1_44 ++ ch1_45 ++ ch1_46 ++ ch1_47 ++ ch1_48 ++ ch1_49 ++ ch1_50 ++ ch1_51 ++ ch1_52 ++ ch1_53 ++ ch1_54 ++ ch1_55 ++ ch1_56 ++ ch1_57

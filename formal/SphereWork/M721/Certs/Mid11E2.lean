import SphereWork.M721.FastCover

namespace Sphere.Proofs.M721Work.TickForce.FastCover.Mid11
open Sphere.Proofs.M721Work.TickForce HintedCover

def b700 : PackedBox := ⟨⟨432932703431,439804651200⟩,⟨309237645140,343597383531⟩,⟨(-219902325600),(-192414534900)⟩,⟨0,27487790700⟩⟩
private def e700 : MidExclWitness := ⟨⟨617915100420,620808861642⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok700 : middleExcludedW b700.view e700 = true := by decide +kernel
theorem c700 : Cover false b700 := .exclMid b700 e700 rfl ok700
def b705 : PackedBox := ⟨⟨432932703431,439804651200⟩,⟨309237645140,343597383531⟩,⟨(-192414534900),(-164926744200)⟩,⟨0,27487790700⟩⟩
private def e705 : MidExclWitness := ⟨⟨617915100420,620808861642⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok705 : middleExcludedW b705.view e705 = true := by decide +kernel
theorem c705 : Cover false b705 := .exclMid b705 e705 rfl ok705
def b757 : PackedBox := ⟨⟨426060755662,432932703431⟩,⟨274877906750,309237645140⟩,⟨(-164926744200),(-137438953500)⟩,⟨0,27487790700⟩⟩
private def e757 : MidExclWitness := ⟨⟨616073398602,618967425356⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok757 : middleExcludedW b757.view e757 = true := by decide +kernel
theorem c757 : Cover false b757 := .exclMid b757 e757 rfl ok757
def b762 : PackedBox := ⟨⟨426060755662,432932703431⟩,⟨274877906750,309237645140⟩,⟨(-137438953500),(-109951162800)⟩,⟨0,27487790700⟩⟩
private def e762 : MidExclWitness := ⟨⟨616073398602,618967425356⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok762 : middleExcludedW b762.view e762 = true := by decide +kernel
theorem c762 : Cover false b762 := .exclMid b762 e762 rfl ok762
def b776 : PackedBox := ⟨⟨432932703431,439804651200⟩,⟨274877906750,309237645140⟩,⟨(-164926744200),(-137438953500)⟩,⟨0,27487790700⟩⟩
private def e776 : MidExclWitness := ⟨⟨615464667365,618445662611⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok776 : middleExcludedW b776.view e776 = true := by decide +kernel
theorem c776 : Cover false b776 := .exclMid b776 e776 rfl ok776
def b781 : PackedBox := ⟨⟨432932703431,439804651200⟩,⟨274877906750,309237645140⟩,⟨(-137438953500),(-109951162800)⟩,⟨0,27487790700⟩⟩
private def e781 : MidExclWitness := ⟨⟨615464667365,618445662611⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok781 : middleExcludedW b781.view e781 = true := by decide +kernel
theorem c781 : Cover false b781 := .exclMid b781 e781 rfl ok781
def b873 : PackedBox := ⟨⟨412316860125,426060755662⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-164926744200)⟩,⟨164926744200,219902325600⟩⟩
private def e873 : MidExclWitness := ⟨⟨616671956747,622123208351⟩,⟨1099015704373,1099076676310⟩,⟨1098736649093,1098831940450⟩,⟨1097109275337,1097404860681⟩⟩
private theorem ok873 : middleExcludedW b873.view e873 = true := by decide +kernel
theorem c873 : Cover false b873 := .exclMid b873 e873 rfl ok873
def b888 : PackedBox := ⟨⟨426060755662,439804651200⟩,⟨274877906750,343597383531⟩,⟨(-219902325600),(-164926744200)⟩,⟨164926744200,219902325600⟩⟩
private def e888 : MidExclWitness := ⟨⟨615464667365,621254412477⟩,⟨1098948533632,1099015704376⟩,⟨1098631666347,1098736649096⟩,⟨1096783565621,1097109275342⟩⟩
private theorem ok888 : middleExcludedW b888.view e888 = true := by decide +kernel
theorem c888 : Cover false b888 := .exclMid b888 e888 rfl ok888
def b897 : PackedBox := ⟨⟨426060755662,439804651200⟩,⟨343597383531,412316860312⟩,⟨(-219902325600),(-164926744200)⟩,⟨164926744200,219902325600⟩⟩
private def e897 : MidExclWitness := ⟨⟨620355854231,625803313958⟩,⟨1098948533632,1099015704376⟩,⟨1098631666347,1098736649096⟩,⟨1096783565621,1097109275342⟩⟩
private theorem ok897 : middleExcludedW b897.view e897 = true := by decide +kernel
theorem c897 : Cover false b897 := .exclMid b897 e897 rfl ok897
def b1075 : PackedBox := ⟨⟨412316860125,426060755662⟩,⟨274877906750,343597383531⟩,⟨0,109951162800⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e1075 : MidExclWitness := ⟨⟨616671956747,622123208351⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1075 : middleExcludedW b1075.view e1075 = true := by decide +kernel
theorem c1075 : Cover false b1075 := .exclMid b1075 e1075 rfl ok1075
def b1078 : PackedBox := ⟨⟨412316860125,426060755662⟩,⟨343597383531,412316860312⟩,⟨0,54975581400⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e1078 : MidExclWitness := ⟨⟨621254412441,626378438851⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1078 : middleExcludedW b1078.view e1078 = true := by decide +kernel
theorem c1078 : Cover false b1078 := .exclMid b1078 e1078 rfl ok1078
def b1081 : PackedBox := ⟨⟨412316860125,426060755662⟩,⟨343597383531,412316860312⟩,⟨54975581400,109951162800⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e1081 : MidExclWitness := ⟨⟨621254412441,626378438851⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1081 : middleExcludedW b1081.view e1081 = true := by decide +kernel
theorem c1081 : Cover false b1081 := .exclMid b1081 e1081 rfl ok1081
def b1084 : PackedBox := ⟨⟨426060755662,439804651200⟩,⟨274877906750,343597383531⟩,⟨0,109951162800⟩,⟨(-219902325600),(-109951162800)⟩⟩
private def e1084 : MidExclWitness := ⟨⟨615464667365,621254412477⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1084 : middleExcludedW b1084.view e1084 = true := by decide +kernel
theorem c1084 : Cover false b1084 := .exclMid b1084 e1084 rfl ok1084
def b1087 : PackedBox := ⟨⟨426060755662,439804651200⟩,⟨343597383531,412316860312⟩,⟨0,54975581400⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e1087 : MidExclWitness := ⟨⟨620355854231,625803313958⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1087 : middleExcludedW b1087.view e1087 = true := by decide +kernel
theorem c1087 : Cover false b1087 := .exclMid b1087 e1087 rfl ok1087
def b1090 : PackedBox := ⟨⟨426060755662,439804651200⟩,⟨343597383531,412316860312⟩,⟨54975581400,109951162800⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e1090 : MidExclWitness := ⟨⟨620355854231,625803313958⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1090 : middleExcludedW b1090.view e1090 = true := by decide +kernel
theorem c1090 : Cover false b1090 := .exclMid b1090 e1090 rfl ok1090
def b1140 : PackedBox := ⟨⟨412316860125,426060755662⟩,⟨274877906750,343597383531⟩,⟨109951162800,164926744200⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e1140 : MidExclWitness := ⟨⟨616671956747,622123208351⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1140 : middleExcludedW b1140.view e1140 = true := by decide +kernel
theorem c1140 : Cover false b1140 := .exclMid b1140 e1140 rfl ok1140
def b1143 : PackedBox := ⟨⟨412316860125,426060755662⟩,⟨274877906750,343597383531⟩,⟨164926744200,219902325600⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e1143 : MidExclWitness := ⟨⟨616671956747,622123208351⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1143 : middleExcludedW b1143.view e1143 = true := by decide +kernel
theorem c1143 : Cover false b1143 := .exclMid b1143 e1143 rfl ok1143
def b1153 : PackedBox := ⟨⟨426060755662,439804651200⟩,⟨274877906750,343597383531⟩,⟨109951162800,164926744200⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e1153 : MidExclWitness := ⟨⟨615464667365,621254412477⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1153 : middleExcludedW b1153.view e1153 = true := by decide +kernel
theorem c1153 : Cover false b1153 := .exclMid b1153 e1153 rfl ok1153
def b1156 : PackedBox := ⟨⟨426060755662,439804651200⟩,⟨274877906750,343597383531⟩,⟨164926744200,219902325600⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e1156 : MidExclWitness := ⟨⟨615464667365,621254412477⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1156 : middleExcludedW b1156.view e1156 = true := by decide +kernel
theorem c1156 : Cover false b1156 := .exclMid b1156 e1156 rfl ok1156
def b1339 : PackedBox := ⟨⟨426060755662,439804651200⟩,⟨481036337093,549755813875⟩,⟨164926744200,219902325600⟩,⟨164926744200,219902325600⟩⟩
private def e1339 : MidExclWitness := ⟨⟨630024320235,634803334302⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1339 : middleExcludedW b1339.view e1339 = true := by decide +kernel
theorem c1339 : Cover false b1339 := .exclMid b1339 e1339 rfl ok1339
def b1349 : PackedBox := ⟨⟨412316860125,426060755662⟩,⟨549755813875,618475290656⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e1349 : MidExclWitness := ⟨⟨634803334264,639255829834⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1349 : middleExcludedW b1349.view e1349 = true := by decide +kernel
theorem c1349 : Cover false b1349 := .exclMid b1349 e1349 rfl ok1349
def b1357 : PackedBox := ⟨⟨419188807893,426060755662⟩,⟨549755813875,584115552265⟩,⟨(-164926744200),(-109951162800)⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e1357 : MidExclWitness := ⟨⟨634803334264,637033472124⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1357 : middleExcludedW b1357.view e1357 = true := by decide +kernel
theorem c1357 : Cover false b1357 := .exclMid b1357 e1357 rfl ok1357
def b1374 : PackedBox := ⟨⟨426060755662,439804651200⟩,⟨549755813875,618475290656⟩,⟨(-219902325600),(-164926744200)⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e1374 : MidExclWitness := ⟨⟨634803334263,639546638131⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1374 : middleExcludedW b1374.view e1374 = true := by decide +kernel
theorem c1374 : Cover false b1374 := .exclMid b1374 e1374 rfl ok1374
def b1384 : PackedBox := ⟨⟨432932703431,439804651200⟩,⟨549755813875,584115552265⟩,⟨(-219902325600),(-192414534900)⟩,⟨(-164926744200),(-137438953500)⟩⟩
private def e1384 : MidExclWitness := ⟨⟨634803334263,637179400006⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1384 : middleExcludedW b1384.view e1384 = true := by decide +kernel
theorem c1384 : Cover false b1384 := .exclMid b1384 e1384 rfl ok1384
def b1391 : PackedBox := ⟨⟨426060755662,432932703431⟩,⟨549755813875,584115552265⟩,⟨(-164926744200),(-109951162800)⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e1391 : MidExclWitness := ⟨⟨634803334264,637105861164⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1391 : middleExcludedW b1391.view e1391 = true := by decide +kernel
theorem c1391 : Cover false b1391 := .exclMid b1391 e1391 rfl ok1391
def b1394 : PackedBox := ⟨⟨432932703431,439804651200⟩,⟨549755813875,584115552265⟩,⟨(-164926744200),(-109951162800)⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e1394 : MidExclWitness := ⟨⟨634803334263,637179400006⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1394 : middleExcludedW b1394.view e1394 = true := by decide +kernel
theorem c1394 : Cover false b1394 := .exclMid b1394 e1394 rfl ok1394
def b1407 : PackedBox := ⟨⟨432932703431,439804651200⟩,⟨618475290656,652835029046⟩,⟨(-219902325600),(-192414534900)⟩,⟨(-219902325600),(-164926744200)⟩⟩
private def e1407 : MidExclWitness := ⟨⟨639400096476,641905146339⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1407 : middleExcludedW b1407.view e1407 = true := by decide +kernel
theorem c1407 : Cover false b1407 := .exclMid b1407 e1407 rfl ok1407
def b1536 : PackedBox := ⟨⟨426060755662,439804651200⟩,⟨618475290656,687194767437⟩,⟨(-219902325600),(-164926744200)⟩,⟨164926744200,219902325600⟩⟩
private def e1536 : MidExclWitness := ⟨⟨639255829798,644255020507⟩,⟨1098948533632,1099015704376⟩,⟨1098631666347,1098736649096⟩,⟨1096783565621,1097109275342⟩⟩
private theorem ok1536 : middleExcludedW b1536.view e1536 = true := by decide +kernel
theorem c1536 : Cover false b1536 := .exclMid b1536 e1536 rfl ok1536
def b1565 : PackedBox := ⟨⟨412316860125,426060755662⟩,⟨618475290656,687194767437⟩,⟨(-54975581400),0⟩,⟨164926744200,219902325600⟩⟩
private def e1565 : MidExclWitness := ⟨⟨638974127397,643677526961⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1565 : middleExcludedW b1565.view e1565 = true := by decide +kernel
theorem c1565 : Cover false b1565 := .exclMid b1565 e1565 rfl ok1565
def b1584 : PackedBox := ⟨⟨426060755662,439804651200⟩,⟨618475290656,687194767437⟩,⟨(-54975581400),0⟩,⟨164926744200,219902325600⟩⟩
private def e1584 : MidExclWitness := ⟨⟨639255829798,644255020507⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1584 : middleExcludedW b1584.view e1584 = true := by decide +kernel
theorem c1584 : Cover false b1584 := .exclMid b1584 e1584 rfl ok1584
def b1616 : PackedBox := ⟨⟨412316860125,426060755662⟩,⟨755914244218,824633721000⟩,⟨(-219902325600),(-164926744200)⟩,⟨164926744200,219902325600⟩⟩
private def e1616 : MidExclWitness := ⟨⟨647235088713,652431026387⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1616 : middleExcludedW b1616.view e1616 = true := by decide +kernel
theorem c1616 : Cover false b1616 := .exclMid b1616 e1616 rfl ok1616
def b1619 : PackedBox := ⟨⟨412316860125,426060755662⟩,⟨755914244218,824633721000⟩,⟨(-164926744200),(-109951162800)⟩,⟨164926744200,219902325600⟩⟩
private def e1619 : MidExclWitness := ⟨⟨647235088713,652431026387⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1619 : middleExcludedW b1619.view e1619 = true := by decide +kernel
theorem c1619 : Cover false b1619 := .exclMid b1619 e1619 rfl ok1619
def b1624 : PackedBox := ⟨⟨426060755662,439804651200⟩,⟨687194767437,755914244218⟩,⟨(-219902325600),(-164926744200)⟩,⟨164926744200,219902325600⟩⟩
private def e1624 : MidExclWitness := ⟨⟨643677526927,648929241562⟩,⟨1098948533632,1099015704376⟩,⟨1098631666347,1098736649096⟩,⟨1096783565621,1097109275342⟩⟩
private theorem ok1624 : middleExcludedW b1624.view e1624 = true := by decide +kernel
theorem c1624 : Cover false b1624 := .exclMid b1624 e1624 rfl ok1624
def b1633 : PackedBox := ⟨⟨426060755662,439804651200⟩,⟨755914244218,824633721000⟩,⟨(-219902325600),(-164926744200)⟩,⟨164926744200,219902325600⟩⟩
private def e1633 : MidExclWitness := ⟨⟨648069056049,653570034241⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1633 : middleExcludedW b1633.view e1633 = true := by decide +kernel
theorem c1633 : Cover false b1633 := .exclMid b1633 e1633 rfl ok1633
def b1638 : PackedBox := ⟨⟨426060755662,439804651200⟩,⟨755914244218,824633721000⟩,⟨(-164926744200),(-109951162800)⟩,⟨164926744200,219902325600⟩⟩
private def e1638 : MidExclWitness := ⟨⟨648069056049,653570034241⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1638 : middleExcludedW b1638.view e1638 = true := by decide +kernel
theorem c1638 : Cover false b1638 := .exclMid b1638 e1638 rfl ok1638
def b1668 : PackedBox := ⟨⟨412316860125,426060755662⟩,⟨687194767437,755914244218⟩,⟨(-109951162800),(-54975581400)⟩,⟨164926744200,219902325600⟩⟩
private def e1668 : MidExclWitness := ⟨⟨643117872378,648069056084⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1668 : middleExcludedW b1668.view e1668 = true := by decide +kernel
theorem c1668 : Cover false b1668 := .exclMid b1668 e1668 rfl ok1668
def b1671 : PackedBox := ⟨⟨412316860125,426060755662⟩,⟨687194767437,755914244218⟩,⟨(-54975581400),0⟩,⟨164926744200,219902325600⟩⟩
private def e1671 : MidExclWitness := ⟨⟨643117872378,648069056084⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1671 : middleExcludedW b1671.view e1671 = true := by decide +kernel
theorem c1671 : Cover false b1671 := .exclMid b1671 e1671 rfl ok1671
def b1672 : PackedBox := ⟨⟨412316860125,426060755662⟩,⟨755914244218,824633721000⟩,⟨(-109951162800),0⟩,⟨109951162800,219902325600⟩⟩
private def e1672 : MidExclWitness := ⟨⟨647235088713,652431026387⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1672 : middleExcludedW b1672.view e1672 = true := by decide +kernel
theorem c1672 : Cover false b1672 := .exclMid b1672 e1672 rfl ok1672
def b1679 : PackedBox := ⟨⟨426060755662,439804651200⟩,⟨687194767437,755914244218⟩,⟨(-109951162800),(-54975581400)⟩,⟨164926744200,219902325600⟩⟩
private def e1679 : MidExclWitness := ⟨⟨643677526927,648929241562⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1679 : middleExcludedW b1679.view e1679 = true := by decide +kernel
theorem c1679 : Cover false b1679 := .exclMid b1679 e1679 rfl ok1679
def b1684 : PackedBox := ⟨⟨426060755662,439804651200⟩,⟨687194767437,755914244218⟩,⟨(-54975581400),0⟩,⟨164926744200,219902325600⟩⟩
private def e1684 : MidExclWitness := ⟨⟨643677526927,648929241562⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1684 : middleExcludedW b1684.view e1684 = true := by decide +kernel
theorem c1684 : Cover false b1684 := .exclMid b1684 e1684 rfl ok1684
def b1685 : PackedBox := ⟨⟨426060755662,439804651200⟩,⟨755914244218,824633721000⟩,⟨(-109951162800),0⟩,⟨109951162800,219902325600⟩⟩
private def e1685 : MidExclWitness := ⟨⟨648069056049,653570034241⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1685 : middleExcludedW b1685.view e1685 = true := by decide +kernel
theorem c1685 : Cover false b1685 := .exclMid b1685 e1685 rfl ok1685
def b1744 : PackedBox := ⟨⟨412316860125,426060755662⟩,⟨549755813875,618475290656⟩,⟨54975581400,109951162800⟩,⟨164926744200,219902325600⟩⟩
private def e1744 : MidExclWitness := ⟨⟨634803334264,639255829834⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1744 : middleExcludedW b1744.view e1744 = true := by decide +kernel
theorem c1744 : Cover false b1744 := .exclMid b1744 e1744 rfl ok1744
def b1748 : PackedBox := ⟨⟨412316860125,426060755662⟩,⟨618475290656,687194767437⟩,⟨0,54975581400⟩,⟨164926744200,219902325600⟩⟩
private def e1748 : MidExclWitness := ⟨⟨638974127397,643677526961⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1748 : middleExcludedW b1748.view e1748 = true := by decide +kernel
theorem c1748 : Cover false b1748 := .exclMid b1748 e1748 rfl ok1748
def b1749 : PackedBox := ⟨⟨412316860125,426060755662⟩,⟨618475290656,687194767437⟩,⟨54975581400,109951162800⟩,⟨109951162800,219902325600⟩⟩
private def e1749 : MidExclWitness := ⟨⟨638974127397,643677526961⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1749 : middleExcludedW b1749.view e1749 = true := by decide +kernel
theorem c1749 : Cover false b1749 := .exclMid b1749 e1749 rfl ok1749
def b1759 : PackedBox := ⟨⟨426060755662,439804651200⟩,⟨549755813875,618475290656⟩,⟨54975581400,109951162800⟩,⟨164926744200,219902325600⟩⟩
private def e1759 : MidExclWitness := ⟨⟨634803334263,639546638131⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1759 : middleExcludedW b1759.view e1759 = true := by decide +kernel
theorem c1759 : Cover false b1759 := .exclMid b1759 e1759 rfl ok1759
def b1763 : PackedBox := ⟨⟨426060755662,439804651200⟩,⟨618475290656,687194767437⟩,⟨0,54975581400⟩,⟨164926744200,219902325600⟩⟩
private def e1763 : MidExclWitness := ⟨⟨639255829798,644255020507⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1763 : middleExcludedW b1763.view e1763 = true := by decide +kernel
theorem c1763 : Cover false b1763 := .exclMid b1763 e1763 rfl ok1763
def b1764 : PackedBox := ⟨⟨426060755662,439804651200⟩,⟨618475290656,687194767437⟩,⟨54975581400,109951162800⟩,⟨109951162800,219902325600⟩⟩
private def e1764 : MidExclWitness := ⟨⟨639255829798,644255020507⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1764 : middleExcludedW b1764.view e1764 = true := by decide +kernel
theorem c1764 : Cover false b1764 := .exclMid b1764 e1764 rfl ok1764
def b1776 : PackedBox := ⟨⟨412316860125,426060755662⟩,⟨549755813875,618475290656⟩,⟨109951162800,164926744200⟩,⟨164926744200,219902325600⟩⟩
private def e1776 : MidExclWitness := ⟨⟨634803334264,639255829834⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1776 : middleExcludedW b1776.view e1776 = true := by decide +kernel
theorem c1776 : Cover false b1776 := .exclMid b1776 e1776 rfl ok1776
def b1777 : PackedBox := ⟨⟨412316860125,426060755662⟩,⟨549755813875,618475290656⟩,⟨164926744200,219902325600⟩,⟨109951162800,219902325600⟩⟩
private def e1777 : MidExclWitness := ⟨⟨634803334264,639255829834⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1777 : middleExcludedW b1777.view e1777 = true := by decide +kernel
theorem c1777 : Cover false b1777 := .exclMid b1777 e1777 rfl ok1777
def b1778 : PackedBox := ⟨⟨412316860125,426060755662⟩,⟨618475290656,687194767437⟩,⟨109951162800,219902325600⟩,⟨109951162800,219902325600⟩⟩
private def e1778 : MidExclWitness := ⟨⟨638974127397,643677526961⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1778 : middleExcludedW b1778.view e1778 = true := by decide +kernel
theorem c1778 : Cover false b1778 := .exclMid b1778 e1778 rfl ok1778
def b1783 : PackedBox := ⟨⟨426060755662,439804651200⟩,⟨549755813875,618475290656⟩,⟨109951162800,164926744200⟩,⟨164926744200,219902325600⟩⟩
private def e1783 : MidExclWitness := ⟨⟨634803334263,639546638131⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1783 : middleExcludedW b1783.view e1783 = true := by decide +kernel
theorem c1783 : Cover false b1783 := .exclMid b1783 e1783 rfl ok1783
def b1784 : PackedBox := ⟨⟨426060755662,439804651200⟩,⟨549755813875,618475290656⟩,⟨164926744200,219902325600⟩,⟨109951162800,219902325600⟩⟩
private def e1784 : MidExclWitness := ⟨⟨634803334263,639546638131⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1784 : middleExcludedW b1784.view e1784 = true := by decide +kernel
theorem c1784 : Cover false b1784 := .exclMid b1784 e1784 rfl ok1784
def b1785 : PackedBox := ⟨⟨426060755662,439804651200⟩,⟨618475290656,687194767437⟩,⟨109951162800,219902325600⟩,⟨109951162800,219902325600⟩⟩
private def e1785 : MidExclWitness := ⟨⟨639255829798,644255020507⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1785 : middleExcludedW b1785.view e1785 = true := by decide +kernel
theorem c1785 : Cover false b1785 := .exclMid b1785 e1785 rfl ok1785
def b1803 : PackedBox := ⟨⟨426060755662,439804651200⟩,⟨755914244218,824633721000⟩,⟨0,54975581400⟩,⟨54975581400,109951162800⟩⟩
private def e1803 : MidExclWitness := ⟨⟨648069056049,653570034241⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1803 : middleExcludedW b1803.view e1803 = true := by decide +kernel
theorem c1803 : Cover false b1803 := .exclMid b1803 e1803 rfl ok1803
def b1806 : PackedBox := ⟨⟨426060755662,439804651200⟩,⟨755914244218,824633721000⟩,⟨54975581400,109951162800⟩,⟨54975581400,109951162800⟩⟩
private def e1806 : MidExclWitness := ⟨⟨648069056049,653570034241⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1806 : middleExcludedW b1806.view e1806 = true := by decide +kernel
theorem c1806 : Cover false b1806 := .exclMid b1806 e1806 rfl ok1806
def b1807 : PackedBox := ⟨⟨412316860125,439804651200⟩,⟨687194767437,824633721000⟩,⟨0,109951162800⟩,⟨109951162800,219902325600⟩⟩
private def e1807 : MidExclWitness := ⟨⟨643117872378,653570034241⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1807 : middleExcludedW b1807.view e1807 = true := by decide +kernel
theorem c1807 : Cover false b1807 := .exclMid b1807 e1807 rfl ok1807
def b1812 : PackedBox := ⟨⟨412316860125,426060755662⟩,⟨755914244218,824633721000⟩,⟨109951162800,219902325600⟩,⟨0,109951162800⟩⟩
private def e1812 : MidExclWitness := ⟨⟨647235088713,652431026387⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1812 : middleExcludedW b1812.view e1812 = true := by decide +kernel
theorem c1812 : Cover false b1812 := .exclMid b1812 e1812 rfl ok1812
def b1817 : PackedBox := ⟨⟨426060755662,439804651200⟩,⟨755914244218,824633721000⟩,⟨109951162800,219902325600⟩,⟨0,109951162800⟩⟩
private def e1817 : MidExclWitness := ⟨⟨648069056049,653570034241⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1817 : middleExcludedW b1817.view e1817 = true := by decide +kernel
theorem c1817 : Cover false b1817 := .exclMid b1817 e1817 rfl ok1817
def b1818 : PackedBox := ⟨⟨412316860125,439804651200⟩,⟨687194767437,824633721000⟩,⟨109951162800,219902325600⟩,⟨109951162800,219902325600⟩⟩
private def e1818 : MidExclWitness := ⟨⟨643117872378,653570034241⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
private theorem ok1818 : middleExcludedW b1818.view e1818 = true := by decide +kernel
theorem c1818 : Cover false b1818 := .exclMid b1818 e1818 rfl ok1818
end Sphere.Proofs.M721Work.TickForce.FastCover.Mid11

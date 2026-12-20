# 数值结论与外部输入

每项只陈述下游要用的数学事实。点开编号可核对 Lean 原式和符号定义。程序路径相对[论文附件](论文全文/cert/)。程序中的网格、方向表、舍入精度都可以替换，判断依据是它覆盖的参数域和最终证明的不等式。

## 四项规模最大的复核

七点使用一个固定点的镜面对称坐标，记混合二阶矩为 $Q=2md-ah-2bk$。[坐标和两块闭域](formal/SphereTasks/Part7.lean#L104) 中的 `sevenRegion` 取两块的并，最后一个参数只改变第二块的 $b$ 上界。

- **M712**　若有序七点构型在配对运动下驻定，能量不超过参照构型，则参数落在这两块闭域内，第二块取 $b≤0.28$。核对程序时要看它是否同时用了这两条必要条件，并保留全部边的重数。
- **M714**　在上述范围内，若 $d≥0$、$k≥0$、$h+k>0$ 且 $Q≤0$，则构型不可能配对驻定。特别要检查 $Q=0$。
- **M715**　第二块放宽到 $b≤0.30$。若 $d>0$、$h<2k$ 且 $Q>0$，则对每种给定的镜面配对，都存在保持该配对的曲线，使能量在起点的导数严格为正。比较程序输出时，各项必须沿同一个可行速度取导数。
- **M733**　八点采用两个固定点的镜面坐标。在 `twoNarrow` 内，若最大内积严格大于 $0.280$，且属于 `twoMid` 的区域 I 或 II，则镜面驻定推出 $h=k=d=0$。区域 III 另由 M734 处理。

前三条对满足 `ShiftSeries` 的函数成立，第四条用 `Spectrum`。核对浮点程序时，若它只在网格中心取值，就只检验了这些样点。要把结论推广到整盒，需核对盒内变化和舍入误差是否小于判号余量。严格不等式的余量跨过零时，应查看该盒的细分或解析处理。

## 逐项接口

### [M324](formal/SphereTasks/Part3.lean#L230)　六类图的全域邻域覆盖

seven/search7.cpp、seven/local7.py，§4.2、D.6 · [证明](formal/SphereProofs/M324.lean) · [验收](formal/SphereChecks/M324.lean) · [符号表](formal/任务卡/M324.md)

```lean
def M324 : Prop :=
  ∀ X : Points 7, design7 X → MaxLe X qRef → nearRef X

-- verifiedM324 : M321 → M302 → M320 → M324
```

### [M341](formal/SphereTasks/Part3.lean#L376)　最大四点和远离等号时的排除

mirror/design/cover.cpp、mirror/design/proof.tree，§4.4.6、D.8.1 · [证明](formal/SphereProofs/M341.lean) · [验收](formal/SphereChecks/M341.lean) · [符号表](formal/任务卡/M341.md)

```lean
def M341 : Prop :=
  ∀ X h, capped8 X → bestHeight X h → ¬(1/20 ≤ 1-h ∧ 1-h ≤ 1/4)

-- verifiedM341 : M336 → M337 → M338 → M339 → M340 → M341
```

### [M342](formal/SphereTasks/Part3.lean#L380)　接近等号时的四个闭区间

mirror/design/cover.cpp（-DCHECK_NEAR）、mirror/design/near.tree，§4.4.7、D.8.1 · [证明](formal/SphereProofs/M342.lean) · [验收](formal/SphereChecks/M342.lean) · [符号表](formal/任务卡/M342.md)

```lean
def M342 : Prop :=
  ∀ X h, capped8 X → bestHeight X h → ¬(1/100 ≤ 1-h ∧ 1-h ≤ 1/20)

-- verifiedM342 : M336 → M337 → M338 → M339 → M340 → M342
```

### [M409](formal/SphereTasks/Part4.lean#L126)　排序与球冠两表的逐次比较

exclude/profile.py，§5.4 命题 5.2、D.3 · [证明](formal/SphereProofs/M409.lean) · [验收](formal/SphereChecks/M409.lean) · [符号表](formal/任务卡/M409.md)

```lean
def M409 : Prop :=
  (∀ X : Points 7, UnitPoints X → ¬profileOK X → winsPowers X ring7) ∧
  (∀ X : Points 8, UnitPoints X → ¬profileOK X → winsPowers X qEight)

-- verifiedM409 : M405 → M407 → M408 → M121 → M122 → M409
```

### [M412](formal/SphereTasks/Part4.lean#L154)　最大边的相邻边与有限阶下界

mirror/means/check.py、mirror/means/extra.py，§5.4.1–5.4.2 · [证明](formal/SphereProofs/M412.lean) · [验收](formal/SphereChecks/M412.lean) · [符号表](formal/任务卡/M412.md)

```lean
def M412 : Prop :=
  ∀ X : Points 8, Configuration X → ∀ k, missesFront X k → ∀ j : Fin 14,
    let p := j.val+3
    frontData k j / 100000 ≤ (shiftSum X p - shiftSum qEight p)/(1.53 : ℝ)^p

-- verifiedM412 : M408 → M405 → M121 → M122 → M412
```

### [M435](formal/SphereTasks/Part4.lean#L372)　对跖构型的有限阶间隙比较

exclude/antipode.cpp，§6.2 式 (6.1)、D.3 · [证明](formal/SphereProofs/M435.lean) · [验收](formal/SphereChecks/M435.lean) · [符号表](formal/任务卡/M435.md)

```lean
def M435 : Prop :=
  ∀ (j : Fin 16) (q r x : ℝ), q ∈ Set.Icc 0 1 → r ∈ Set.Icc 0 1 → 0 ≤ x →
    let k := j.val+4
    let R := remPower k (3/4) (-39/50) (13/50)
    let B := fun t => R (Real.sqrt t)+R (-Real.sqrt t)
    (remSum8 k (-39/50) (13/50) - R (-1))/6 <
      (B q+B r)/2+R (max (13/50) (gapBase q r x-Real.sqrt (q*r)))+antiSlope j/1000*(x-1/3)

-- verifiedM435 : M407 → M435
```

### [M436](formal/SphereTasks/Part4.lean#L381)　对跖构型二十次的支撑不等式

exclude/antipode.cpp，§6.2 式 (6.2)、D.3 · [证明](formal/SphereProofs/M436.lean) · [验收](formal/SphereChecks/M436.lean) · [符号表](formal/任务卡/M436.md)

```lean
def M436 : Prop :=
  ∀ a x : ℝ, a ∈ Set.Icc 0 (1/2) → 0 ≤ x →
    2 ≤ (3*(1+a)/4)^20 + (3*(1-a^2)*(1+Real.cos (Real.pi*x))/4)^20 +
      20*Real.pi/Real.sqrt 3*(x-1/3)

-- verifiedM436 : M436
```

### [M438](formal/SphereTasks/Part4.lean#L397)　无固定点镜面的有限阶支撑

exclude/mirror.cpp，§6.3 式 (6.3)、D.3 · [证明](formal/SphereProofs/M438.lean) · [验收](formal/SphereChecks/M438.lean) · [符号表](formal/任务卡/M438.md)

```lean
def M438 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 23 → ∃ a b s q₀ : ℝ, -1 ≤ a ∧ a < b ∧ b < 1 ∧
    cubicPositive k a b ∧ 0 < s ∧ q₀ ∈ Set.Icc 0 1 ∧
    (0 < q₀ → normalizedJ k < (3*(1-q₀)/2)^k) ∧
    ∀ q r x, q ∈ Set.Icc q₀ 1 → r ∈ Set.Icc q₀ 1 → 0 ≤ x →
      let R := remPower k (3/4) a b
      remSum8 k a b/4 < (R (1-2*q)+R (1-2*r))/2 +
        2*R (gapBase q r x+Real.sqrt (q*r))+2*R (gapBase q r x-Real.sqrt (q*r))+s*(x-1/2)

-- verifiedM438 : M407 → M438
```

### [M439](formal/SphereTasks/Part4.lean#L407)　无固定点镜面的二十四次支撑

exclude/mirror.cpp，§6.3 式 (6.4)、D.3 · [证明](formal/SphereProofs/M439.lean) · [验收](formal/SphereChecks/M439.lean) · [符号表](formal/任务卡/M439.md)

```lean
def M439 : Prop :=
  ∀ q r x : ℝ, q ∈ Set.Icc 0.26 1 → r ∈ Set.Icc 0.26 1 → 0 ≤ x →
    3 ≤ ((3*(1-q)/2)^24+(3*(1-r)/2)^24)/2 +
      2*(3*(1+gapBase q r x+Real.sqrt (q*r))/4)^24+24*Real.pi*(x-1/2)

-- verifiedM439 : M439
```

### [M448](formal/SphereTasks/Part4.lean#L479)　七点两三角环的同侧和外围排除

exclude/latitudes.py，§6.5、D.3 · [证明](formal/SphereProofs/M448.lean) · [验收](formal/SphereChecks/M448.lean) · [符号表](formal/任务卡/M448.md)

```lean
def M448 : Prop :=
  ∀ a b : ℝ, |a| < 1 → |b| < 1 → ¬wideRingBox a (-b) → ¬wideRingBox b (-a) →
    winsPowers (triangles7 a b (Real.pi/3)) ring7

-- verifiedM448 : M405 → M121 → M122 → M448
```

### [M449](formal/SphereTasks/Part4.lean#L484)　三角环驻点的高度矩形

exclude/force.py，§6.5、D.3 · [证明](formal/SphereProofs/M449.lean) · [验收](formal/SphereChecks/M449.lean) · [符号表](formal/任务卡/M449.md)

```lean
def M449 : Prop :=
  ∀ f a b, Spectrum f → wideRingBox a b → ringStationary f a b →
    0.21 < a ∧ a < 0.31 ∧ 0.58 < b ∧ b < 0.69

-- verifiedM449 : M401 → M449
```

### [M451](formal/SphereTasks/Part4.lean#L494)　两个高度方向的逐次曲率

exclude/convexity.py，§6.5、D.3 · [证明](formal/SphereProofs/M451.lean) · [验收](formal/SphereChecks/M451.lean) · [符号表](formal/任务卡/M451.md)

```lean
def M451 : Prop :=
  ∀ a b u v, ringBox a b → (∃ x, firstRingRoot x ∧ x ≤ a) → (u : ℝ) ≠ 0 ∨ v ≠ 0 →
    0 ≤ ringCurvature (fun t => 1+t) a b u v ∧ ∀ k : ℕ, 2 ≤ k →
      0 < ringCurvature (fun t => (1+t)^k) a b u v

-- verifiedM451 : M451
```

### [M521](formal/SphereTasks/Part5.lean#L260)　七点编码处两种乘子在正半轴严格为正

near/near.py（七点乘子与 cover），§8.2、D.4.2 · [证明](formal/SphereProofs/M521.lean) · [验收](formal/SphereChecks/M521.lean) · [符号表](formal/任务卡/M521.md)

```lean
def M521 : Prop :=
  ∀ s : ℝ, 0 < s → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ v, Tangent optSeven v → sevenForce s v a b = 0

-- verifiedM521 : M517 → M125 → M521
```

### [M523](formal/SphereTasks/Part5.lean#L284)　七点二阶选择的唯一临界指数

near/near.py（edges7、one_root、cubic-minus-3quadratic），§8.3、D.4.2–D.4.3 · [证明](formal/SphereProofs/M523.lean) · [验收](formal/SphereChecks/M523.lean) · [符号表](formal/任务卡/M523.md)

```lean
def M523 : Prop :=
  3.6015637 < sevenThreshold ∧ sevenThreshold < 3.6015639 ∧
    0 < deriv (fun s => sevenCoef 2 s codeM) sevenThreshold ∧
    ∀ s : ℝ, 0 < s →
      (sevenCoef 2 s codeM < 0 ↔ s < sevenThreshold) ∧
      (sevenCoef 2 s codeM = 0 ↔ s = sevenThreshold) ∧
      3 * sevenCoef 2 s codeM < sevenCoef 3 s codeM

-- verifiedM523 : M517 → M523
```

### [M524](formal/SphereTasks/Part5.lean#L293)　七点临界三次项与混合势反向选择

near/near.py（edges7、纯临界与混合系数），§8.3、D.4.3 · [证明](formal/SphereProofs/M524.lean) · [验收](formal/SphereChecks/M524.lean) · [符号表](formal/任务卡/M524.md)

```lean
def M524 : Prop :=
  let a := sevenThreshold
  let w := -(sevenCoef 2 (1/10) codeM) / sevenCoef 2 20 codeM
  15.24681 < Real.exp (-codeM*a)*sevenXi a ∧ Real.exp (-codeM*a)*sevenXi a < 15.24685 ∧
    0 < w ∧ sevenCoef 2 (1/10) codeM + w * sevenCoef 2 20 codeM = 0 ∧
    Real.exp (-codeM/10) * (sevenXi (1/10) + w * sevenXi 20) < -97.8574

-- verifiedM524 : M523 → M524
```

### [M528](formal/SphereTasks/Part5.lean#L322)　七点两个不同极小类在有限指数处共存

第 5 章内嵌数值论证 · [证明](formal/SphereProofs/M528.lean) · [验收](formal/SphereChecks/M528.lean) · [符号表](formal/任务卡/M528.md)

```lean
def M528 : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ H in atTop,
    ∃ (s : ℝ) (X Y : Points 7), 0 < s ∧ s < H ∧
      let f := cappedPot (softExp s) (codeM+δ) c H
      Minimum (dot f) X ∧ Minimum (dot f) Y ∧ shape X ≠ shape Y ∧
        HasType X C3v [1,3,3] ∧ HasType Y Cs [1,1,1,2,2]

-- verifiedM528 : M507 → M509 → M512 → M518 → M520 → M521 → M523 → M524 → M525 → M526 → M527 → M528
```

### [M529](formal/SphereTasks/Part5.lean#L330)　七点两支的有限罚项与唯一性

第 5 章内嵌数值论证 · [证明](formal/SphereProofs/M529.lean) · [验收](formal/SphereChecks/M529.lean) · [符号表](formal/任务卡/M529.md)

```lean
def M529 : Prop :=
  ∀ s c : ℝ, 0 < s → 0 < c → ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ H in atTop,
    ∃ X : Points 7, regularMin (cappedPot (softExp s) (codeM+δ) c H) X ∧
      (if s < sevenThreshold then HasType X Cs [1,1,1,2,2] else HasType X C3v [1,3,3])

-- verifiedM529 : M501 → M507 → M509 → M512 → M521 → M523 → M524 → M526 → M527 → M529
```

### [M536](formal/SphereTasks/Part5.lean#L405)　两个八点临界指数的唯一性

near/near.py（exact8、one_root），§8.4、D.4.2 · [证明](formal/SphereProofs/M536.lean) · [验收](formal/SphereChecks/M536.lean) · [符号表](formal/任务卡/M536.md)

```lean
def M536 : Prop :=
  1.4344626 < eightT1 ∧ eightT1 < 1.4344628 ∧ 2.4421840 < eightT2 ∧ eightT2 < 2.4421842 ∧
    0 < deriv eightSigma eightT1 ∧ 0 < deriv eightAlpha eightT2 ∧
    ∀ s : ℝ, 0 < s →
      (eightSigma s < 0 ↔ s < eightT1) ∧ (eightSigma s = 0 ↔ s = eightT1) ∧
      (eightAlpha s < 0 ↔ s < eightT2) ∧ (eightAlpha s = 0 ↔ s = eightT2)

-- verifiedM536 : M535 → M536
```

### [M540](formal/SphereTasks/Part5.lean#L466)　八点曲线的二次与四次系数

near/near.py（coeff、混合权重），§8.6、D.4.3 · [证明](formal/SphereProofs/M540.lean) · [验收](formal/SphereChecks/M540.lean) · [符号表](formal/任务卡/M540.md)

```lean
def M540 : Prop :=
  -0.035411 < curveCoef 2 (1/10) ∧ curveCoef 2 (1/10) < -0.035410 ∧
    0.35606 < curveCoef 4 (1/10) ∧ curveCoef 4 (1/10) < 0.35607 ∧
    5107.71 < curveCoef 2 20 ∧ curveCoef 2 20 < 5107.72 ∧
    34818.29 < curveCoef 4 20 ∧ curveCoef 4 20 < 34818.30 ∧
    -3.77725 < curveCoef 4 eightT1 ∧ curveCoef 4 eightT1 < -3.77723 ∧
    0 < mixW0 ∧ 0.59745 < curveCoef 4 (1/10) + mixW0 * curveCoef 4 20 ∧
    eightAlpha (1/10) + mixW0 * eightAlpha 20 < -0.14286

-- verifiedM540 : M536 → M538 → M540
```

### [M546](formal/SphereTasks/Part5.lean#L538)　八点第二临界指数的偏移与四次系数

near/near.py（edges8、quartic、A_M 与 A_s），§8.7、D.4.3 · [证明](formal/SphereProofs/M546.lean) · [验收](formal/SphereChecks/M546.lean) · [符号表](formal/任务卡/M546.md)

```lean
def M546 : Prop :=
  let f := softExp eightT2
  let a := deriv (heightCoef f) codeQ
  let b := deriv (fun s => heightCoef (softExp s) codeQ) eightT2
  let ab := quarticData f
  0 < a ∧ 0 < b ∧ -44.9790 < -a/b ∧ -a/b < -44.9789 ∧
    -0.78840 < ab.1 ∧ ab.1 < -0.78838 ∧ 7.11667 < ab.2 ∧ ab.2 < 7.11669

-- verifiedM546 : M536 → M546
```

### [M547](formal/SphereTasks/Part5.lean#L547)　两组混合谱改变四次项的符号

near/near.py（quartic、cancellation fraction），§8.7、D.4.3 · [证明](formal/SphereProofs/M547.lean) · [验收](formal/SphereChecks/M547.lean) · [符号表](formal/任务卡/M547.md)

```lean
def M547 : Prop :=
  (∀ p : ℝ, 0 < p → p < 1 → FiniteSpectrum (criticalMix p) 3 ∧
    heightCoef (criticalMix p) codeQ = 0) ∧
  (let a := quarticData (criticalMix (1/20))
   0.34198 < a.1 ∧ a.1 < 0.34199 ∧ 1.11095 < a.2 ∧ a.2 < 1.11096) ∧
  (let a := quarticData (criticalMix (1/5))
   1.28404 < a.1 ∧ a.1 < 1.28405 ∧ 2.36729 < a.2 ∧ a.2 < 2.36730)

-- verifiedM547 : M535 → M547
```

### [M559](formal/SphereTasks/Part5.lean#L650)　对数极小者的十三维二次型

near/near.py（log_check），§8.9、D.4.4 · [证明](formal/SphereProofs/M559.lean) · [验收](formal/SphereChecks/M559.lean) · [符号表](formal/任务卡/M559.md)

```lean
def M559 : Prop :=
  Nondegenerate (rieszNormal 0) (antiprism logHeight)

-- verifiedM559 : M125 → M558 → M559
```

### [M593](formal/SphereTasks/Part5C.lean#L15)　八点对数势的全局比较与刚性

八点外部库 ThomsonCompact · [证明](formal/SphereProofs/M593.lean) · [验收](formal/SphereChecks/M593.lean) · [符号表](formal/任务卡/M593.md)

```lean
def M593 : Prop := ∀ h, bestRieszHeight 0 h → ∀ X : Points 8, Configuration X →
  Energy (dot (rieszNormal 0)) (antiprism h) ≤ Energy (dot (rieszNormal 0)) X ∧
  (Energy (dot (rieszNormal 0)) (antiprism h) = Energy (dot (rieszNormal 0)) X →
    shape X = shape (antiprism h))

-- verifiedM593 : M593
```

### [M594](formal/SphereTasks/Part5C.lean#L21)　八点正 Riesz 指数的全局能量下界

八点外部库 ThomsonCompact · [证明](formal/SphereProofs/M594.lean) · [验收](formal/SphereChecks/M594.lean) · [符号表](formal/任务卡/M594.md)

```lean
def M594 : Prop := ∀ p h, 0 < p → bestRieszHeight p h → ∀ X : Points 8, Configuration X →
  Energy (dot (rieszNormal p)) (antiprism h) ≤ Energy (dot (rieszNormal p)) X

-- verifiedM594 : M594
```

### [M595](formal/SphereTasks/Part5C.lean#L25)　八点正 Riesz 指数的等号构型

八点外部库 ThomsonCompact · [证明](formal/SphereProofs/M595.lean) · [验收](formal/SphereChecks/M595.lean) · [符号表](formal/任务卡/M595.md)

```lean
def M595 : Prop := ∀ p h, 0 < p → bestRieszHeight p h → ∀ X : Points 8, Configuration X →
  Energy (dot (rieszNormal p)) (antiprism h) = Energy (dot (rieszNormal p)) X →
    shape X = shape (antiprism h)

-- verifiedM595 : M594 → M101 → M595
```

### [M603](formal/SphereTasks/Part6.lean#L45)　没有极负内积时的逆平方严格下界

seven/riesz/proof.py、seven/riesz/cert_case1_riesz2.json，§9.1.2、D.5 · [证明](formal/SphereProofs/M603.lean) · [验收](formal/SphereChecks/M603.lean) · [符号表](formal/任务卡/M603.md)

```lean
def M603 : Prop :=
  ∀ X : Points 7, Configuration X → (∀ t ∈ InnerValues X, -(9:ℝ)/10 ≤ t) →
    41/4 + 140737488355/140737488355328 ≤ Energy (dot rieszTwo) X

-- verifiedM603 : M601 → M603
```

### [M604](formal/SphereTasks/Part6.lean#L50)　最小内积的五个中间闭区间

seven/riesz/proof.py、seven/riesz/cert_slab_99_98_riesz2.json、seven/riesz/cert_slab_98_96_riesz2.json、seven/riesz/cert_slab_96_94_riesz2.json、seven/riesz/cert_slab_94_93_riesz2.json、seven/riesz/cert_slab_93_90_riesz2.json，§9.1.3–9.1.4、D.5 · [证明](formal/SphereProofs/M604.lean) · [验收](formal/SphereChecks/M604.lean) · [符号表](formal/任务卡/M604.md)

```lean
def M604 : Prop :=
  ∀ X : Points 7, Configuration X → leastPair X (-99/100) (-9/10) →
    41/4 < Energy (dot rieszTwo) X

-- verifiedM604 : M601 → M604
```

### [M605](formal/SphereTasks/Part6.lean#L61)　近对跖区间的下界及等号约束

seven/riesz/proof.py、seven/riesz/cert_cap_riesz2_D12.json，§9.1.3–9.1.4、D.5 · [证明](formal/SphereProofs/M605.lean) · [验收](formal/SphereChecks/M605.lean) · [符号表](formal/任务卡/M605.md)

```lean
def M605 : Prop :=
  ∀ X : Points 7, Configuration X → leastPair X (-1) (-99/100) →
    41/4 ≤ Energy (dot rieszTwo) X ∧
    (Energy (dot rieszTwo) X = 41/4 → pentEqualities X)

-- verifiedM605 : M601 → M605
```

### [M614](formal/SphereTasks/Part6.lean#L174)　两条固定射线的十阶系数差

seven/series.py、seven/interval112.py，§9.2.3、D.6 · [证明](formal/SphereProofs/M614.lean) · [验收](formal/SphereChecks/M614.lean) · [符号表](formal/任务卡/M614.md)

```lean
def M614 : Prop :=
  (∀ W P, reducedPent invOne W P → 45966 < 2*phaseDer P 1 ∧ 2*phaseDer P 1 < 45967) ∧
  (∃ W P, reducedPent (fun t => -Real.log (1-t)) W P ∧
    12345 < 2*phaseDer P 1 ∧ 2*phaseDer P 1 < 12346)

-- verifiedM614 : M610 → M612 → M614
```

### [M630](formal/SphereTasks/Part6.lean#L319)　半转构型的三条投影直线与能量界

seven/halfturn.cpp、seven/witness.py，§9.5.2、D.6 · [证明](formal/SphereProofs/M630.lean) · [验收](formal/SphereChecks/M630.lean) · [符号表](formal/任务卡/M630.md)

```lean
def M630 : Prop :=
  ∀ X : Points 7, Configuration X → MaxLe X sevenCut → sevenHalf X →
    sevenBudget < Energy (dot softSeven) X

-- verifiedM630 : M630
```

### [M631](formal/SphereTasks/Part6.lean#L324)　三固定点镜面的低指数能量界

seven/mirror.cpp（参数 2）、seven/witness.py，§9.5.3–9.5.4、D.6 · [证明](formal/SphereProofs/M631.lean) · [验收](formal/SphereChecks/M631.lean) · [符号表](formal/任务卡/M631.md)

```lean
def M631 : Prop :=
  ∀ X : Points 7, Configuration X → MaxLe X sevenCut → sevenThree X →
    sevenBudget < Energy (dot softSeven) X

-- verifiedM631 : M631
```

### [M633](formal/SphereTasks/Part6.lean#L332)　七点必有一条极负内积边

seven/coeff.json、seven/make.py、seven/bern.cpp，§9.6.3、D.6 · [证明](formal/SphereProofs/M633.lean) · [验收](formal/SphereChecks/M633.lean) · [符号表](formal/任务卡/M633.md)

```lean
def M633 : Prop :=
  ∀ X : Points 7, Configuration X → MaxLe X sevenCut →
    ∃ i j : Fin 7, i < j ∧ ⟪X i,X j⟫ < -391/500

-- verifiedM633 : M602 → M633
```

### [M636](formal/SphereTasks/Part6B.lean#L17)　库仑势在所有边内积不小于负十分之九时的严格界

[七点库仑势源码](https://github.com/huwngtran/thomson-n7-lean/blob/25f2fa53119273458cfbb3c4230904bffdd61e53/formal/lean/ThomsonN7/Solution.lean#L10495) 的 `Case1.case1_margin` · [证明](formal/SphereProofs/M636.lean) · [验收](formal/SphereChecks/M636.lean) · [符号表](formal/任务卡/M636.md)

```lean
def M636 : Prop :=
  ∀ X : Points 7, Configuration X → (∀ t ∈ InnerValues X, -9/10 ≤ t) →
    Energy (dot (rieszFamily 1)) bipyramid < Energy (dot (rieszFamily 1)) X

-- verifiedM636 : M636
```

### [M637](formal/SphereTasks/Part6B.lean#L22)　库仑势最小内积的五个中间区间

[七点库仑势分段记录](https://github.com/huwngtran/thomson-n7-lean/blob/25f2fa53119273458cfbb3c4230904bffdd61e53/info/THEOREM_MAP.md) 的 `Final.hslab` 与 `slabSpec_sound` · [证明](formal/SphereProofs/M637.lean) · [验收](formal/SphereChecks/M637.lean) · [符号表](formal/任务卡/M637.md)

```lean
def M637 : Prop :=
  ∀ X : Points 7, Configuration X → (∀ t ∈ InnerValues X, -99/100 ≤ t) →
    (∃ t ∈ InnerValues X, t ≤ -9/10) →
    Energy (dot (rieszFamily 1)) bipyramid < Energy (dot (rieszFamily 1)) X

-- verifiedM637 : M637
```

### [M638](formal/SphereTasks/Part6B.lean#L28)　库仑势近对跖区域的定位和局部唯一性

[七点库仑势近对跖证明](https://github.com/huwngtran/thomson-n7-lean/blob/25f2fa53119273458cfbb3c4230904bffdd61e53/info/THEOREM_MAP.md) 的 `Final.hcap`、`capSpec_sound` 与 `Reg.pent_local_min` · [证明](formal/SphereProofs/M638.lean) · [验收](formal/SphereChecks/M638.lean) · [符号表](formal/任务卡/M638.md)

```lean
def M638 : Prop :=
  Configuration bipyramid ∧
  ∀ X : Points 7, Configuration X → (∃ t ∈ InnerValues X, t ≤ -99/100) →
    Energy (dot (rieszFamily 1)) bipyramid ≤ Energy (dot (rieszFamily 1)) X ∧
    (Energy (dot (rieszFamily 1)) X = Energy (dot (rieszFamily 1)) bipyramid →
      shape X = shape bipyramid)

-- verifiedM638 : M638
```

### [M703](formal/SphereTasks/Part7.lean#L48)　最大内积至少五分之二时的统一幂和比较

restrictions/adaptive49.cpp（200000 40），§10.1.2、D.7 · [证明](formal/SphereProofs/M703.lean) · [验收](formal/SphereChecks/M703.lean) · [符号表](formal/任务卡/M703.md)

```lean
def M703 : Prop :=
  ∀ a b c d : ℝ, 0 ≤ b → b ≤ a → 0 ≤ c → c ≤ d → d ≤ a → a ≤ 0.896 →
    let X := signedHeights a b c d
    MaxLe X (121/200) → (2:ℝ)/5 ≤ maxDot X →
    ∃ v ∈ heightTable,
      48*(v-1/3)^2 ≤ moment X 1 + 4 + (moment X 2 - 20/3) ∧
      ∀ k : ℕ, 4 ≤ k → shiftSum (antiprism v) k < shiftSum X k

-- verifiedM703 : M701 → M703
```

### [M712](formal/SphereTasks/Part7.lean#L150)　能量比较和角向平衡限制到两个域

mirror/seven/global.cpp、mirror/seven/constants.py，§10.2.3 · [证明](formal/SphereProofs/M712.lean) · [验收](formal/SphereChecks/M712.lean) · [符号表](formal/任务卡/M712.md)

```lean
def M712 : Prop :=
  ∀ (f : ℝ → ℝ) (a b m h k d : ℝ), ShiftSeries f → sortedSeven a b m h k d →
    pairedCritical f (oneFixed a b m h k d) →
    Energy (dot f) (oneFixed a b m h k d) ≤ Energy (dot f) reference7 →
    sevenRegion a b m h k d 0.28

-- verifiedM712 : M320 → M711 → M430 → M432 → M712
```

### [M714](formal/SphereTasks/Part7.lean#L163)　非正混合二阶矩的驻点排除

mirror/seven_a/main.cpp、mirror/seven_a/proof.tree，§10.2.6、D.8.1 · [证明](formal/SphereProofs/M714.lean) · [验收](formal/SphereChecks/M714.lean) · [符号表](formal/任务卡/M714.md)

```lean
def M714 : Prop :=
  ∀ (f : ℝ → ℝ) (a b m h k d : ℝ), ShiftSeries f → sevenRegion a b m h k d 0.28 →
    0 ≤ d → 0 ≤ k → 0 < h+k → 2*m*d-a*h-2*b*k ≤ 0 →
    ¬ pairedCritical f (oneFixed a b m h k d)

-- verifiedM714 : M711 → M714
```

### [M715](formal/SphereTasks/Part7.lean#L169)　正混合二阶矩的严格变分

mirror/seven_b/v.cpp，§10.2.7 · [证明](formal/SphereProofs/M715.lean) · [验收](formal/SphereChecks/M715.lean) · [符号表](formal/任务卡/M715.md)

```lean
def M715 : Prop :=
  ∀ (f : ℝ → ℝ) (a b m h k d : ℝ), ShiftSeries f → sevenRegion a b m h k d 0.30 →
    0 < d → h < 2*k → 0 < 2*m*d-a*h-2*b*k →
    let X := oneFixed a b m h k d
    ∀ σ, Paired X mirrorNormal σ →
    ∃ (γ : ℝ → Points 7) (r : ℝ), γ 0 = X ∧ DifferentiableAt ℝ γ 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), Configuration (γ t) ∧ Paired (γ t) mirrorNormal σ) ∧
      0 < r ∧ HasDerivAt (fun t => Energy (dot f) (γ t)) r 0

-- verifiedM715 : M715
```

### [M721](formal/SphereTasks/Part7.lean#L276)　四固定点三个区域上的驻点定理

mirror/cube/check.cpp，§10.3.2 · [证明](formal/SphereProofs/M721.lean) · [验收](formal/SphereChecks/M721.lean) · [符号表](formal/任务卡/M721.md)

```lean
def M721 : Prop :=
  ∀ (f : ℝ → ℝ) (a b u v x y z : ℝ), Spectrum f →
    fourCriticalRegion a b u v x y z →
    Configuration (fourFixed a b u v x y z) →
    mirrorCritical8 f (fourFixed a b u v x y z) → x = 0 ∧ y = 0 ∧ z = 0

-- verifiedM721 : M202 → M401 → M201 → M721
```

### [M723](formal/SphereTasks/Part7.lean#L291)　四固定点根域的完整覆盖

mirror/four/global.cpp、mirror/four/global.tree、mirror/four/bounds.py，§10.3.4、D.8.1 · [证明](formal/SphereProofs/M723.lean) · [验收](formal/SphereChecks/M723.lean) · [符号表](formal/任务卡/M723.md)

```lean
def M723 : Prop :=
  ∀ a b u v x y z : ℝ, fourAngles a b u v x y z →
    let X := fourFixed a b u v x y z
    Configuration X → topEdgeLimits X →
    fourCriticalRegion a b u v x y z ∨ compareFromFive X ∨
      (cubeNeighborhood a b u v x y z ∧
       ∀ n : ℕ, 5 ≤ n → n < 64 → shiftSum (antiprism (max 0.282 (innerHeight X))) n ≤ shiftSum X n)

-- verifiedM723 : M428 → M429 → M430 → M431 → M432 → M723
```

### [M728](formal/SphereTasks/Part7.lean#L367)　同一间隙的高次幂比较

mirror/order/compare.cpp，§10.4.1 · [证明](formal/SphereProofs/M728.lean) · [验收](formal/SphereChecks/M728.lean) · [符号表](formal/任务卡/M728.md)

```lean
def M728 : Prop :=
  ∀ X : Points 8, Configuration X → adjacentFixed X → MaxLe X (121/200) →
    ∀ n : ℕ, 5 ≤ n → shiftSum (antiprism (1/3)) n < shiftSum X n

-- verifiedM728 : M427 → M728
```

### [M729](formal/SphereTasks/Part7.lean#L372)　两个不同间隙中的角域覆盖

mirror/angles/narrow.cpp、mirror/angles/narrow.tree、mirror/angles/constants.py，§10.4.2、D.8.1 · [证明](formal/SphereProofs/M729.lean) · [验收](formal/SphereChecks/M729.lean) · [符号表](formal/任务卡/M729.md)

```lean
def M729 : Prop :=
  ∀ X : Points 8, Configuration X → separatedFixed X → topEdgeLimits X →
    compareFromFive X ∨
    ∃ c a b m h k d : ℝ, X = twoFixed c a b m h k d ∧ twoNarrow c a b m h k d

-- verifiedM729 : M428 → M429 → M430 → M431 → M432 → M729
```

### [M730](formal/SphereTasks/Part7.lean#L378)　直角坐标下的三个闭区域

mirror/regions/cover.cpp、mirror/regions/cover.tree，§10.4.3、D.8.1 · [证明](formal/SphereProofs/M730.lean) · [验收](formal/SphereChecks/M730.lean) · [符号表](formal/任务卡/M730.md)

```lean
def M730 : Prop :=
  ∀ c a b m h k d : ℝ, let X := twoFixed c a b m h k d
    Configuration X → twoNarrow c a b m h k d → 0.280 < maxDot X →
    compareFromFive X ∨ twoMid c a b m h k d ∨ twoHigh c a b m h k d

-- verifiedM730 : M428 → M429 → M430 → M431 → M730
```

### [M732](formal/SphereTasks/Part7.lean#L397)　低端的镜面驻点

mirror/stationary/check.cpp、mirror/stationary/check.tree、mirror/stationary/variation.hpp，§10.4.4、D.8.1 · [证明](formal/SphereProofs/M732.lean) · [验收](formal/SphereChecks/M732.lean) · [符号表](formal/任务卡/M732.md)

```lean
def M732 : Prop :=
  ∀ (f : ℝ → ℝ) (c a b m h k d : ℝ), let X := twoFixed c a b m h k d
    Spectrum f → Configuration X → twoLow c a b m h k d → MaxLe X 0.280 →
    mirrorCritical8 f X → h = 0 ∧ k = 0 ∧ d = 0

-- verifiedM732 : M202 → M401 → M201 → M732
```

### [M733](formal/SphereTasks/Part7.lean#L403)　区域一、二的镜面驻点

mirror/regions/force.cpp、mirror/regions/force.tree、mirror/stationary/variation.hpp，§10.4.4、D.8.1 · [证明](formal/SphereProofs/M733.lean) · [验收](formal/SphereChecks/M733.lean) · [符号表](formal/任务卡/M733.md)

```lean
def M733 : Prop :=
  ∀ (f : ℝ → ℝ) (c a b m h k d : ℝ), let X := twoFixed c a b m h k d
    Spectrum f → Configuration X → twoNarrow c a b m h k d → 0.280 < maxDot X →
    twoMid c a b m h k d → mirrorCritical8 f X → h = 0 ∧ k = 0 ∧ d = 0

-- verifiedM733 : M202 → M401 → M201 → M733
```

### [M812](formal/SphereTasks/Part8AB.lean#L148)　基准点邻域的截断平方比较

restrictions/verify_cs7.py（small_test、small_one、tail_small），B.1、D.7 · [证明](formal/SphereProofs/M812.lean) · [验收](formal/SphereChecks/M812.lean) · [符号表](formal/任务卡/M812.md)

```lean
def M812 : Prop := ∀ v ∈ Set.Icc (0:ℝ) (1/50), ∀ u, truncSq (designArc 0) u ≤ truncSq (designArc v) u

-- verifiedM812 : M811 → M812
```

### [M813](formal/SphereTasks/Part8AB.lean#L151)　远离基准点的截断平方比较

restrictions/verify_cs7.py（far_test、min_poly_diff），B.1、D.7 · [证明](formal/SphereProofs/M813.lean) · [验收](formal/SphereChecks/M813.lean) · [符号表](formal/任务卡/M813.md)

```lean
def M813 : Prop := ∀ v ∈ Set.Icc (1/50:ℝ) (1/Real.sqrt 3), ∀ u,
  truncSq (designArc 0) u ≤ truncSq (designArc v) u

-- verifiedM813 : M811 → M813
```

### [M869](formal/SphereTasks/Part8C.lean#L244)　二点表的有限阶勒让德和

extra/twopoint40.py、extra/twopoint40.json，C.4、D.9 · [证明](formal/SphereProofs/M869.lean) · [验收](formal/SphereChecks/M869.lean) · [符号表](formal/任务卡/M869.md)

```lean
def M869 : Prop :=
  pairLegSum 0 = 64 ∧ pairLegSum 1 = 0 ∧ pairLegSum 2 = 0 ∧
  pairLegSum 3 = 15667/10000 ∧
  ∀ l : ℕ, 3 ≤ l → l ≤ 255 → 15667/10000 ≤ pairLegSum l

-- verifiedM869 : M868 → M869
```

### [M874](formal/SphereTasks/Part8C.lean#L323)　二至四阶的系数秩矛盾

extra/face42.py、extra/jets42.py 及同名 JSON，C.5、D.9 · [证明](formal/SphereProofs/M874.lean) · [验收](formal/SphereChecks/M874.lean) · [符号表](formal/任务卡/M874.md)

```lean
def M874 : Prop :=
  ∀ d : ℕ, 2 ≤ d → d ≤ 4 → ¬ cCertificate d (16787/2500)

-- verifiedM874 : M871 → M872 → M874
```

### [M875](formal/SphereTasks/Part8C.lean#L327)　五、六阶完整区间权重族的精确不可行性

extra/verify43.py、extra/prepare_interval43.py、extra/farkas_interval5_20.json、extra/farkas_interval6_20.json，C.5、D.9 · [证明](formal/SphereProofs/M875.lean) · [验收](formal/SphereChecks/M875.lean) · [符号表](formal/任务卡/M875.md)

```lean
def M875 : Prop :=
  ∀ d : ℕ, 5 ≤ d → d ≤ 6 → ¬ cCertificate d (16787/2500)

-- verifiedM875 : M871 → M872 → M873 → M875
```


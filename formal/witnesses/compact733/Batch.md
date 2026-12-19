# M733 一次核验一个速度的全部约束

在 [M733](../../任务卡/M733.md) 的交付文件或本题辅助模块中加入

```lean
import SphereTasks.Batch733
open Sphere.M733.Batch
```

[共享检查器](../../SphereTasks/Batch733.lean)只依赖 Lean 的 Init。沿用[方向消元版](README.md)的树、速度和余量。每个参数盒的系数表可以给所有端点对共用。每个速度只算一次 `check`，用等价定理取出任意一行的结论。已有逐行证明的分片可直接保留。

## 从九项系数到严格不等式

两个顶点记为 $(a,b,c),(d,e,g)$，速度为 $(p_1,p_2,p_3)$。九个权重依次是

$$
(ad,ae+bd,be,ag+cd,bg+ce,cg,p_1,p_2,p_3).
$$

在同一行内，第 $k$ 项的中心、非负余项上界、七个梯度分量记为 $c_k,r_k,g_{k1},\ldots,g_{k7}$。系数表乘正的公共分母 $S$，权重及阈值乘正的公共分母 $D$。以下字母均表示缩放后的整数，阈值 $L$ 乘的是 $SD$。逐行所需的比较是

$$
L < \sum_k (w_k c_k-|w_k|r_k)
  -\sum_{i=1}^{7}\left|\sum_k w_k g_{ki}\right|.
$$

每项建一个 `Term`。第 $j$ 行的中心放在 `value (8*j)`，梯度放在其后七格，余项放在 `error j`。令 `ts` 为这些项的列表，`xs = ts.map Term.column`。负权重只翻转中心和梯度的符号，余项仍然扣除。把同一梯度分量的各项加完再取绝对值，可保留抵消。

```lean
example {n p m : Nat} {ts : List Term}
    (hc : bounded (8*n) (ts.map Term.column))
    (h : mass (ts.map Term.column) < G) (hp : p < G) (hm : m < G)
    (ok : check (dot (8*n) (ts.map Term.column)) (mass (ts.map Term.column))
      p m (ones (8*n)) (mask (8*n)) = true) :
    ∀ j, j < n → (p : Int) - m < margin (affine ts) (8*j) :=
  (check_affine_iff hc h hp hm).mp ok
```

这里 $n$ 是行数，$p=\max(L,0)$，$m=\max(-L,0)$。每个有符号列分量的绝对值须小于 $2^{128}$，$2^{128}\sum_k |w_k|$、$p$、$m$ 须各自小于 $2^{240}$。同一列可在盒内一次证明正、负两种编码的幅度界。已有正负分列时直接用 `check_dot_iff`，已有带偏置的整表时用 `check_iff`。

## 接到几何证明

1. 在盒上证明系数和余项的包围，以及从见证解码的速度界。用同一分母把目标乘成上述整数比较。
2. 对每个可复用的列常量证明它等于 `pack (8*n) (encode v)`，对掩码证明它们等于 `ones (8*n)` 和 `mask (8*n)`。用这些等式将 `ok` 化为常量运算，再用 `decide +kernel`。一个盒内的后续速度可复用这些等式。
3. 取出各行不等式，除回正分母，再按[三角形余量引理](../TriangleMargin.lean)组合。方向排除、参数盒覆盖、尾项和最后的驻点推理仍按[原指南](README.md)处理。交付类型仍为 `M202 → M401 → M201 → M733`。

## 等价性与验收

每格 256 位。检查器把偏置换成 $G=2^{240}$，从第 240 位取符号，按 $2\max(v,0)-v=|v|$ 计算绝对值。将整表乘以 $1+B+\cdots+B^6$，其中 $B=2^{256}$，再右移七格。每行首格得到本行七个梯度绝对值之和。这个和至多为 $7G<B$。最后比较量为 $2^{248}-1+v_0-\sum_{i=1}^7|v_i|-L$，第 248 位恰在严格通过时为 1。Lean 已证明这些运算在上述范围内不会跨格进借位，且对任意行数双向等价。

在仓库根目录运行下列命令即可独立验收三个等价定理、正负权重、等号边界和传递公理。只需项目指定的 Lean 和 Python。

```sh
python -B formal/witnesses/compact733/verify_batch.py
```

[验收示例](CheckBatch.lean) · [云端独立验收](https://github.com/Phat-137/spherical-configuration-ecology-I/actions/workflows/m733-checker.yml)

复用本目录已有的 Q 日志可另测整数运算。命令末尾追加日志路径即可，例如 `formal/witnesses/compact733/work/new18746.log`。[生成器](batch.py) 按 binary64 的精确有理值读取日志，按 4096 位拆写大整数。日志用于测试打包运算，盒上的系数包围仍须由 Lean 证明。

|V 叶|约束行数|本次共享检查器耗时|
|---|---:|---:|
|18746|960|3.141 秒|
|26216|3844|4.412 秒|
|1|5022|5.179 秒|

Windows x86-64，Lean 4.36.0，单线程，每片新进程。计时含读取生成的 Lean 文件和核验整数不等式，不含生成数据、编译共享模块及几何推导。

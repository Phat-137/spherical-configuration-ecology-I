# 从算术分片接到几何证明

[分片运行 50511373488](https://github.com/Phat-137/spherical-configuration-ecology-I/actions/runs/50511373488) 的生成器和输入固定在 d19c136。保留同一 Lean 4.36 工具链和 ReplayCore、SphereTasks.Batch733。运行以下命令只检查解析部分和传递公理。

```sh
cd formal
python -B witnesses/replay/verify_links.py
```

## 取用已证明的不等式

同一分片取 input-任务-编号、arithmetic-任务-编号、report-任务-编号，并取同任务的 core。解开 Actions 外层 zip 后，按报告的 modules 数组核对 verified.tar.zst 中 out 目录下各 .olean 的 SHA-256。将 out 和 core 加入 LEAN_PATH。用 Lean 导入指定模块和 SphereWork.Shard。下面以 M714 的第 0 片为例，传入同一片的报告和输入包。

```sh
python -B witnesses/replay/index_shard.py 0.json 0.tgz > index.jsonl
```

索引给出原节点号、运算、参数、模块与取出单项的 Lean 表达式。七点的 node 从 1 起按 C++ 的先序编号，包含内部节点。M733 的 node 是速度叶编号。sample 的速度、系数摘要回指同号 .log。最终应用时目标类型应由盒坐标和规则独立给出，不能把索引行号当作坐标对应的证明。

## 已验收的解析接口与尚需提供的输入

* M712。Sphere.M712Bridge.weighted，将 21 条边化为 12 类。bridgeChord 和 bridgeTail 使用已有整数端点，fixed_compare 将割线界化为一次指定次数的能量比较，exclude_segments 处理全次数。small、large 处理叶 3、4。仍需由角域恢复真实 12 边包围、低阶矩、参考序列的界、分段的斜率和截距，并接入根域与叶 1、5 的排除。
* M714。Reduction 分开两域及两段高度比。Sphere.SevenSlope.viaIntegers，接受 strict 和 eitherSide 的证明及其与真实质量、一次矩和截断函数的包围。由 M404 对正跳跃折点插值，再对次数归纳。SevenLeaf 将上升曲线与驻点假设相矛盾。仍需逐盒区间传播、几何叶与力矩排除、各方向的实际边导数，特别是主方向的互补界。
* M715。Ascent 从同一方向的移位幂变分构造保持配对的归一化曲线，assemble_directions 使用两个根域。hinge_minorant 处理带符号系数的单项下界。仍需把两侧折点、归一化参数、各符号分支和真实速度对应起来，并给出全部叶的证据。M714 与 M715 共享方向判据，使用已证明的 Sphere.Proofs.verifiedM404 实例化 M404。
* M733。cut_excludes 排除单行或双行矛盾，row_bound 把有符号压缩检查接到共用扰动向量，triangle_pos 在三角形上合并六个界，bisect、rotate、from_sectors 分别处理二分、循环换序和四个初始方向。仍需将实际盒映射到仿射列并证明误差界与打包等式、方向树和剪枝行对应、速度实现及无限尾项。原 M732Work.Pose 的低端内积假设不能直接套用。

四项均需对实际树的分裂和叶码逐一接合。七点 rows 不包含未导出算术比较的叶或内部节点，恢复树结构使用原来的 .tree.xz。C++ 读入成功及分片计数不代替 Lean 的区间正确性证明。

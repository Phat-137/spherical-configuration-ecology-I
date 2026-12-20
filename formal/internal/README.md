# 七点与八点证明源码

本项目为学术研究收录下列两项证明，以便独立复核时无需从外部仓库取得证明或编译产物。保留原作者署名。收录与适配不改变原始工作的归属。

- 七点库仑势证明取自 [huwngtran/thomson-n7-lean](https://github.com/huwngtran/thomson-n7-lean/tree/25f2fa53119273458cfbb3c4230904bffdd61e53)，收录 `formal/lean/ThomsonN7/Solution.lean`。按原始声明核验最优性与唯一性。编译时适配 Lean 4.36 的资源设置。
- 八点证明取自 [lukasliehr/Energy-Minimization-8-Points](https://github.com/lukasliehr/Energy-Minimization-8-Points/tree/51c415bc78d4c3b164e4296d458a9d0e98c3f74d)，收录 `LeanCode/AllS` 与 `LeanCode/LargeS` 中最终声明所需的 11930 个模块。针对 Lean 4.36 进行了兼容性修改，并对部分证明作了优化，包括显式给出类型类实例、调整强归纳分支名称、简化多项式系数投影、拆分高开销的代数推导。

[sources.tar.gz](sources.tar.gz) 按 Lean 模块路径保存原文件，未包含编译产物。用 `tar -xzf sources.tar.gz` 即可查看。[构建脚本](../internal_build.py) 验证压缩包 SHA-256，在临时工作区按模块应用兼容性修改。具体替换见 `ADAPT`、`adapt_coeff` 和 `compile_set`，沿用本项目 [76d704e 的适配记录](https://github.com/Phat-137/spherical-configuration-ecology-I/blob/76d704e10c3ceb4ef3b0531c53db9f612e994c84/formal/energy_ci.py)。七点和八点的数学结论分别通过 M637–M638、M593–M595 接入。

八点解析验证以 30 条有限区间命题和指数不小于 97 的尾区间命题为前提，证明参数根的唯一性、区间覆盖和全域推论。数值阶段从源码验证各区间及其辅助推导，最后检查无条件的全指数定理及三个接入定理。

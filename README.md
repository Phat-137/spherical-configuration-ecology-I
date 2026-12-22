# 七点与八点球面能量的 Lean 形式化

[论文全文](https://github.com/Phat-137/spherical-configuration-ecology-I/blob/main/论文全文/七点与八点球面完全单调能量的全局实现与几何分类.md) · [构型全分类](https://phat-137.github.io/spherical-configuration-ecology-I/atlas.html) · [众包进度](https://phat-137.github.io/spherical-configuration-ecology-I/) · [参与证明](CONTRIBUTING.md)

[论文](论文全文/七点与八点球面完全单调能量的全局实现与几何分类.md#L57)研究单位二球面上，哪些构型能使某个非恒定完全单调的平方弦长势达到全局最小。以下结论已通过 Lean 核验。

- [定理 1.1](论文全文/七点与八点球面完全单调能量的全局实现与几何分类.md#L63) 给出七点六种、八点五种完整点群及轨道类型的实现与维数。证明依赖见 [M901](formal/任务卡/M901.md)。
- [定理 1.2](论文全文/七点与八点球面完全单调能量的全局实现与几何分类.md#L79) 确定三种指定镜面下必然出现的垂直镜面及固定点关系。第 10 章的三个结果由 [M902](formal/任务卡/M902.md) 汇合。
- [定理 1.3](论文全文/七点与八点球面完全单调能量的全局实现与几何分类.md#L87) 完成七点分类和八点非平凡群分类。七点实现集维数为 11，八点为 7 至 13，非平凡群部分恰为 7。八点平凡群能否出现仍开放。见[第 11 章](论文全文/七点与八点球面完全单调能量的全局实现与几何分类.md#L8824)、[M903](formal/任务卡/M903.md) 和 [M904](formal/任务卡/M904.md)。

## 验收结果

本轮众包已结束。主线 320 项、全文 470 项均已验收。[进度和贡献人员](https://phat-137.github.io/spherical-configuration-ecology-I/) · [任务登记](registry/accepted.json) · [最终验收日志](https://github.com/Phat-137/spherical-configuration-ecology-I/actions/runs/50942451928)

[最终组装源码](formal/SphereChecks/FinishFull.lean.in) 中的 `Sphere.Delivered.finalMain` 给出定理 1.1、1.2、1.3 和非平凡对称八点实现集的维数。`Sphere.Delivered.finalFull` 给出全文的 `Results`。两条声明均检查了传递公理，仅使用 `propext`、`Classical.choice` 和 `Quot.sound`。[导入处理](scripts/link470.py) 让第 5 章共用 M528 已验收的辅助引理，保留模板中的组合项和目标类型。

早期四项大型数值证明的单项验收记录如下。[M712](https://github.com/Phat-137/spherical-configuration-ecology-I/actions/runs/50549673878) · [M714](https://github.com/Phat-137/spherical-configuration-ecology-I/actions/runs/50549673857) · [M715](https://github.com/Phat-137/spherical-configuration-ecology-I/actions/runs/50549826824) · [M733](https://github.com/Phat-137/spherical-configuration-ecology-I/actions/runs/50549826837)。[组装脚本](scripts/finish470.py) 读取[归档编号及摘要](formal/four-lock.json)，只编译连接证明和缺少产物的小型解析模块。GitHub Actions 归档有保留期限。

## 七点、八点最优球面编码

[专项分工与任务卡](formal/13-球面编码证明与分工.md)　·　[独立数学证明](formal/external/Tammes.md)　·　[验收记录](audit/Coding.md)

论文第 8.1 节采用的五个结论已分解。第一部分增加 44 项几何与有限图任务，连同第五部分的五个原接口，共 49 项。七点参照由 M517 提供。在[进度页](https://phat-137.github.io/spherical-configuration-ecology-I/#tasks)选择“球面编码”可查看各项验收和认领状态。进入 `formal` 后运行 `python -X utf8 -B accept.py --coding` 可单独核验这组条件推导。

本项目有权授权的原创部分采用 [CC BY-NC 4.0](LICENSE)。第三方材料的来源和许可见 [NOTICE](NOTICE.md)。

## 独立验证全文

在自己的 GitHub fork 启用 Actions，选择 **Cold numerical replay → Run workflow → main**。解析推导通过后自动重放数值证书，随后由 **Link fresh proofs** 核对两条无条件定理及传递公理。全程使用仓库收录的证明源码和本轮编译产物。[逐步操作、资源配置与日志核对](VERIFICATION.md)

2026 年 12 月 21–22 日，提交 `9a4d63d` 在最多 20 台 Ubuntu Runner 上完成[全量重放](https://github.com/Phat-137/spherical-configuration-ecology-I/actions/runs/50791054149)（451/451 通过，13 小时 41 分 54 秒）和[最终组装](https://github.com/Phat-137/spherical-configuration-ecology-I/actions/runs/50942451928)（36 分 52 秒）。**端到端共 14 小时 18 分 49 秒**。单机主机已用内存峰值 15.36 GiB，工作盘已用峰值 105.66 GiB（含系统），检出后最大增量 46.57 GiB。未记录 OOM。

## 构建与验收

需要 Git、Python 3.10 以上和可使用 `lean`、`lake` 的 [Lean 安装环境](https://lean-lang.org/install/)。本地与 GitHub Actions 统一使用 **Lean 4.36.0**，版本由 [lean-toolchain](formal/lean-toolchain) 固定。Mathlib 依赖由 [lake-manifest.json](formal/lake-manifest.json) 锁定。首次准备需要联网，正常使用不要求特定盘符、不更新锁文件。

```sh
cd formal
lean --version  # 应显示 4.36.0
python -X utf8 -B bootstrap.py
python -X utf8 -B bootstrap.py --check
python -X utf8 -B accept.py M885
cd ..
python -X utf8 -B scripts/check_submission.py --ids M885
```

Linux 下可用 `python3`。M885 是已有的独立验收示例。日常开发用 `formal/accept.py`，提交前从根目录执行 `scripts/check_submission.py`，后者默认使用空的项目编译缓存并写出 `logs/submission.json`。预置依赖只取当前工程导入的 mathlib 模块。新增导入后重跑 `bootstrap.py`。从旧版升级时，先在仓库根目录同步主分支，将 `formal/.lake` 和 `formal/.crowd-cache` 移到工程外备份，再按上面的命令准备依赖。旧版的编译产物不能用于 4.36.0 验收。

## 核验范围

[进度数据](docs/progress.json)来自[验收登记](registry/accepted.json)。发布基线共有 470 个独立题目，其中主线 320 个。基线提供 30 个证明。逐项记录见[进度页](https://phat-137.github.io/spherical-configuration-ecology-I/)。M451 等数值任务必须证明相应实数结论。证明文件存在、Python 复算成功或条件组合编译成功，均不能单独证明全文已经完成。

- [主定理逐句对照](formal/02-主定理逐句对照.md) · [数学接口审计](audit/MathReview.md) · [基线与复核记录](audit/Release.md)
- [形式化说明](formal/11-形式化说明与题面复核.md) · [推荐声明类型](formal/12-Lean声明索引.md) · [原文及数值附件](论文全文/cert/)
- [管理与发布手册](MAINTAINERS.md) · [来源及授权范围](NOTICE.md) · [CC BY-NC 4.0](LICENSE)

论文附录的 8 份小型 Lean 检查使用同一套依赖。完成上述准备后，可在仓库根目录单独执行 `python -X utf8 -B 论文全文/cert/lean/check_lean.py formal/.lake/packages`。

本地与云端均保留 Lean 的普通警告，警告不阻止验收。编译错误、题面类型不符、证明空缺或传递公理超出许可范围仍会导致验收失败。

### GitHub Actions 如何验收

| 触发方式 | 检查范围 |
|---|---|
| 提交或更新证明 PR | 验收本次新增的任务或分区，核对定理类型和传递公理。引用已验收的分区时，从已登记的归档恢复编译产物。 |
| 合并到 main | 核对审阅记录、PR 提交、源码摘要和登记表。普通合并不安装 Lean，也不重编旧证明。 |
| 更新说明、认领登记或进度页 | 检查题面、任务卡、登记与页面数据的一致性，跳过 Lean。 |
| 修改公共 Lean 接口 | 按实际导入关系复核受影响的证明。工具链或依赖锁变更可能影响全部任务。 |

打开原仓库的 [归档复核工作流](https://github.com/Phat-137/spherical-configuration-ecology-I/actions/workflows/finish470.yml)，选择 **Run workflow → main**。三个入口共用已验收的编译归档，均只手动触发。

| 模式 | 核验内容 |
|---|---|
| `analytic` | 将 51 条接口作为前提，核验其余 419 项如何推出主定理与全文 |
| `numeric` | 分 12 组核对 46 项大数值定理、2 项混合证明及 3 项外部结果 |
| `full` | 导入实际证明，核对无条件主定理、全文及传递公理 |

[独立验证指南与并行耗时](VERIFICATION.md) · [数值命题、程序与 Lean 对照](NUMERICAL.md)

这些入口不重新计算大型证书。需要核对浮点程序时，可先读数值命题对照，再用 `analytic` 检查其余推理。

### 大数值任务并行验收

每个重型任务单独提交一个 PR。Actions 根据新增 Lean 文件的 `import` 关系自动分组。以两个批次共用一套检查器为例，`common` 先编译检查器，两个 `branch` 作业在不同 Runner 上分别验证批次，最后由 `verify` 导入产物、编译汇总定理并核对固定题面和传递公理。只有一条依赖链时直接由 `verify` 验收。

矩阵最多分 18 组。每台 Runner 上重型任务逐个编译文件，普通任务最多同时编译两个文件，每个 Lean 进程使用 `-j4`。单进程限时 90 分钟，每个编译作业限时 330 分钟。

同一次运行中，单组失败不会取消其他组。产物保留 14 天，环境故障可选 **Re-run failed jobs** 复用成功组。新提交重新分组，已正式验收的分区继续从登记归档恢复。

在 Actions 的 Compile assigned Lean modules 和 Verify selected Lean targets 日志中查看内存采样峰值和 OOM 事件增量。采样覆盖整个作业所在的控制组，包含文件缓存。主机计数可能包含其他进程。运行器中断时以最后一次采样为准。

## 项目归属

本项目是[超理论坛](https://chaoli.club/) **Lean Learning Meow 大语言模型众包形式化企划**的一部分。

<p>
  <img src="docs/assets/lean-learning-meow.png" alt="Lean Learning Meow" width="165">
  <a href="https://chaoli.club/"><img src="docs/assets/chaoli.png" alt="超理论坛" width="235"></a>
</p>

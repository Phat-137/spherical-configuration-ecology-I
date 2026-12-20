# 独立验证七点与八点分类

在 [Independent Lean verification](https://github.com/Phat-137/spherical-configuration-ecology-I/actions/workflows/finish470.yml) 点击 **Run workflow**，选择 main 和下表中的一个模式。工作流只接受手动触发。使用 Lean 4.36.0 和仓库锁定的 Mathlib。

| 目的 | mode | 查看日志 |
|---|---|---|
| 暂时接受数值结论，检查论文推理 | `analytic` | `Sphere.Conditional.finalMain`、`finalFull` 都以 `Certificates` 为前提 |
| 独立检查各项数值及外部结果的接口 | `numeric` | 12 个并行组，逐项检查 51 条 `verifiedM…` 的类型和传递公理 |
| 检查无条件结论 | `full` | `Sphere.Delivered.finalMain` 和 `finalFull` 均无证书前提 |

任选一项即可。维护时可选 `all` 并行检查三个入口，最多 14 台 Runner。各入口直接读取同一批已验收归档，彼此不必等待。只想核对最终结论时选 `full` 即可。矩阵中一组失败不会取消其余组，修复网络等临时问题后可用 **Re-run failed jobs**。

## 首次归档复核实测

[本次运行](https://github.com/Phat-137/spherical-configuration-ecology-I/actions/runs/50618463140) 的 15 个作业全部通过，包含一个排程作业。下表按作业实际起止计时，包含环境准备和下载。

| 入口 | 耗时 | 结果 |
|---|---:|---|
| [解析](https://github.com/Phat-137/spherical-configuration-ecology-I/actions/runs/50618463140/job/156190566472) | 5 分 19 秒 | 两条条件定理通过 |
| 数值 | 12 分 04 秒 | 12 组共 51 条不同的定理全部通过，从第一组启动到最后一组完成 |
| [完整](https://github.com/Phat-137/spherical-configuration-ecology-I/actions/runs/50618463140/job/156190566410) | 29 分 40 秒 | 主定理和全文无条件通过 |

四项大证书各用 3 分 27 秒至 4 分 02 秒恢复和核对。八点外部库用时 12 分 02 秒，决定了本次数值入口的总耗时。三种模式同时启动，以上时间不相加。

## 先看数学接口

[接口表](NUMERICAL.md) 列出每条命题、直接前提、程序位置和 Lean 原式。[解析模板](formal/SphereChecks/Analytic.lean.in) 把这些证明作为一个命题结构传入，余下 419 项按原来的依赖关系组装。比如 M714 的字段是 `M711 → M714`。只有得到 M711 后才能使用这个排除结论。解析验证不导入四项大型证书的 Final 模块，也不装载七点和八点外部证明库。

51 项中有 46 项登记为大数值任务。M528、M529 的辅助文件内嵌了临界指数等数值论证。M593–M595 依赖八点外部库。这五项也作为整体传入，读者采用解析入口时要一并接受它们。题内区间包围、变分和几何推导仍由原定理负责。解析入口不要求读者接受整个主定理，也没有引入新的 Lean 公理。

[完整模板](formal/SphereChecks/FinishFull.lean.in) 在相同位置直接填入已证明的定理。组装脚本共用同名辅助引理，并从 Mathlib 导入光滑级数定理。最后核对

```lean
Sphere.Delivered.finalMain : Theorem11 ∧ Theorem12 ∧ Theorem13 ∧ dimH R8nontrivial = 7
Sphere.Delivered.finalFull : Results
```

两次 `#print axioms` 只允许 `propext`、`Classical.choice` 和 `Quot.sound`。条件入口中的假设属于参数，单看公理列表不能判断是否无条件，须同时看类型。

## 归档复核的范围

本轮复核信任已验收的 Lean 编译产物。工作流按源码、工具链、接口和归档摘要恢复模块，四项大证书使用[固定归档](formal/four-lock.json)，再由 Lean 检查连接证明。缺少大证书归档会停止，不会自动改为重算。普通组按辅助模块数量分配，四项大证书各占一台，七点和八点外部库分别归组。单机 Lean 使用 `-j4`。

在原仓库运行需要 Actions 读取权限。fork 不继承原仓库的 Actions 归档。第三方可直接查看公开运行记录，或在取得对应归档后复核。归档过期或无权访问时需要另行取得可信副本。即使 `full` 成功，也不代表从源码重新执行了每一批算术。简单抽查可先打开接口表中的程序，核对参数域、端点和目标不等式，再对照逐题 Lean 验收文件。

## 从头复算时怎样排队

以下数据来自四次成功运行。计时从每个 batch 作业启动到完成，包含环境准备和产物上传。最后一列包含 prepare、排队和 join，四项同时运行，不能相加。

| 任务 | 批次 | 单批中位数 | 最慢一批 | 合计 Runner 分钟 | 首尾跨度 |
|---|---:|---:|---:|---:|---:|
| [M712](https://github.com/Phat-137/spherical-configuration-ecology-I/actions/runs/50549673878) |72|101.5 分|137.1 分|7399|9 小时 49 分|
| [M714](https://github.com/Phat-137/spherical-configuration-ecology-I/actions/runs/50549673857) |18|15.4 分|20.8 分|286|3 小时 04 分|
| [M715](https://github.com/Phat-137/spherical-configuration-ecology-I/actions/runs/50549826824) |54|25.9 分|35.8 分|1427|6 小时 27 分|
| [M733](https://github.com/Phat-137/spherical-configuration-ecology-I/actions/runs/50549826837) |83|14.2 分|22.5 分|1240|7 小时 57 分|

M712 占总机时约 71%。同样的 20 台 Runner，按任务平均分配会使 M712 最后独自占用队列。应先准备四份公共输入，把耗时最长的批次依次分给当前负载最轻的一组，用短批补足空档。同机逐批运行，每批独立保存，某项的全部批次到齐后即可汇总。

```sh
python scripts/plan_batches.py --runners 20 --minutes 300 > lanes.json
```

[排程脚本](scripts/plan_batches.py) 读取[各批秒数](scripts/batch_seconds.json)，数组下标就是原批号。输出中的 `batches` 列出任务号和批号。命令只生成计划，不触发计算。按原耗时，20 台可分 40 组，最重一组约 265 分钟。两轮按每轮最慢一组估算约 8 小时 40 分，实测原批次窗口为 9 小时 41 分。18 台约 9 小时 39 分，16 台约 10 小时 54 分。估计不含公共输入、汇总及其他项目占用的队列时间。上述方案供重新生成证书时使用，日常归档复核无须安排这 227 批。


## 全部项目证明从源码重放

在 [Cold numerical replay](https://github.com/Phat-137/spherical-configuration-ecology-I/actions/workflows/cold.yml) 选择 main，点击 **Run workflow**。此流程只手动启动，和复用旧归档的三种模式分开。它仍会安装锁定的 Lean 4.36、Mathlib 及构建工具，不需要从其他证明仓库取得代码或已编译定理。

七点证明取自 [huwngtran/thomson-n7-lean](https://github.com/huwngtran/thomson-n7-lean)，八点证明取自 [lukasliehr/Energy-Minimization-8-Points](https://github.com/lukasliehr/Energy-Minimization-8-Points)。两项工作均为学术研究收录，以便本项目独立验证时无需外部证明。针对 Lean 4.36 做了兼容性修改，并对部分证明进行了优化。[原始提交、作者归属、源码包与适配说明](formal/internal/README.md)。

1. 解析证明分 18 组从源码编译。八点的根和区间覆盖同时编译，原有 M593–M595 三个前提换成 30 个有限区间的共同命题和指数不小于 97 的尾区间命题。检查条件主定理、全文定理和传递公理。
2. 解析通过后，七点库仑势从单文件重建。八点全指数证明按导入关系经过 7 轮、79 组，重新核验全局最优性及接入定理。数值任务先验证各自的独立分支，再汇总。M712、M714 另有 54 片算术和 8 片几何前置证明。M715、M733 从固定见证生成。四项 227 批的估时只覆盖上述任务中的一个阶段。
3. 运行结束后看 Summary 和 performance 附件。每个作业在检出代码后约每两秒记录主机使用内存、当前 cgroup 内存、工作盘用量和可用空间，并比较 OOM 与 OOM kill 计数。主机数值含系统进程，磁盘增量以检出后的第一次采样为起点。异常关机可能没有报告。汇总保留作业起止时间、结论和原始计数，并写入独立的 `benchmarks/运行号-尝试号` 分支。不要将各机峰值求和作为单机内存需求。

4. 全部成功后由 [Link fresh proofs](https://github.com/Phat-137/spherical-configuration-ecology-I/actions/workflows/cold-finish.yml) 读取该次重放的产物，核对无条件主定理、全文类型及传递公理。连接阶段的资源记录保存在该次连接作业的附件中。

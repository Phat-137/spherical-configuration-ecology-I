# 独立验证七点与八点分类

## 在自己的 GitHub fork 中从零验证

本流程重编仓库中的项目证明，包括七点和八点的上游源码。Lean 4.36.0、锁定的 Mathlib 和工具依赖由工作流安装。数值部分从固定见证生成 Lean 证明，复核证书，无需重新搜索见证。重放与最终组装之间只传递本轮生成的项目产物。

### 启动

1. 在 GitHub 上 Fork 本仓库，保留默认分支名 `main`。只复制默认分支即可。进入自己的 fork，在 **Actions** 中启用工作流。下文的操作都在自己的仓库进行。
2. 核对 `main` 上的提交并记下 SHA。要严格复现下表的版本，可将原仓库完整克隆后，在克隆目录执行 `git push https://github.com/YOUR_LOGIN/EMPTY_REPO.git 9a4d63dc655134799872dd3e50ac94d10e86fcd1:refs/heads/main`，推送到自己新建的空仓库（替换用户名和仓库名），再在该仓库启用 Actions。直接验证最新版本时可跳过这一步。
3. 检查 **Settings → Actions → General**。仓库须能运行 GitHub 托管的 Linux Runner 和工作流引用的官方 Actions。工作流使用内置 `GITHUB_TOKEN` 读取本轮产物，汇总作业还要能写入 `benchmarks/*` 分支。无需填写原作者的令牌。若组织限制并发或存储，请先核对可用额度。
4. 在 **Actions → Cold numerical replay → Run workflow** 选择 **main**，提交一次。记下运行页面地址末尾的数字。无需手动启动各组，也不用在本地安装 Lean。

也可以用已登录的 GitHub CLI 操作。将第一行换成自己的仓库名。

```sh
repo=YOUR_LOGIN/spherical-configuration-ecology-I
gh workflow run cold.yml -R "$repo" --ref main
gh run list -R "$repo" --workflow cold.yml --limit 3
```

### 逐阶段检查

- **解析**。先看 `roots`、18 个 `analytic_part` 和 `analysis`。这里检查的是以证书结论为前提的推理。只审查解析部分可使用后文的归档复核入口。
- **七点、八点和数值证书**。解析通过后，各分支自动排队。八点按依赖分 7 轮，共 79 组。常规证书有 211 个作业和 21 个汇总作业。M412 分 13 组，M636、M813、M875 各 18 组，公共模块在本轮生成，每台同时编译一个证明模块。M712、M714、M715、M733 的 227 批按预计用时分配到 [40 路](formal/witnesses/replay/lanes.json)，每路逐批运行，最后分别汇总。矩阵并发上限为 20 的阶段共享账户可用的 Runner，40 路可以交错启动。大型重放每路限时 355 分钟。
- **无条件组装**。第一条工作流成功后，打开 **Actions → Link fresh proofs**。检查自动启动的作业日志末尾是否有 `Verified finalMain and finalFull from run <本轮运行号>`。核对 `Sphere.Delivered.finalMain` 和 `Sphere.Delivered.finalFull` 两条声明的公理列表均为 `[propext, Classical.choice, Quot.sound]`。前者对应主定理，后者对应全文。两条工作流都通过才完成全量验证。

若只有组装未启动或下载中断，可在 **Link fresh proofs → Run workflow** 中选择 `main`，在 `run` 填入成功的重放运行号。组装会检查重放来源及 `formal/` 是否一致。请在产物有效期内操作，部分分片只保留 7 天。若重放本身遇到临时故障，先查看失败作业，再用 **Re-run failed jobs** 补跑失败及受阻作业。

### 2026 年 12 月 21–22 日实测

[测试提交](https://github.com/Phat-137/spherical-configuration-ecology-I/commit/9a4d63dc655134799872dd3e50ac94d10e86fcd1) 使用 GitHub 托管的 Ubuntu Runner，实测最多 20 台并行。耗时按工作流创建至结束计算，包括排队、环境准备和产物传输。

| 阶段 | 耗时 | 主机已用内存峰值 | cgroup 峰值 | 工作盘已用峰值 | 工作盘最大增量 |
|---|---:|---:|---:|---:|---:|
| [重放，451/451 通过](https://github.com/Phat-137/spherical-configuration-ecology-I/actions/runs/50791054149) | 13:41:54 | 15.36 GiB | 15.01 GiB | 85.60 GiB | 26.51 GiB |
| [组装，两条定理通过](https://github.com/Phat-137/spherical-configuration-ecology-I/actions/runs/50942451928/job/157261662630) | 00:36:52 | 3.10 GiB | 15.06 GiB | 105.66 GiB | 46.57 GiB |

从首次启动到组装结束共 **14 小时 18 分 49 秒**，含两次运行之间的 3 秒。两阶段均未记录 OOM 或 OOM kill。重放的 450 份报告覆盖汇总作业以外的全部作业。表中各列独立取单机最大采样值。主机内存包括系统进程，cgroup 统计包含文件缓存。工作盘已用量包含系统镜像，增量从检出代码后的首次采样算起。为自备机器规划空间时，组装阶段应在检出后留出超过 46.57 GiB 的空闲空间。

在重放的 **Summary** 查看各作业峰值，下载 `performance-1` 附件，或查看 `benchmarks/<运行号>-<尝试号>` 分支的 [performance.json 示例](https://github.com/Phat-137/spherical-configuration-ecology-I/blob/benchmarks/50791054149-1/performance.json)。组装数据在第二条工作流的 `metrics-*` 附件中。比较两次验证时请同时记录提交 SHA、两个运行号和实际并发数。

七点证明取自 [huwngtran/thomson-n7-lean](https://github.com/huwngtran/thomson-n7-lean)，八点证明取自 [lukasliehr/Energy-Minimization-8-Points](https://github.com/lukasliehr/Energy-Minimization-8-Points)。两项工作均为学术研究收录，以便本项目独立验证时无需外部证明。针对 Lean 4.36 做了兼容性修改，并对部分证明进行了优化。[原始提交、作者归属、源码包与适配说明](formal/internal/README.md)。

## 复用原仓库归档的快速检查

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

## 历史单项测试与排程依据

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

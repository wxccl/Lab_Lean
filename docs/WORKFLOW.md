# 批次准入与资源调度核验

```text
lab check tests/fixtures/workflow/healthy.json
lab check tests/fixtures/workflow/retry-exhausted-acquires.json --explain BATCH-001
lab check tests/fixtures/workflow/parallel-conflict.json --explain RESOURCE-001
```

输入为 `batch-v1` 的 JSON。报告写到当前可写目录的 `<name>.batch-report/`，或由 `--out` 指定。命令支持 `--json`。退出码 0、1、2、3 分别表示声明范围内通过、发现反例、证据不足、输入或工具错误。每个资源反例针对本次提交的排程见证。其他排程是否可行需另行求解。

## W23 语义

批次使用非负整数 tick。为每个状态声明 phase 和 timeout_ticks，终态 done 和 abort 不接受超时。转移的 min_ticks 和 max_ticks 为可取的闭区间。显式 timeout 转移在声明的超时点发生，目的地限于安全终止或重新准备。模型枚举所有已声明、满足守卫的转移和区间内的整数时长。应把可能的失败、超时、失漂和取消路径都写入实际项目。未输入的现场事件不在模型范围内。

| 阶段 | 准入与状态变化 |
|---|---|
| warmup | 成功记录已预热，清除旧批次的稳定和校准状态 |
| stabilize | 只有已预热且稳定检查成功才能获得稳定状态 |
| calibrate | 每次尝试消耗全批共享预算。只有在稳定状态完成成功尝试才产生待验收校准。守卫 attempts_remaining 在尝试后计算，便于选重试或退出 |
| validate | 检查存在待验收校准。验收成功时开始计算有效期 |
| acquire | 核对已预热、稳定、校准 ID 和版本，在开始时仍有效，并覆盖整个半开采集窗 |
| drift | 漂移或失败释放已缓存的校准和稳定结论。成功采集且漂移检查成功才能正常完成 |
| done／abort | 正常结束或已声明的安全退出。状态机不连接仪器 |

失败按转移数量给最短反例，报告经过的阶段、实际 tick、已用尝试及校准有效期。死锁、有见证的零时间循环和时间预算越界都可反驳计划。先达到 20,000 个路径状态或 512 步的上限时，报告已检查范围和 UNKNOWN。项目可用较小的 max_states 验证限额行为。完全探索时报告正常与中止各自的最长时间。仅可安全中止的模型可能没有成功路径，报告会明确保留成功路径计数。

## W24 资源和供给

`schedule.resources` 声明设备数量、独占端口、时钟模式或共享功率。功率使用同一参考单位的整数或精确字符串。每个使用的资源都需要明确 recovery_ticks，未知量可填 null。每条转移在 `transition_tasks` 中写相对半开区间、任务 ID、依赖和资源需求。显式空列表表示该转移无预约。采集转移需要给出占用。任务必须落在转移时长内。任务依赖写本转移内的任务 ID，跨转移的资源尾部会继续占用。

资源检查把每条可达路径的任务移到公共时间轴后独立重放。并行用量或独占冲突记录资源、发起冲突的任务、参与任务和绝对 tick 区间。共享时钟要求兼容的已声明 mode。释放时间计入整批预算。只有完整核验才报告批次终态与资源最后释放的联合最坏时间。

可传 `--suite-profile profile.json` 复用 W22 验证过的配置格式，指定逻辑端口 channel 或时钟 clock_id 来归一化资源名称。profile_revision 和校准的 profile_revision 需使用同一 `sha256:` 加规范化 JSON 摘要。规范化使用按键排序、紧凑分隔符、保留 Unicode 的 UTF-8 JSON。配置是输入证据，仍要确认它属于同一实验。

可选 `shot_inputs` 把 shot ID 绑定到项目内的 `{"source":"timing.py","globals":"values.json"}`。任务中填写 shot ID。复用 W22 静态请求解析和 profile 时基，检查请求边沿是否落在任务占用窗且逻辑通道有对应资源。编译载荷仍用 W22 命令独立核验。动态 Python 和现场执行超出批次模型范围。

## 独立验收

```text
python tests/fixtures/workflow/run_acceptance.py results-batch
```

见 [合成验收输入](../tests/fixtures/workflow/README.md)。验收保存每例实际命令、退出码、JSON／HTML 和输入摘要。现有 Lean 构建和公理审计仍适用。W23–W24 的新增结论来自有界离散探索与排程重放，报告用 WORKFLOW 标记。

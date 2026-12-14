# Lab_Lean

**Lab_Lean 致力于建设通用实验物理形式化验证基础设施。** 研究人员和 AI 可以把已有科研材料整理为可复查的工程，逐项追问理论预测、数值计算、设备配置、实验时序和测量结果是否一致。

| 日常入口 | 用途 |
|---|---|
| `lab formalize` | 将支持的论文片段、实验代码或研究清单整理成形式化工程，保留来源和待核验目标 |
| `lab check` | 独立核对工程与证据，在支持范围内给出证明、反例、首个失配位置或所缺材料 |

系统分别报告数学证明、数值误差验证和真实实验的经验性检验。它不负责模型训练、科研决策、完整方案设计或硬件控制。

## 首批案例与扩展方向

当前优先支持量子实验、冷原子实验及 Labscript Suite 工作流。可从[多实验清单](docs/STUDY.md)、[仪器标定](docs/SCIENCE-CALIBRATION.md)或[时序与编译载荷](docs/SUITE.md)入手。0.6.0 的可选 Quensen 论文案例从密度矩阵推到自旋压缩、纠缠见证和理想读出。已审数学子集可独立回放，完整研究仍为 `UNKNOWN`。新论文达到同等证明深度仍需人工核对定义、量词和实验条件。

[试跑量子案例](examples/quensen/README.md) · [证明、中文回译与反例](proofs/quensen/README.md) · [实际结果](proofs/quensen/cli-results.json) · [W01–W39 审计](docs/release/AUDIT.md)

**给下一位 AI 的工作原则**　用真实论文检验系统，把可复用的证明和检查方法留给下一项实验。来源、单位、误差与验收规则尽量共用，物理模型归入领域库，设备和文件格式由适配器处理，论文常数留在案例中。光学、凝聚态、电子学和精密测量是后续验证泛用性的方向，具体支持以实际测试为准。

[通用开发提示词与 AI 交接文档](docs/release/QUENSEN_HANDOFF.md)

## 安装

需要 Python 3.10–3.12 和 `lean-toolchain` 所指定的 Lean 4.36.0。先在仓库根目录安装已固定依赖，再使用 `lab`。Lean 默认从 PATH 查找。也可将环境变量 `LAB_LEAN_BIN` 指到可信的同版本可执行文件。

```text
python -m pip install .
lab --help
```

## 使用

```text
lab formalize tests/fixtures/qa/rabi.pdf
lab formalize tests/fixtures/qa/timing.py
lab check rabi.lab/
lab check timing.lab/
```

声明须放在同一个连续方法块内。单独读取其中一份资料时，能核对已给出的声明和请求。缺少另一侧时，全链路结论仍为 UNKNOWN。为了建立完整的合成例，把两份输入放进同一个目录 `study/`，再运行以下命令。

```text
lab formalize study/
lab check study.lab/
lab check study.lab/ --explain CTRL-002
```

论文输入接受可选字 PDF、文本或受限 TeX。当前提取器识别下列明确声明，可放在材料的说明段中。

```text
Target angle / pi = 0.300 +/- 0.005
Model: resonant square pulse with fixed axis
Pi time: [99, 101] tick
```

时序支持同一数字通道的一对静态边沿，时间为同一抽象时钟的整数 tick。

```python
gate.go_high(10 * tick)
gate.go_low(40 * tick)
```

声称校准域 p∈[99,101] tick 时，宽度 w=30 tick 达到上述目标。把第二个边沿移到 41 tick 后重新生成，核验器给出满足前提的反例 p=100，模型角度比 31/100 超出上限 61/200。将 π 时间标定从输入删去后，核验器报告 UNKNOWN。若目录里有多个候选输入，可用 `--entry` 指定相对路径。

项目内的 `proofs/Model.lean` 用有理数和整数 tick 表达从来源得到的事实。材料齐全时，该文件包含待核验命题。check 会对照冻结事实校验该文件，再从受信模板生成和核验具体证明。

报告写到项目内的 `report/`。命令支持 `--json` 和 `--only CLAIM_ID`。check 的退出码为 0（范围内通过）、1（有确证反例）、2（证据不足或未完成）、3（输入或环境错误）。形式化生成成功返回 0，项目可能含缺口。

## 多实验与独立验收

一篇论文含多项实验时，用已复核的清单逐项指定声明、脚本、标定和目标。清单中每次检查拥有单独的 ID。下例精确验证一个半 π 方脉冲。

```text
lab formalize examples/study/positive.json --out positive.lab
lab check positive.lab --expect-sha256 3ae06d9227871a1412b6bafa9040565e0a9a54f9ceef62fa995fcb86cce9139b --json
```

时序迟一个 tick 时，角度为 51/100 π，Lean 核验目标命题的否定。

```text
lab formalize examples/study/counterexample.json --out counterexample.lab
lab check counterexample.lab --expect-sha256 dbc78a8943f08164247ae354ce9fce5d41ff2cc72d5efa573f18c7161c117eca --json
```

JSON 的 `acceptance.eligible` 用于自动验收。摘要由复核原始目标、来源和必检项的调用方保管。原有单项检查继续报告自己的结果。判定、开放接口与局限见 [study-v1 协议](docs/STUDY.md)。

同一实验中，方脉冲角度和 Suite 编译时序须逐一配对。若实例 ID 为 `angle` 和 `gate`，共同时间原点已核对，每 tick 为 10 ns，在实验对象的 `runs` 旁加入 `"links": [{"angle":"angle","shot":"gate","tick_ns":10}]`。核对后重新保存清单摘要。旧混合工程缺少关联时返回 `UNKNOWN`。首处边沿差异见 `STUDY-LINK` 及两份脚本的行号。

## 验证范围

- 目标、π 时间和请求沿均有独立来源定位。文件摘要标识内容版本。检查每次重新抽取来源，重算目标与请求。
- 首版可核验该目标和有界 π 时间在共振固定轴方波模型下的角度关系。Lean 证明使用固定目标区间与受信代码，场地标定真值及该近似的实际有效性需要外部证据。
- PDF 提取使用有限语法，时序分析用 AST。工程生成和检查可离线运行。Spinmixing、GPS 和条件宇称使用下文的独立 JSON 案例。论文自动提取限于上述方脉冲声明。
- 目标与请求的关系、受支持的 Suite 编译载荷、真实设备轨迹分开核验。报告保留经验检验状态。

静态读取 Python 文件时，旧式 `print` 语句和超出静态语法树上限的模块都会留下 `TIME-001` 缺口。前者标明语句行，后者引用模块首条语句。请附上该实验对应的单通道静态请求，并保留它在原代码中的来源位置。

## 只读核验 Suite 编译 HDF5

```text
lab check request.py --shot shot.h5 --suite-profile profile.json --globals expanded.json --out report
```

核验先配对源码、已展开参数、连接表和版本。配对后才从 Prawn 时钟和 NI 载荷重建事件，与独立提取的源请求比较。缺少证据时报告缺口。支持矩阵及复现步骤见 [Suite 编译载荷核验](docs/SUITE.md)。

## 批次准入与排程

```text
lab check tests/fixtures/workflow/healthy.json
```

W23–W24 对声明的批次分支检查预热、标定有效窗、重试、漂移以及设备调度。报告可显示最短违规路径和首个资源冲突。模型格式与复现见 [批次准入与资源调度](docs/WORKFLOW.md)。

## 科学模型、数值证书与标定

```text
lab check examples/science/rabi.json
lab check examples/spin_exchange/t2-peak.json
```

W25–W31 增加 Rabi、Ramsey 和 Spinmixing 的公开案例、数值证书、仪器区间与虚拟标定核验。报告给出模型与论域，并保存具体 Lean 证明源码及反例。见 [科学模型与证书核验](docs/SCIENCE.md)。

## Spinmixing、GPS 与 Wigner 条件读出

```text
lab check examples/gps_wigner/nominal/case.json
```

W32–W34 对照独立冻结的理论目标、事件侧车、设备标定与联合计数。首个失配指向对应的原始门沿、寄存器字段或观测条件。见 [GPS 与条件读出核验](docs/GPS-WIGNER.md)。

## 论文、代码与两条命令的评分

```text
python benchmark/evaluate.py --manifest benchmark/dev/corpus.json --gold benchmark/dev/gold.json --out results-benchmark
```

公开开发集包含 PDF、文本、实验时序和保留语义缺口的样例。评分器实跑两条命令，并列出字段精确率、召回率、错误放行、首错定位和重复一致性。密封样本以论文和代码来源族登记，与开发集独立存放。见 [开发集](benchmark/dev/README.md)、[验收口径](docs/acceptance/README.md) 和 [发布范围](docs/release/README.md)。

## 复测

```text
python -m pip install -r requirements-dev.txt
lake build
lake env lean LabLean/Audit.lean
python -m pytest -q
```

合成 PDF 的原文和生成器在 `tests/fixtures/qa/`，可以在无网络环境复现。接口定义见 `schemas/v1/README.md`。

安装后用 `python ci/demo.py --out results` 复跑六个输入场景。输出包含原始命令和实际退出码、生成的项目、Lean 模型、机器报告和 HTML 报告。`results` 应为新目录。

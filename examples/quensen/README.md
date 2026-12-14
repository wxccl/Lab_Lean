# 用一篇已审论文核验两种范围

本例针对 [Quensen 等的论文](https://doi.org/10.1038/s41567-026-03302-7) 的固定版本。先看[证明与反例](../../proofs/quensen/README.md)或[交接说明](../../docs/release/QUENSEN_HANDOFF.md)。本例把经人工审阅的论文目标绑定到现成 Lean 声明。任意新论文还需要建立对应关系。

## 1　只用命令行查看缺件

在仓库根目录用 Python 3.10–3.12 安装本版。以下使用 PowerShell，Linux 可直接使用相同的 Python 命令。

```powershell
python -m pip install .
lab check examples/quensen/verified.case.json --json
```

全新检出缺少论文，预期退出 2，首缺 `QUENSEN-PAPER`。自行取得论文后，将文件放在本目录，命名为 `paper.pdf`。SHA-256 应为 `3ad333a3a16fb5d87ed0b8653e86d342c28241f3fecd02f6d1711e765546094d`。PDF 版本不同需重新核对页码和命题。此时若还没安装证明，首缺变为 `QUENSEN-LOCK`。论文、原始计数和现场载荷均不随仓库分发。

## 2　验收方一次性重建

已有独立安装可跳过。选用可信检出和专用、空白、由验收者控制的目录。默认目录为用户主目录下的 `.lab-lean/quensen-v1`，检查器也接受验收者设置的绝对路径 `LAB_QUENSEN_HOME`。这个目录应与待审工程分开。初次下载依赖需要联网。根项目不依赖 Physlib，以下步骤仅针对可选证明包。

```powershell
$env:LAB_QUENSEN_HOME = Join-Path $HOME ".lab-lean/quensen-v1"
Push-Location proofs/quensen
lake exe cache get
lake build Physlib.Relativity.PauliMatrices.Basic QuantumInfo.States.Mixed.MState
lake env python rebuild.py "$env:LAB_QUENSEN_HOME"
lake env python review.py "$env:LAB_QUENSEN_HOME"
Pop-Location
```

Linux 上设置 `export LAB_QUENSEN_HOME="$HOME/.lab-lean/quensen-v1"`，用 `cd proofs/quensen` 和 `cd ../..` 进出子目录，变量替换成 `"$LAB_QUENSEN_HOME"`。每步都应成功后再继续。`rebuild.py` 使用 PATH 中实际 Lean 4.36.0 和 LEAN_PATH 中已构建的受信依赖，重新编译 72 个模块并核对 674 个声明。内存有限时加 `--jobs 1`。已有 `round2` 目录时拒绝覆盖，重建请选择新目录。

验收方检查固定依赖、源码、`round2/Review.log` 中的命题签名和公理、八份 `Kernel*.log`，再独立保管同次构建的 `round2/verified.json` SHA-256。审核通过后，在仓库根目录运行一次下列安装命令，替换两个尖括号字段。使用重建末尾输出的实际 Lean 可执行文件绝对路径。

```powershell
python -m lab.science.quensen_install --lock-sha256 "<验收方确认的64位摘要>" --lean "<实际Lean绝对路径>"
```

本地编译对象和工具链摘要可能因平台而异。请勿使用候选工程提供的锁、路径或命令。安装独占创建本地信任文件，后续 `check` 只比较证据摘要，不执行候选文件。安装端、编译器和依赖环境需要由验收方保护。构建日志和锁都没有远端签名。

## 3　日常只用两个命令

先独立确认清单确实覆盖目标。这里的两个摘要分别对应仓库中两份固定的 LF 文件。自定义清单需由验收者另外确认。

```powershell
lab formalize examples/quensen/verified.study.json --out math.lab
lab check math.lab --expect-sha256 f34def7101bb21020437eed09ac0c039b9446b201eff672d2a0132ccfd979799 --json
lab check math.lab --expect-sha256 f34def7101bb21020437eed09ac0c039b9446b201eff672d2a0132ccfd979799 --explain NP03302.Review.E23-N12-K10-ORIGINAL
lab formalize examples/quensen/full.study.json --out full.lab
lab check full.lab --expect-sha256 645b389299731b349be896311873e4e907761aaaad6e258a017a2b8caecd0164 --json
```

在 `math.lab/report/index.html` 或 `full.lab/report/report.json` 查看详情。带有效 PDF、重建证据与独立摘要时，应得到下列结果。

| 输入 | 退出 | 应看到的状态 |
|---|---:|---|
| `verified.study.json` | 0 | 24 个数学目标和 2 个绑定检查通过，限已审范围 |
| `full.study.json` | 2 | `UNKNOWN`，首缺 `NP03302.Review.E22-GENERAL` |
| `lab check math.lab --json` | 2 | 缺少工程外的确认摘要，不能取得独立验收资格 |
| `lab check examples/quensen/untrusted-lock.case.json --json` | 3 | `INVALID`，案例试图自行指定验收锁 |

最小案例是 [verified.case.json](verified.case.json)。它的 `scope` 可选 `verified-math`、`theory` 或 `full`。第二个范围再要求一般式（22）（23），第三个再要求硬件、计数和同态证据。原生案例只作诊断。清单不能删掉所选范围的内置必检项。

## 4　怎样读结果

域检查 `PASS` 与判据 `NOT_APPLICABLE` 可以同时出现。式（22）的根号输入为负，Lean 成功证明了这件事。式（23）的原函数阈值低于给定方差，`NO_VIOLATION` 表示这条判据不能排除 k=10。换用宇称见证式（4）还需额外观测与共同制备假设。三者含义不同。

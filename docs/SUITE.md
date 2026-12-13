# Suite 离线编译载荷核验

## 运行

```text
lab check request.py --shot shot.h5 --suite-profile profile.json --globals expanded.json --out report
lab check request.py --shot shot.h5 --suite-profile profile.json --globals expanded.json --out report --explain SUITE-COMPARE
```

脚本、展开参数、连接表配置、历史编译 HDF5 分别作为证据输入。配置里可以固定独立导出的连接表逻辑摘要，也可另传 `--connection connection_table.h5`。展开参数可用 JSON，或者含该组确定取值的 HDF5。只有扫描表达式的 `/globals` 归类为配方。检查器不会执行配方或 Python 时序。待检查 shot 的连接表与 globals 自身用于比较，独立的预期来自外部冻结记录。

不确定历史 HDF5 对应哪个脚本时，可以先查某个候选。配对失败会列出 `PAIR-SCRIPT`、`PAIR-GLOBALS`、`PAIR-CONNECTION`、`PAIR-VERSION` 或 `PAIR-PAYLOAD`。此时 `SUITE-COMPARE` 为 UNKNOWN，`first_mismatch` 为空。实际事件比较需要同一份源、同一组展开参数、同一连接表与相符的版本。

## 交互与状态

将待验 shot 原件或字节相同的副本提供给 `--globals` 或 `--connection` 会得到 INVALID。即使设备配置已有摘要，显式提供的连接表也必须可核验，缺表时返回 UNKNOWN。归档摘要可以识别相同副本。重新导出的参数和连接表仍需由提供者确认独立来源。

| 结果 | 退出码 | 解释 |
|---|---:|---|
| PASS | 0 | 已声明的通过范围内，独立回读和请求有效轨迹一致 |
| FAIL | 1 | 找到首个可定位事件反例。JSON 中的 `first_mismatch` 同时提供源和载荷位置 |
| UNKNOWN | 2 | 配对证据缺失、候选不相符、源控制流未展开或设备模式未受支持 |
| INVALID／ERROR | 3 | 用户输入或核验环境错误 |

本地报告目录有 `index.html` 和 `report.json`。报告显示已配对字段、第一处差异、上下游定位、进一步需要的材料。会核对源与 shot 内容的稳定性。编译摘要与归档摘要分列，忽略追加的实测与分析区对编译摘要的影响。

## 当前设备和模式

| 设备 | 已验证性质 | 剩余边界 |
|---|---|---|
| PrawnBlaster | 主时钟内部振荡器、正整数时基、固定模式指令、重复、首沿和完成沿 | 外时钟、从时钟、WAIT 恢复缺时间证据时保留未知 |
| NI PXIe | 缓冲 DO 位字段与开关轨迹。固定样本下的 AO 电压、静态回退歧义、重复尾样本 | AI 数据、真实输出、未验证的模拟舍入规则 |
| NovaTech DDS | 支持模式的编译寄存器、量化频率／相位／幅度、更新间隔与首行核对 | 相位连续性和有效更新需独立时钟与设备状态，未实现通用源级映射 |
| 相机 | 支持布局的触发时刻、类型和帧标签 | 有效曝光、采集恢复与图像配对需要历史证据 |
| 双通道 AWG | 静态游标、空行、零宽等待、回调阶段和约束 | FunctionRunner 描述不等于装载或波形。没有独立波形时保留缺口 |

目前端到端源级比较针对直写的 DigitalOut 与 AnalogOut。时间单位使用 `tick`、`ns`、`us`、`ms` 或 `s`。脚本必须为要验收的端口给出与第一采样沿同步的初值。AO 的请求值需要可用 float32 精确表示。复杂分支、回调、动态设备声明仅做静态识别和缺口诊断。

时钟、NI 路径和版本配置见项目的 [时钟与 NI 说明](suite-clock-ni.md) 与 [DDS、相机和 AWG 说明](suite-devices.md)。

## 可复现的合成验收

`tests/fixtures/suite/compile_trusted.py` 用固定的 Labscript 3.4.2 与 labscript-devices 3.3.0 离线编译合成 fixture。脚本使用自己的临时 Suite 配置和声明，输出真实编译格式。这里提供的是受信合成例的编译器驱动。核验器始终按 HDF5 结构读回负载。详情见 [上游编译验收](../tests/fixtures/suite/README.md)。

一次正常验收恢复 Prawn 上升沿 0、100、200、300 tick 和 NI gate 在 0、100、200 tick 的低、高、低。单错样例中，源码第 3 行要求 101 tick，独立编译载荷 `/devices/ni/DO[1].port0` 为 100 tick。报告的首个失配为 100 tick。

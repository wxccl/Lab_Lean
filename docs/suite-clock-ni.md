# PrawnBlaster 与 NI DAQmx 载荷核验

## 版本和证据

本阶段的读取契约以 labscript-devices **v3.3.0**（提交
`9d7ce7a3fe7b59a19be21d66ab0abe2a251e91ea`）的编译与 Worker 源码为依据。
HDF5 内相同形状的表可以来自不同版本。声明版本需要独立的 profile 和与 shot 关联的版本证据。
允许读取 PrawnBlaster 的有符号 32/64 位平台整数存储，以及保持同样字域的
uint32 表。对其他版本不凭列名扩大适配范围。

| 环节 | 固定参考 |
|---|---|
| PrawnBlaster 编译器的指令格式、停止标志与容量 | [v3.3.0 编译器源码](https://github.com/labscript-suite/labscript-devices/blob/9d7ce7a3fe7b59a19be21d66ab0abe2a251e91ea/labscript_devices/PrawnBlaster/labscript_devices.py#L407-L470) |
| PrawnBlaster 时间单位和上升沿 | [v3.3.0 参考解析器](https://github.com/labscript-suite/labscript-devices/blob/9d7ce7a3fe7b59a19be21d66ab0abe2a251e91ea/labscript_devices/PrawnBlaster/runviewer_parsers.py#L55-L122) |
| NI 编译器的 port 位域与模拟列 | [v3.3.0 编译器源码](https://github.com/labscript-suite/labscript-devices/blob/9d7ce7a3fe7b59a19be21d66ab0abe2a251e91ea/labscript_devices/NI_DAQmx/labscript_devices.py#L430-L484) |
| NI Worker 的静态回退、最终重复样本与上升沿 | [v3.3.0 Worker 源码](https://github.com/labscript-suite/labscript-devices/blob/9d7ce7a3fe7b59a19be21d66ab0abe2a251e91ea/labscript_devices/NI_DAQmx/blacs_workers.py#L189-L321) |

## PrawnBlaster

- 从 `/devices/<name>/PULSE_PROGRAM_<i>` 读取一维复合数组。
  每行有 `half_period` 与 `reps`。profile 给出板卡、时钟 ID、逻辑起点、
  每个半周期对应的整数 grid ticks、适用的最短半周期和程序容量。
  若存在次级触发，`start_tick` 必须已有配准证据，含相应延迟。
- 普通指令从当前 tick 开始，按间距 `2 * half_period * half_cycle_ticks`
  展开 `reps` 个上升沿。独立约束避免越界、溢出和解码规模过大。
- `(0, 0)` 结束程序。提前结束或短表缺结束标记视为不可解码。
  只有到达独立指定的上限时，才采用 v3.3.0 依赖的保留结束槽约定。
- `reps == 0` 且半周期非零是等待指令。当前适配器回报该行并停止判断。
  输入触发、等待恢复、实际抖动与输出相位需要相应设备记录。

## NI DAQmx

- `/devices/<name>/DO` 为各 port 的整数位域。profile 把逻辑通道映射到
  `portN/lineM`。要求名称与表的编译列一致，识别指定位和未绑定的置位。
- `/devices/<name>/AO` 为标有 `aoN` 的 float32 列。
  解码将浮点字的实际有限值写成确切十进制。比如编译字
  float32(0.1) 输出 `0.100000001490116119384765625`。
  当前严格比较范围使用可被 float32 精确表示的请求值。
- 每条缓冲路径要求有独立绑定的采样时钟。列的记录数与上升沿数相等。
  最后一行是上一行的重复值，编译表与 Worker 对它的解释需要同时核对。
  Worker 提交前 N−1 个样本，最后一个时钟用于完成。初始样本代表一次请求赋值，
  后续样本按状态变化生成事件。用于比较的请求也应显式给出初始状态。
- 全零数组会触发 Worker 的静态写入分支，本阶段对该分支报缺证。
  一行静态写入、AI 实际采集、设备手动态、电气响应、端点斜率，以及通用 ramp 的
  独立采样展开均需额外适配和证据。

## 最小核对表

在起点 0、比例 1 的时钟下，Prawn 程序 `[(5, 4), (0, 0)]` 对应
上升沿 `[0, 10, 20, 30]`。NI 的 `port0` 表 `[0, 2, 0, 0]` 在
`port0/line1` 给出 `[false, true, false]`，对应 tick
`[0, 10, 20]`。tick 30 为完成沿。从最终报告的 HDF5 路径和行号可以重新核对该样本。

实际离线复跑使用 labscript 3.4.2 和 labscript-devices 3.3.0 的上游编译器，
在 10 ns 整数网格上生成 Prawn 程序 `[(50, 4), (0, 0)]`。独立解码得到
`[0, 100, 200, 300]` 四个上升沿。NI 数字门在 100 tick 拉高并在 200 tick
拉低。一个额外的合成模拟通道在 0、100、200 tick 分别读回 0.5、1.5、1 V，
末尾检测到重复的完成样本。两组结果来自编译载荷，不依赖驱动或设备测量。

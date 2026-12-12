# W19–W21 设备载荷核验

支持表结构绑定到 labscript-devices 源码提交 `ea31611c8ebcccff9445958077f471b7732db669`。布局标签需要与 shot 的插件版本证据相符。没有匹配证据时保留 `DEVICE_LAYOUT_UNVERIFIED`。

## NovaTechDDS9M

[NovaTech 编译器](https://github.com/labscript-suite/labscript-devices/blob/ea31611c8ebcccff9445958077f471b7732db669/labscript_devices/NovaTechDDS9M/labscript_devices.py)、[Worker](https://github.com/labscript-suite/labscript-devices/blob/ea31611c8ebcccff9445958077f471b7732db669/labscript_devices/NovaTechDDS9M/blacs_workers.py)、[Runviewer 解析器](https://github.com/labscript-suite/labscript-devices/blob/ea31611c8ebcccff9445958077f471b7732db669/labscript_devices/NovaTechDDS9M/runviewer_parsers.py)。

- `TABLE_DATA` 中通道 0、1 每行各有 `freq`、`phase`、`amp` 整数词。分别解释为频率 Hz 的十分之一单位、每圈 16384 份和归一幅值的 1023 份。原始词保留，横跨一圈的相位按模一圈显示。相位模式不改变寄存器的解释。
- 异步或同步首行复用模式跳过一条确认为重复的预置行。时钟由独立路径提供。异步需要下降沿证据，同步需要上升沿证据。同一时钟域出现重复 tick 或数据行数量失配即关闭该适配路径。
- 若配置提供已核实的 `minimum_update_ticks`，还会核对相邻更新间隔，并为过早更新指出首对 tick。
- 静态通道 2、3 的 `STATIC_DATA` 单行配置不具有 shot 内的跳变时刻。事件里的 tick=0 仅用于记录排序。只输出配置明确声明的通道，从而避免把未接通道的默认字当作实际输出。
- 比较范围是编译寄存器和选定时钟域。DDS 装载、有效沿、延迟、相位连续性和原子处场保留证据缺口。

```json
{"dds":{"dds0":{"layout":"novatech-ea31611","clock":"line_a","clock_edge":"rising",
"update_mode":"synchronous","phase_mode":"continuous","first_line_repeat":false,
"channels":[0],"static_channels":[2]}}}
```

## TriggerableCamera

[采集表生成器](https://github.com/labscript-suite/labscript-devices/blob/ea31611c8ebcccff9445958077f471b7732db669/labscript_devices/common/triggerable_camera/labscript_devices.py)保存 `t`、`name`、`frametype` 和 `trigger_duration`。提供 `layout:"triggerable-camera-ea31611"` 与正有理串 `tick_seconds`。时间和持续时间需能在声明的 tick 上表达，允许存储浮点一 ULP 的误差。可选 `recovery_ticks` 检查相邻触发的保护间隔。

输出 `camera_trigger_request` 及行位置。触发标签和持续时间来自载荷。实际曝光时窗、相机感受极性、恢复响应及图像配对仍需另取证。自定义插件需要具体版本及布局，无法按名称套用。

## 外部 AWG

[FunctionRunner 载荷生成器](https://github.com/labscript-suite/labscript-devices/blob/ea31611c8ebcccff9445958077f471b7732db669/labscript_devices/FunctionRunner/labscript_devices.py)使用 `FUNCTION_TABLE`。`layout:"functionrunner-ea31611"` 只可以检查回调阶段数及顺序（启动、停止）。不会解析或输出函数源、参数或远程信息。启动回调时间标记为负无穷，停止标记为正无穷。它们不在硬件时钟上。

`plan_awg(rows, trigger_tick)` 是独立的合成请求表运算。每行两列，各列独立推进。空条目使用 null，零宽行只计等待，整段时长取两路最大值。设备端波形、装载确认及触发属于独立证据。此运算不会生成 AWG 编译轨迹。

相机和回调表的上游格式可使用变长字符串。读取层因安全约束拒绝变长载荷时，报告该表的证据缺口。测试采用固定宽度的等价数值和标签表。

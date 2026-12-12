# 独立载荷验收夹具

`tests/test_suite_acceptance.py` 用手写 Prawn 指令、NI 端口词和独立请求构造常规回归。它检查正确配对、第一处失配、缺少脚本或载荷、连接和版本差异、外部链接、文件完整性与重复性。

`compile_trusted.py` 在独立的临时配置中使用真实的 Labscript 3.4.2 和 labscript-devices 3.3.0 生成另一套合成载荷。脚本只接收新的输出路径，只编译自身定义的合成装置和事件。两个数字输出是该 NI 设备类编译规则的要求。使用具有匹配 Suite 依赖的专用环境，从仓库根目录执行。

```text
python tests/fixtures/suite/compile_trusted.py results/known
python tests/fixtures/suite/compile_trusted.py results/candidate
python tests/fixtures/suite/compile_trusted.py results/one-tick --request-one-tick-late
```

创建 `results/` 父目录后执行。用于核验的可信配置采用 10 ns 基准 tick。Prawn 脉冲半周期计数的缩放系数为 1，起点为 0，256 MiB 范围内读取。Prawn 绑定 `/devices/prawn/PULSE_PROGRAM_0`，单路指令上限为 30000。连接表摘要取自 `known/trusted-shot.h5`，两路请求通道 `gate`、`spare` 分别映射 NI 的 `port0/line1`、`port0/line2`。传入独立空参数字典 `{}`。编译器分别输出 `[(50,4),(0,0)]` 与 `[(0,),(2,),(0,),(0,)]`。用于故障注入的独立请求将上升沿从 100 tick 改到 101 tick，并保持编译侧 100 tick。首个失配应落在 `request.py:3` 与 `/devices/ni/DO[1].port0`。

生成的 HDF5 保存在本机报告区。可重复生成的源代码和手工夹具是版本库的测试材料。编译与静态回读使用合成数据，证据覆盖命令与编译产物。

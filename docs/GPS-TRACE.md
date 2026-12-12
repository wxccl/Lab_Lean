# GPS 轨迹与相位重建

本模块接收独立准备的归一化驱动事件表与通道标定。理论目标不进入重建函数。事件表是一种可用于离线验收的明确输入格式。这一层尚不读取厂商载荷，也不推断真实板卡上已装载或实际发生的事件。

## 输入

- 事件表声明 schema_version、profile_revision、tick_ns、epoch_tick、prepared_total、manifold 和 events。
- 编译轨迹代理使用整数 tick，按实际时刻排列。每行给出 tick、channel、kind、value。原始驱动字不能用已得的目标角度代填。
- 标定声明同一版本和时基、半开有效窗 valid_ticks、channels 和 references。每条通道给出独立绑定的 operation、modes、setup_ticks。除 CLEAR 外还指定 phase_modulus、phase_sign、reference 与单位增益。
- MW1–4 和 READ 的 gain_hz_per_word 单位为每字每秒若干圈。SM 使用 gain_rad_per_second_per_word，保持弧度作用量的精确有理值。CLEAR 的关联模式和开关窗口独立重建，无驱动字。
- gate 的 value 是布尔量。amplitude_word 为有界有符号整数，phase_word 在 [0,phase_modulus) 内。驱动字需在开门前确定，并满足显式的建立间隔。若模型声明零建立时间，输入顺序决定同一 tick 里的先后读取。无这种硬件证据时应在实际迁移中声明不支持。
- references 的 origin_turns 与 drift_hz 定义从 epoch_tick 开始的参考。reference_reset 事件写入参考通道，记录绝对圈数偏置与对应 tick。mode=pulse-latched 表示按开门时刻在已绑定的模型参考系取样并锁定。mode=continuous 仅支持相对参考漂移为零的恒相位段。门内未知时变传播、未解析 WAIT 与事件重叠会产生 UNKNOWN。

## 输出与推导

每个操作保留 start_tick、end_tick、原始通道、作用模式、单位明确的角度或作用量及相位。每个量的源地址从原始开启沿、关闭沿、驱动字、参考复位行及通道标定生成。参考初始值、漂移和有符号驱动字分列输出。重建采用精确有理数计算。

    duration_s = (end_tick - start_tick) × tick_ns / 10^9
    angle_turns = amplitude_word × gain_hz_per_word × duration_s
    SM_action_rad = amplitude_word × gain_rad_per_second_per_word × duration_s
    phase_turns = (phase_sign × phase_word / phase_modulus
                   + reference_origin_turns
                   + drift_hz × elapsed_reference_seconds) mod 1

早于有效期起点或结束晚于有效期终点的作用窗不得使用该标定做结论。轨迹重建成功表示在声明的模型范围内能够传出有限操作序列。真实设备波形、装载、持续相位与粒子响应需要另外关联证据。

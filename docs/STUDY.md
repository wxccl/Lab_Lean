# study-v1 多实例核验协议

一个清单列出本次要核验的实验和实例。调用方复核原始声明、材料、适用条件和验收义务，随后独立保存清单原始字节的 SHA-256。生成的 `study.lab` 包含清单、来源快照和可审阅的形式化文件。使用 `lab check study.lab --expect-sha256 <摘要> --json` 获取验收结果。只有 `acceptance.eligible=true` 表示列出的范围完整通过。省略摘要可以查看逐实例诊断。

[通过示例](../examples/study/positive.json) · [反例](../examples/study/counterexample.json) · [两条命令和示例摘要](../README.md)

## 输入清单

| 字段 | 内容 |
|---|---|
| schema_version、profile、coverage | 分别为整数 1、study-v1、declared |
| id | 研究 ID |
| sources | 源 ID 到 path 与 sha256 的映射。路径相对清单，使用正斜杠。摘要取原始字节 |
| experiments | 实验列表。每项含 id 和非空 runs。同一实验组合方脉冲与 Suite 核验时，另填 links |
| runs | 每项含 id、kind、inputs、require。适用时提供 binding 和 target |
| inputs | 角色到来源 ID。共享标定和参数需由各实例明确引用经复核的适用来源 |
| require | 非空必检义务 ID。可以加严检查器内置义务 |

实验和实例按 `实验.实例.义务` 定位。ID 使用英文字母、数字、下划线或短横线。最多 32 个来源和 32 个实例。输入可以使用中文路径。重复 ID、重复键、非法引用、重定向路径和不受支持的清单版本会被拒绝。清单与来源同步更新后，调用方须重新复核后保存摘要。

| kind | inputs 角色 | 额外字段与证据 |
|---|---|---|
| rabi-square-v1 | paper、sequence | binding 含 model_line、goal_line、calibration_line、channel、clock。行号从 1 开始，标定缺失可用 null。target 含 quantity=theta_over_pi、nominal、tolerance、quantifier=forall |
| suite-shot-v1 | script、shot、suite_profile、globals，connection 可选 | target 含 quantity=high_width、channel、value、unit、tolerance。时间用 tick、ns、us、ms 或 s。有理数采用字符串。容差为相同单位的非负绝对容差 |
| batch-v1 | case，suite_profile 可选 | 以批次 JSON 的独立声明为依据 |
| science-v1 | case | 以已有科学案例 JSON 的独立命题为依据 |

本地 NP03302 适配使用 `science-v1` 的 `quensen03302-v1` 子类型，额外绑定 `paper` 来源到审核过的固定 PDF。安装和样例见 [NP03302 本地回放](../examples/quensen/README.md)。

方脉冲模式使用同一份文本中的连续声明块和整份静态脚本。量化采用整数 tick，角度和容差用精确有理数。文本来源的声明位置和通道必须与绑定一致。借用来自另一实验的值或忽略未获得证明的标定适用性，会留下未闭合义务。物理模型及标定条件由实验者确认。此入口保留 PDF，可使用复核过的文本转录件进行行级绑定。转录对应关系需单独复核。

Suite 模式从已配对的编译数据提取唯一完整数字高窗，使用声明时基转换，与独立目标比较。证据的范围为编译指令。需要实际光窗、相位或测量结果时，应另附相应证据。已有设备配置若自带目标，必须与清单目标一致。

### 同一脉冲的角度与编译核验

将角度实例和对应的 Suite 实例放在同一个实验对象中。验收人核对原论文条件、适用标定、独立脉宽目标和共同时间原点，再填写 `links`。每个方脉冲或 Suite 实例只能关联一次。

```json
"links": [{"angle": "angle", "shot": "gate", "tick_ns": 10}]
```

检查器从角度输入和 Suite 请求各自重建边沿，并精确核对时钟 ID、每 tick 的纳秒数、数字通道和起止 tick。角度脚本若显式赋值 `tick`，该数值在关联中按秒解释。还须通过 Suite 的请求与配对编译轨迹核对。发现确定差异时，`<实验>.<角度实例>.STUDY-LINK` 返回 FAIL。边沿差异报告两份脚本的位置。

同一实验同时包含上述两类实例时，缺少关联、关联未覆盖全部相关实例、缺少唯一数字高窗或编译配对未闭合，均不能获得组合 PASS。历史混合清单仍可读取，未声明关联时报告 `<实验>.STUDY-LINK` 为 UNKNOWN。单类实例维持原有接口。此关联当前只覆盖一个完整数字高窗以及共同零点的整数 tick。跨时钟偏移、多窗选择、设备端真实响应及人工转录与原文的一致性需要额外证据。

批次含 `shot_inputs` 或 GPS 科学实例含其他证据文件时，目前请走各自的原生入口。组合检查会对这些模式报告 `UNSUPPORTED`。旧单实例入口、机器报告字段和角色格式继续受支持。

## 输出与使用

- `study.json` 保留原始清单字节。`source/` 保存输入快照。`cases/0001.json` 等按清单顺序保存实例、重建事实及对应 Lean 命题视图。
- 检查器验证输入摘要、绑定、原始目标和形式化视图，使用本次复制并校验的快照运行各已有检查器。生成的候选状态和旁置锁文件不参与信任判定。受信摘要由工程外调用方提供。
- `report/report.json` 与 `report/index.html` 输出逐实例判定、必检项、缺件和首个失配。内核已核验的 Lean 源文件使用内容摘要命名。可以用 `--explain pulse.run1.CTRL-002` 展开一条命题的诊断。
- 退出码 0 表示已确认范围通过，1 表示发现反例，2 表示仍有待核验项，3 表示输入或工具错误。原有命令的 0 仍可表示局部诊断通过。组合覆盖以清单列出的命题为分母。需经验测量时显式把实测义务加入 require。
- 现有 `--entry` 和 `--only` 适用于原生诊断。组合检查按独立清单运行全项。清单摘要防止候选工程改写验收要求。它不能证明清单审核人的身份或论文内容都已被收录。

## 开发接口

`lab.study.generate_study(path, staging)` 使用调用者的空暂存目录，产出冻结快照和形式化视图。`lab.study.check_study(root, expected)` 从清单和当前证据重新验证，返回与原报告兼容的字典。命令行负责发布暂存目录和写报告。新领域使用显式受信分派、最低必检项和来源角色。须提供正例、反例、缺证据以及旧格式回归。科学命题、物理假设和经验测量在报告中保留各自的证据等级。

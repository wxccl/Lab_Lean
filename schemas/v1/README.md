# 最小项目协议 v1

`src/lab/contract.py` 是本版的运行时验证入口。项目声明范围为 `rabi-square-v1`，策略固定为 `rabi-square-v1.0`。演示夹具与未来通用格式使用不同版本。

| 文件 | 字段 |
|---|---|
| project.json | schema_version、profile、sources、goal、calibration、pulse、gaps |
| sources 元素 | id、path、role、sha256。路径为 source/ 下的相对路径 |
| goal | quantity、nominal、tolerance、model、location、model_location。可以为 null。location 指向目标，model_location 指向首个匹配的模型声明。旧版缺后者时从已锁定的来源重建 |
| calibration | lo、hi、unit、location。可以为 null |
| pulse | channel、start、end、unit、on_location、off_location。可以为 null |
| location | source_id 与行号或页码。可附列号 |
| gaps 元素 | id、reason、message。可含定位信息 |
| lock.json | schema_version、profile、policy、sources、project_sha256 |
| report/report.json | schema_version、technical、overall、checked_scope、exit_code、sources、root_causes、findings |
| findings 元素 | id、status、message、locations。可含 witness、evidence_kind、expected、actual、blocked_by、impact、fix、recheck |

有理数采用整数字符串或分数 p/q，正分母。时间采用同一时钟的整数 tick。项目摘要用 UTF-8 的排序 JSON 键、紧凑分隔符和原字符编码计算 SHA-256。每个来源摘要来自快照文件的字节。核验结果不是项目输入字段。源变更后复用旧摘要或仅改项目提取值均不获证。

旧单实例工程保持原字段和命令。跨声明块的参数现在需要独立归属证据。旧快照重查时会复核原文，有冲突时要求重新生成。新报告附加 `acceptance`，旧的 `PASS / FULL` 仍指单实例的局部事实。多实验及严格范围验收见 [study-v1](../../docs/STUDY.md)。

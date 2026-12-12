# W23–W24 独立合成验收

从仓库根目录运行：

```text
python tests/fixtures/workflow/run_acceptance.py 新目录
```

可用 `--lab` 指定已安装的命令路径，验证发行包的控制台入口。每个案例目录记录完整的输入、命令、实际退出码、输入 SHA-256、标准输出、标准错误和 JSON／HTML 核验报告。汇总见 `summary.json`。

这些案例使用合成实验和独立写出的预期结论。它们可用于核验批次模型、调度见证以及用户可见报告。

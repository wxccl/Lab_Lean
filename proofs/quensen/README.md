# 从密度矩阵到实验判据

[固定论文](https://doi.org/10.1038/s41567-026-03302-7) · [如何复跑](../../examples/quensen/README.md) · [96 组验收摘要](coverage.tsv) · [下一位开发者](../../docs/release/QUENSEN_HANDOFF.md)

**结论范围**　这是一个人工建模、由 Lean 核验、供检查器回放的论文实例。72 个模块、674 个登记声明和 24 个应用层数学目标分别计数。一个应用目标通常依赖多个辅助引理。完整研究仍为 `UNKNOWN`。

## 可以移植到别的论文的部分

| 问题 | 可复用的实际来源 | 适用边界 |
|---|---|---|
| 密度态和算符如何定义 | [PhysicalCore](src/PhysicalCore.lean)、[Physical](src/Physical.lean) | Physlib 的 Pauli 矩阵和 QuantumInfo 的 `MState`，有限比特，集体自旋含 1/2 因子 |
| 怎样排除完全可分态 | [Spin](src/Spin.lean)、[Physical.squeezed_not_fullySep](src/Physical.lean) | 同一态，N≥2，分母严格为正，压缩比小于 1 是充分条件 |
| 任意分块与混态怎样进入全局判据 | [Registers](src/Registers.lean)、[Layout](src/Layout.lean)、[Global](src/Global.lean) | 分量可以采用不同站点分块，重标由站点双射产生。式（4）还要求 N/2≤k<N |
| 如何证明一个最优化问题保持原义 | [OriginalSpin](src/OriginalSpin.lean)、[OriginalSpinReduction](src/OriginalSpinReduction.lean)、[OriginalSpinDomain](src/OriginalSpinDomain.lean) | 固定正自旋、非负归一极化，实振幅的可行值集与原问题双向等价，在 [0,1] 上取到最小值 |
| 全比特空间如何与自旋空间比较 | [DickeBasis](src/DickeBasis.lean)、[FullSpinReduction](src/FullSpinReduction.lean)、[FullSpinEquality](src/FullSpinEquality.lean) | 同一粒子数的值集相等。不同粒子数的归一最优值次序仍待证 |
| 数值搜索怎样变成严格区间 | [SpinChain](src/SpinChain.lean)、[SpinLowerCertificate](src/SpinLowerCertificate.lean)、[SpinGrid](src/SpinGrid.lean) | 三对角有理主元、格内二次插值余量和可实现量子态，包含连续中心域 |
| 时序怎样对应观测量 | [PulseTimeline](src/PulseTimeline.lean)、[PulseEndToEnd](src/PulseEndToEnd.lean)、[EndPoint](src/EndPoint.lean) | 七场景的理想传播和测量回拉。实际门宽、失谐、相位及共同总体仍需追溯 |

## 从定义读到结论

令 $S=⟨J_x^2+J_y^2⟩$，$V=⟨J_z^2⟩-⟨J_z⟩^2$，$D=S-N/2$。完全可分态满足 $(N-1)V≥D$。在 $D>0$ 时，$ξ^2=(N-1)V/D<1$ 与此矛盾。[证明](src/Physical.lean)先从单站点和乘积态建立矩不等式，再处理混合方差。不同粒子数采用同一组扇区权重的条件见 `sector_bound29`。

记 $J=N/2$、$K=k/2$。Lean 的 `F k x` 对应物理记号 $F_K(x)$，参数 k 是自旋的两倍。要求横向均值恰为 $Kx$，取纵向方差除以 K 的下确界。定义 $G_K(u)=F_K(√u)$。计算前独立确认根号域，避免实数库的全定义平方根掩盖负输入。

- [式（24）至（26）](src/ExtremeDiscrete.lean)中，单块贡献 $R(n)=n(n+2)/4-(n\bmod 2)/4$。令 $N=qk+r$，$0≤r<k$，则 $X=qR(k)+R(r)$。见[单块上界与达到](src/PhysicalDicke.lean)和[多块达到](src/PhysicalAttain.lean)。
- [式（27）](src/Global.lean)要求纵向二阶矩为零，才从 k 可生成性得到 $S≤X$。仅有纵向均值为零不够。
- [式（22）和（23）的输入](src/ExtremeBridge.lean)分别是 $u_{22}=(S-J(K+1))/(J(J-K))$ 与 $u_{23}=(S-X)/J^2$。两式比较的是 $JG_K(u)≤V$。k=1、2 的闭式见 [Global](src/Global.lean)。
- [一般偶数近总数情形](src/ExactNearTotal.lean)要求 N≥10、k 偶且 1≤N−k≤2。由[方差预算](src/VarianceBudget.lean)得到 $S≤X+(J+1)^2V$，从而 $V≥25u_{23}/36$。在[三个能级](src/TrialThree.lean)上构造方差 $v=(25/36)(K/J)u_{23}$ 的态，调相使横向均值恰为目标。原极小值满足 $JG_K(u_{23})≤Jv/K≤V$。结论仍使用原函数，无需假设凸性。

### 实际 Lean 声明与回译

[ExactNearTotal.lean](src/ExactNearTotal.lean) 中的特例直接调用上述全称定理。

```lean
theorem original23_twelve_ten {ρ : MState (Physical.Basis 12)} (h : Register.KP 10 ρ)
    (hu : 0≤u23 12 10 (Physical.S ρ)) :
    u23 12 10 (Physical.S ρ)≤1 ∧ 6*G 10 (u23 12 10 (Physical.S ρ))≤Physical.V ρ := by
  have t := original23_even_near_total (N:=12) (K:=5) (by decide) (by decide) (by decide) h hu
  change u23 12 10 (Physical.S ρ)≤1 ∧ ((12:ℝ)/2)*G 10 (u23 12 10 (Physical.S ρ))≤Physical.V ρ at t
  norm_num at t
  exact t
```

任取十二粒子密度态。若它可由至多十粒子的分块生成，且式（23）根号内非负，那么该输入至多为 1，六倍原最小方差函数值不超过此态纵向方差。式（22）对这组 N、k 仅证到 $0≤u_{22}≤2/15$。

## 同一个条件点，三条判据

[公开数据](https://doi.org/10.25835/b77m3ufp)中场景 2 的 29 个样本给出样本方差 27/406，场景 7 的 36 个样本给出单轴二阶矩 607/36。这里把这些有理数作为条件输入。将单轴结果加倍需共同制备和横向对称。检查器不会从 PDF 自动恢复原始观测。

| N=12、k=10 | 核验 | 允许的解释 |
|---|---|---|
| 式（22） | $u_{22}=-41/108$ | [负号得到证明](src/DepthTenInterval.lean)，判据不适用 |
| 式（23） | $u_{23}=31/648$，右端在 [3/125, 49/2000]，方差至少高出 17053/406000 | [原判据未违反](checks/KernelK10.lean)，不能据此排除 k=10 |
| 式（4） | 再给同态宇称绝对值 25/29，左端超过上界 179/522 | [条件下可排除 k=10](src/Evidence.lean)。仍未证明样本点等于真实矩或置信覆盖 |

式（23）下界用 321 个网格端点各 11 个有理 LDL 主元，预留 1/4096 补偿格内误差。上界来自[显式可行态](src/DepthTenWitness.lean)。[另两个越界点](src/DepthPointControls.lean)只作阈值比较。k=8、9 的一般混态适用性另需证明。

## 用反例保护推导

1. [T048](src/Evidence.lean) 的原验收预期有误。四个同向横轴自旋构成完全可分态，S=5、V=1。k=1 时式（22）和（28）给出 2/3 与 1 两个不同下界。两式都成立。
2. [省略中间格](checks/KernelLDL.lean)时，两个外点的主元全正，遗漏中心的第二主元为 −23/132。
3. [强置纵向均值为零](src/ExtremeHalfInteger.lean)会删掉三比特横向均值为零、纵向均值为 1/2、方差为零的可行态。强置后方差至少为 1/4。
4. [平方根复合](src/GeneralCurve.lean)中，取凸且单调的 F(x)=x，复合后为平方根，未满足凸性。这反驳一条推理捷径。没有由此得到原物理式（22）（23）的反例。

## 其余边界

[式（1）](src/PulseCutoff.lean)给出有限截断的方程残差与紧时间窗极限，仍缺传播态误差和无限维生成元问题。[式（2）（3）](src/HOMNormalization.lean)给出理想平衡分束和完全重叠下的归一化。[式（5）](src/HellingerExpansion.lean)处理有限分箱的局部极限及零支撑分支。有限步长偏差、拟合细节、实际标定和联合置信覆盖保持开放。

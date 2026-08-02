# Phase memory と候補的内的時間の概念メモ

> **2026-07-22 用語改訂:** 擬エントロピー虚部のゼロは主観時間座標の原点、
> 非ゼロは原点からの非零読みとして扱う。時計・座標の存在とは区別する。
> 正規仕様は `INTERNAL_TIME_COORDINATE_SEMANTICS_JA.md` を参照。

この文書は、phase memory、複素遷移、粗視化、固有時間、候補的内的時間、
および擬エントロピー虚部の関係を、将来の Lean 化に向けて保管するための
未形式化メモである。

ここで述べる内容は物理的存在証明ではない。ストランドモデルの
crossing-switch dynamics は動機づけの一例として使えるが、この文書の本体は
特定の microscopic model に依存しない。既存の `ConeGauge` 形式化と同様に、
複素位相、内部自由度、幾何条件、または phase coherence から候補的内的時間を
自動的に導くことはしない。

## 基本的な読み替え

量子論的な有効記述では、粗視化された遷移を複素振幅として表すことができる。

```text
A = |A| exp(iθ)
```

ここで `|A|` は遷移の大きさ、減衰、増幅、または起こりやすさを表す。
`θ` は作用位相、内部回転、幾何位相、または microscopic history の位相成分を
表す。確率へ落とすと

```text
P = |A|²
```

となり、通常は位相 `θ` の情報は失われる。

このメモでは、複素性を「確率だけではなく、振幅として履歴が残ること」と読む。
つまり、複素性は位相そのものではなく、大きさと位相を同時に保持できる形式である。

## Phase memory

`phase memory` は、粗視化しても消えずに残る内部位相の履歴である。

微視的には、多数の局所事象、内部回転、経路、サドル、または crossing-switch
のようなイベント列がある。粗視化では、その細部をすべて追うのではなく、
波動関数、遷移振幅、有効作用、エントロピー的重み、visibility などの
有効量だけを残す。

多くの位相情報は平均化によって消える。しかし、トポロジー、chirality、
global phase covariance、holonomy、または cascade stability のような条件により、
位相履歴の一部が相関として残る場合がある。この残差を `phase memory` と呼ぶ。

```text
microscopic history
  -> coarse-grained complex transition
  -> surviving phase correlation
  -> phase memory
```

phase memory は粒子そのものではなく、粒子、場、媒質、horizon-like system、
または内部状態空間が経てきた位相履歴の保存成分である。

## 固有時間と内的時間

固有時間は、世界線に沿った実時間的 tick の粗視化として読む。

```text
proper time τ
  = worldline に沿った実時間的進行
```

質量を持つ粒子では、固有時間は内部位相の進行と結びつきやすい。
通常の量子論では、静止質量に由来する位相は概念的に次の形を持つ。

```text
θ_dyn ~ -mc²τ / ℏ
```

このため、質量を持つ系では `τ` の進行と内部位相の進行を関連づけやすい。
一方、質量を持たない励起では固有時間は通常ゼロであり、phase memory は
固有時計というより、偏光、helicity、経路位相、または幾何位相として現れやすい。

候補的内的時間は、phase memory を進行方向を持つ時計変数として読む候補である。

```text
internal-time candidate
  = phase memory that can be ordered as an internal clock
```

したがって、位相があるだけでは内的時間とは呼ばない。
位相は周期的であり、`θ` と `θ + 2π` は同一視されることがある。
内的時間として読むには、位相の unwrap、履歴、またはサドル間の相関が必要になる。

短く言えば、固有時間は「何回進んだか」を読む実時間的指標であり、
候補的内的時間は「どの位相方向に進んだか」を読む内部履歴的指標である。

## 擬エントロピー虚部との関係

複素遷移をエントロピー風に表すなら、次のような読みができる。

```text
S_pseudo = S_real + i θ_int
```

このとき、`S_real` は配置数、減衰、増幅、重み、または通常の entropy-like
成分を表す。`θ_int` は粗視化後も残る内部位相履歴を表す。

現行の `ConeGauge` 形式化では、候補的な時間の**読み**を
`TransitionState.pseudoEntropy.im` として読む。

```lean
def InternalTimeReading (τ : TransitionState) : ℝ :=
  τ.pseudoEntropy.im
```

このメモの言葉では、`pseudoEntropy.im` は phase memory の読み出し口として
使える。ただし、phase memory があることから自動的に
`pseudoEntropy.im ≠ 0` が従うとはしない。

Lean 化する場合は、次のような明示仮定を必ず通す。

```text
phase memory contributes to nonzero imaginary pseudo-entropy
```

この仮定を置いたときだけ、phase memory と非零の時間読みを接続する。
時間座標や進行時計には、状態分離とphase unwrapを別途要求する。

## Page-time-like saddle 乗り換え

多数の microscopic history を粗視化すると、ある saddle または history family が
有効記述を支配することがある。Page-time-like な状況では、時間発展の途中で
支配的な saddle が切り替わると読むことができる。

```text
Z ~ Σ_s exp(-I_s + i Φ_s)
```

ここで `I_s` は entropy-like cost または action cost、`Φ_s` は saddle ごとの
位相履歴である。saddle が `A` から `B` に切り替わるとき、
`Φ_B` が `Φ_A` と相関を保つなら、saddle 乗り換え後も phase memory が残る。

```text
memory あり:
  Φ_B は Φ_A と相関する

memory なし:
  Φ_B は Φ_A と無相関で、粗視化後に平均化される
```

この phase memory が `pseudoEntropy.im` へ寄与する場合、Page-time-like transition
は原点から非零読みへ移る場面として読める。

ただし、Page 時間的な saddle 乗り換えそのものから時間座標が自動的に
出るとはしない。必要なのは、乗り換え後も残る複素位相履歴と、それが
擬エントロピー虚部へ寄与するという明示仮定である。

## 測定仮説

候補的内的時間を測るとは、単なる確率変化ではなく、確率へ落とすと消える
相対位相、干渉、幾何位相、または visibility の残差を見ることである。

考えられる判定軸は次の通りである。

* 外部固有時間 `τ` だけでは吸収できない干渉位相差がある。
* Page-time-like saddle 乗り換え付近で、位相に kink、jump、または hysteresis が出る。
* 非エルミート遷移で、biorthogonal overlap や Berry phase 的な位相が残る。
* visibility loss だけでなく、visibility phase shift が残る。

特に、単なる decoherence、熱雑音、通常の Berry phase、または測定バックアクションで
説明できる場合は、候補的内的時間とは呼ばない方がよい。

最低限の測定仮説は次である。

```text
1. 外部固有時間 τ だけでは説明できない位相差がある。
2. その位相差が履歴依存で、粗視化後も再現する。
3. 実エントロピー変化だけではなく、複素遷移の虚部として表せる。
```

## PCT との関係

以前の PCT 的な layer/stack 形式化は、phase memory を保存する条件として読める。

```text
complex substrate
real-valued elementwise gate
global phase covariance
cascade phase stability
```

この構造は、複素位相が層や粗視化を越えて安定に残るための条件を与える。
しかし、PCT は候補的内的時間を自動生成する機構ではない。

```text
PCT phase coherence
  -> phase information is stable
  -/-> nonzero internal time
```

候補的内的時間を得るには、安定に残った phase memory が
`pseudoEntropy.im` に非ゼロ寄与するという追加仮定が必要である。

## Guardrails

このメモで保つべき制約は次である。

* phase coherence だけでは候補的内的時間は出ない。
* 実擬エントロピーだけでは `pseudoEntropy.im ≠ 0` は出ない。
* 固有時間 `τ ≠ 0` でも、候補的内的時間がゼロのケースを許す。
* 複素振幅があるだけでは、内的時間とは呼ばない。
* phase memory は、時計変数として順序づけられる場合にのみ内的時間候補になる。
* ストランドモデルは動機づけの一例であり、この文書はそれに依存しない。

## 将来の Lean 候補

将来 Lean 化する場合、まずは次のような抽象名を候補にする。

```lean
structure ComplexTransition where
  amplitudeNorm : ℝ
  phase : ℝ

structure CoarseGraining where
  microscopicHistory : Type u
  effectiveTransition : Type v

structure PhaseMemory where
  survivesCoarseGraining : Prop
  phaseCorrelatedAcrossTransitions : Prop

structure InternalClockCandidate where
  phaseMemory : PhaseMemory
  orderableAsClock : Prop

structure ProperTimeCoupling where
  properTime : ℝ
  internalPhase : ℝ
  coupled : Prop
```

これらはまだ実装方針ではなく、保管用の語彙である。

既存の `TransitionState` と接続する場合は、次のような橋渡しだけを許す。

```text
PhaseMemory
  + explicit contribution hypothesis
  -> TransitionState.pseudoEntropy.im ≠ 0
  -> HasNonzeroInternalTimeReading
```

この順序を守ることで、phase memory、PCT、Page-time-like saddle transition、
または固有時間から、候補的内的時間を過剰に導出しないようにする。

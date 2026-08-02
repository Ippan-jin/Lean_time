# Decorated Tessellation Lean 化 引き継ぎメモ

> **2026-07-22 用語改訂:** `pseudoEntropy.im = 0` は時間不在ではなく、
> 主観／内部時間座標の原点である。本文は正規名
> `HasNonzeroInternalTimeReading` / `AtInternalTimeOrigin` を使い、「非零の読み」と
> 「時間座標の存在」、「進行する時計」を分離する。

作成日: 2026-06-18

## 目的

このディレクトリは、添付ドキュメントの「SU(2)/SU(3) 装飾テッセレーション」構想を Lean 上で段階的に形式化するための実装置き場です。

現時点では、SU(2) / SU(3) を本格的な Lie 群や表現圏として形式化せず、次の観測差に限定しています。

- `SU2Like`: dual / conjugate ラベルを観測上 collapse する。
- `SU3Like`: dual / conjugate ラベルを少なくとも一つ区別する。

この設定の下で、正則格子、非周期装飾、経路履歴分岐、hidden history leakage proxy までを guardrail 付きで接続しています。

## 主なファイル

- `LeanPlayground/DecoratedTessellation.lean`
  - 集約 import。
- `LeanPlayground/DecoratedTessellation/Basic.lean`
  - `DecoratedTessellation`, `Observation`, `DualCollapsed`, `DualDistinguished`, `SplitSequenceWitness` などの基本 API。
- `LeanPlayground/DecoratedTessellation/Aperiodic.lean`
  - `floorStep`, `floorStepInt` と非周期性証明。
- `LeanPlayground/DecoratedTessellation/Regular2D.lean`
  - 正方格子、三角格子、六角格子の組合せ的近傍 API。
- `LeanPlayground/DecoratedTessellation/SULike.lean`
  - `SU2LikeObservation`, `SU3LikeObservation`, 正則性込み split witness。
- `LeanPlayground/DecoratedTessellation/PathSwitch.lean`
  - 同端点経路、観測履歴、最短経路、SU-like 履歴分岐 witness。
- `LeanPlayground/DecoratedTessellation/Leakage.lean`
  - hidden history difference と leakage proxy。
- `LeanPlayground/DecoratedTessellation/Syndrome.lean`
  - leakage proxy を syndrome-like readout proxy として再パッケージする層。
- `LeanPlayground/DecoratedTessellation/ConeGaugeBridge.lean`
  - 擬エントロピー虚部から非零の内部時間読みへの明示仮定 bridge と、実数擬エントロピーを座標原点とする guardrail。

## 具体例ファイル

- `Examples/Basic.lean`
  - `RepLabel := fundamental | antiFundamental` と SU2-like / SU3-like 観測の最小例。
- `Examples/Aperiodic.lean`
  - 1 次元 mechanical word の具体例。
- `Examples/SquareAperiodic.lean`
  - 正方格子上の非周期装飾。
- `Examples/TriangularAperiodic.lean`
  - 三角格子上の非周期装飾。
- `Examples/HexAperiodic.lean`
  - 六角格子上の非周期装飾。
- `Examples/RegularSULike.lean`
  - 正方・三角・六角格子で、正則性込み SU-like split witness。
- `Examples/PathSwitch.lean`
  - 正方・三角・六角格子上の同端点・同長・最短経路候補の SU-like 履歴分岐、leakage proxy、syndrome-like readout proxy、擬エントロピー bridge toy 具体例。

## 現時点で Lean 上で言えること

### 観測構造

- dual を潰す観測 `DualCollapsed` と、dual を区別する観測 `DualDistinguished` を区別して扱える。
- `SU2LikeObservation` は `DualCollapsed` を持つ wrapper。
- `SU3LikeObservation` は `DualDistinguished` を持つ wrapper。
- これは実 Lie 群 `SU(2)` / `SU(3)` そのものではなく、文書中の中心的差分を抽象化したもの。

### 非周期列

- `floorStep α n = floor (((n+1):ℝ) * α) - floor ((n:ℝ) * α)` を ℤ 値列として定義済み。
- `Irrational α` から `AperiodicSequence (floorStep α)` を証明済み。
- 整数座標版 `floorStepInt` についても、非ゼロ整数周期を持たないことを証明済み。
- `goldenSlope = Real.goldenRatio - 1` による具体的な非周期列例を持つ。

### 正則格子

- 正方格子は `ℤ × ℤ` の 4 近傍。
- 三角格子は `ℤ × ℤ` axial 座標の 6 近傍。
- 六角格子は `(ℤ × ℤ) × Bool` の二部 axial 座標の 3 近傍。
- それぞれ近傍数の定理を持つ。

### 正則性と SU-like split

- 正方・三角・六角格子それぞれで、次を同時に持つ witness がある。
  - 下地格子が一定次数で正則。
  - SU2-like 観測では装飾が collapse して周期的に見える。
  - SU3-like 観測では非周期装飾が見える。

### 経路履歴分岐

- `EndpointPath` により、有限経路を「始点・終点・中間点列」として表現。
- `ObservedPathHistory` により、経路上のラベルを観測列として読む。
- 正方格子上で、同じ端点 `(0,0)` から `(1,1)` へ向かう二つの長さ 2 経路を構成済み。
- 三角格子上で、同じ端点 `(0,0)` から `(1,1)` へ向かう二つの長さ 2 経路を構成済み。
- 六角格子上で、二部グラフ構造に沿った同じ端点 `((0,0), false)` から `((1,-1), true)` へ向かう二つの長さ 3 経路を構成済み。
- これらの経路対は valid で、組合せ的最短経路 `IsShortestPath` でもある。
- SU2-like 観測では二つの履歴が等しく見える。
- SU3-like 観測では二つの履歴が異なる。
- toy weight による明示的な重み差 witness もある。
- 六角格子では長さ 3 の履歴なので、4 頂点履歴用の `repLabelHistoryToyWeight4` を使う。

### Hidden history leakage proxy

- `HiddenHistoryDifference` は、SU2-like では隠れているが SU3-like では区別される履歴差を package 化する。
- `ShortestHiddenHistoryDifference` は、それが最短経路候補上で起きていることを package 化する。
- `LeakageProxy` / `ShortestLeakageProxy` は、SU3-like 履歴を読む外部 readout が具体的に異なる、という明示 witness。
- これは物理的エンタングルメントや本物の漏れ定理ではなく、観測可能な履歴差の proxy に限定している。

### Syndrome-like readout proxy

- `SyndromeReadoutProxy` は、`HiddenHistoryDifference` と SU3-like 履歴を読む syndrome-like 外部 readout を package 化する。
- `ShortestSyndromeReadoutProxy` は、同じ構造を最短経路候補上の hidden history difference に制限する。
- `SyndromeReadoutProxy.ofLeakageProxy` と `ShortestSyndromeReadoutProxy.ofLeakageProxy` により、既存の leakage proxy を syndrome-like readout proxy として再解釈できる。
- `ShortestSyndromeReadoutProxy.toSyndromeReadoutProxy` により、最短性の証拠を忘れて通常の syndrome-like readout proxy として扱える。
- これは QEC の符号空間、decoder、局所チェック、physical syndrome 測定を formalize したものではなく、観測可能な readout 差の proxy に限定している。

### Syndrome pseudo-entropy toy bridge

- `Examples/PathSwitch.lean` には、正方・三角・六角格子それぞれの「橋を安全に渡る最小例」がある。
- `triangularRepLabelSyndromeTransition` は `TransitionState.ofParts True 0 1` で作った、擬エントロピー虚部が明示的に非ゼロの toy transition。
- `triangularRepLabelSyndromePseudoEntropyContribution` は `triangularRepLabelSyndromeReadoutProxy` と `triangularRepLabelSyndromeTransition` を結ぶ明示仮定 package。
- `triangularRepLabelSyndrome_hasNonzeroInternalTimeReading` は `hasNonzeroInternalTimeReading_of_syndromePseudoEntropyContribution` 経由でだけ `HasNonzeroInternalTimeReading` を導く。これは「座標が存在する」という存在定理ではなく、指定遷移の読みが原点でないことだけを示す。
- 対照例 `triangularRepLabelRealSyndromeTransition` と `triangularRepLabelSyndrome_atInternalTimeOrigin_of_realPseudoEntropy` により、同じ syndrome-like readout があっても擬エントロピーが実なら `AtInternalTimeOrigin` であることを示している。
- 正方格子版は `squareRepLabelSyndromePseudoEntropyContribution` / `squareRepLabelSyndrome_hasNonzeroInternalTimeReading` と、`squareRepLabelSyndrome_atInternalTimeOrigin_of_realPseudoEntropy` による原点対照例を持つ。
- 六角格子版は `hexRepLabelSyndromePseudoEntropyContribution` / `hexRepLabelSyndrome_hasNonzeroInternalTimeReading` と、`hexRepLabelSyndrome_atInternalTimeOrigin_of_realPseudoEntropy` による原点対照例を持つ。
- 六角格子の最短性は、直接辺不在と `hexNeighbors_color_flip` による色反転から、長さ 1 と長さ 2 を排除して示している。

## 現時点で言えないこと

- 実 Lie 群としての `SU(2)` / `SU(3)` の表現論は formalize していない。
- QEC の符号距離、局所チェック、decoder、本物の syndrome 測定はまだ formalize していない。
- Fibonacci / `RepLabel` 無限語の非周期性定理はまだ追加していない。
- 「測地線」は微分幾何的な geodesic ではなく、有限近傍グラフ上の組合せ的最短経路。
- 「サドル乗り換え」は action の臨界点ではなく、同端点・等長・最短候補経路の観測履歴分岐。
- 正則性だけから path switch の存在を導く一般定理は追加していない。
- `LeakageProxy` から entanglement、擬エントロピー、`HasNonzeroInternalTimeReading` は導いていない。
- `SyndromeReadoutProxy` から entanglement、擬エントロピー、`HasNonzeroInternalTimeReading` は導いていない。
- 非周期性、split witness、経路分岐、leakage proxy、syndrome-like readout proxy だけから非零の内部時間読み、大域的な時間座標、または進行する時計を導く theorem は追加していない。

## ConeGauge guardrail

内部時間の「非零の読み」に関しては、明示仮定 package を通した場合だけ導く。この bridge は大域的な座標構造や時計の進行性を供給しない。

- `LiftHistoryPseudoEntropyContribution` は `τ.pseudoEntropy.im ≠ 0` を明示フィールドとして持つ。
- `hasNonzeroInternalTimeReading_of_liftHistoryContribution` だけで `HasNonzeroInternalTimeReading τ` を導く。
- `SyndromePseudoEntropyContribution` は `SyndromeReadoutProxy` と `τ.pseudoEntropy.im ≠ 0` を同じ package に入れる。
- `hasNonzeroInternalTimeReading_of_syndromePseudoEntropyContribution` は、syndrome-like readout ではなく明示フィールド `τ.pseudoEntropy.im ≠ 0` からだけ `HasNonzeroInternalTimeReading τ` を導く。
- `IsRealPseudoEntropy τ` なら `AtInternalTimeOrigin τ` を示す guardrail を維持する。これは「時間がない」という否定ではない。
- `syndromeReadoutProxy_atInternalTimeOrigin_of_realPseudoEntropy` と `shortestSyndromeReadoutProxy_atInternalTimeOrigin_of_realPseudoEntropy` により、syndrome-like readout が実数擬エントロピーの原点 guardrail を上書きしないことを明示している。

## 擬エントロピー実部と中心電荷

ConeGauge 側には、擬エントロピー実部の非ゼロ性だけを読む
`HasRealPseudoEntropyScale τ := τ.pseudoEntropy.re ≠ 0` を追加した。
これは「通常の CFT 的な自由度スケール」を受ける slot であり、候補的内的時間とは独立に扱う。

`CentralCharge` は `value : ℂ` を持つ外部パラメータとして追加した。
ここでの `C.value.re` / `C.value.im` は正則テッセレーション自体から出る量ではなく、
CFT 側・境界理論側から relation package に渡す量である。

追加済みの安全な relation は次の二つ。

- `RealCentralChargePseudoEntropyRelation C τ`
  - `τ.pseudoEntropy.re = proportionality * C.value.re` を明示仮定として持つ。
  - `HasRealCentralChargeScale C` から `HasRealPseudoEntropyScale τ` だけを導く。
- `ImaginaryCentralChargePseudoEntropyRelation C τ`
  - `τ.pseudoEntropy.im = proportionality * C.value.im` を明示仮定として持つ。
  - `HasImaginaryCentralCharge C` から `τ.pseudoEntropy.im ≠ 0`、さらに既存定理経由で `HasNonzeroInternalTimeReading τ` を導く。

実部スケールは空間 like 性、非零の時間読み、大域的時間座標のいずれも自動では意味しない。
`HasRealPseudoEntropyScale → HasNonzeroInternalTimeReading`、
`HasRealCentralChargeScale → HasNonzeroInternalTimeReading`、
`pseudoEntropy.re → HasNonzeroInternalTimeReading` のような theorem は追加していない。

## 有効光円錐の定数

ConeGauge 側には、有効 Dirac/Fermi cone を整理する定数として次を追加した。

- `Alpha s := s.vF / s.c`
  - 既存の無次元 cutoff。
  - `0 < Alpha s` と `Alpha s < 1` を持つ。
- `EffectiveIndex s := s.c / s.vF`
  - 有効媒質的な遅延率・屈折率的倍率。
  - `0 < EffectiveIndex s` と `1 < EffectiveIndex s` を持つ。
- `ConeSpeedGap s := s.c - s.vF`
  - 物理光円錐と有効 Dirac/Fermi cone の速度差。
  - `0 < ConeSpeedGap s` を持つ。
- `kappaTwoEffectiveDirac s := -1 / s.vF ^ 2`
  - 有効 Dirac cone 用の CK 速度パラメータ候補。
- `DiracRapidityCutoff s := Real.artanh (Alpha s)`
  - 有効 Dirac cone 境界に対応する有限 rapidity cutoff。

追加済みの関係は `Alpha s * EffectiveIndex s = 1` と
`EffectiveIndex s = (Alpha s)⁻¹` まで。
これらは cone 幾何の定数整理であり、擬エントロピー実部・虚部、中心電荷、
`HasNonzeroInternalTimeReading` は導かない。
`EffectiveIndex → HasNonzeroInternalTimeReading`、
`ConeSpeedGap → HasNonzeroInternalTimeReading`、
`Alpha → HasNonzeroInternalTimeReading` のような theorem は追加していない。

## ハードウェア signal cone のメタシミュレーション

ConeGauge 側には、実機パラメータを仮想的に入れて signal reachability を計算する
`HardwareSubstrateProxy` を追加した。

- `physicalLightSpeed`
  - substrate 単位系での物理光速 proxy。
- `signalSpeed`
  - 電気的・情報処理的な実効信号速度 proxy。
  - `signalSpeed < physicalLightSpeed` を持つ。
- `clockPeriod`
  - 1 clock の時間幅 proxy。
- `SignalDistancePerCycle`
  - `signalSpeed * clockPeriod`。
  - 1 clock あたりの到達可能距離を計算する。
- `HardwareSignalCone`
  - `distance ≤ signalSpeed * elapsedTime` を持つ到達可能性 predicate。
- `HardwarePhysicalCone`
  - `distance ≤ physicalLightSpeed * elapsedTime` を持つ物理光 cone predicate。

証明済みなのは、`HardwareSignalCone → HardwarePhysicalCone` と、
`distance ≤ SignalDistancePerCycle H` なら 1 clock 内の `HardwareSignalCone` に入ること。

toy example として、`physicalLightSpeed = 3`、`signalSpeed = 2`、`clockPeriod = 5`
を置き、Lean 上で `SignalDistancePerCycle = 10` を確認している。
また `distance = 11, elapsedTime = 5` は物理光 cone には入るが hardware signal cone には入らない、
という差も確認済み。

これは実機パラメータを使った Lean 上のメタシミュレーション層であり、
Theta-Mobius の computational effective cone、擬エントロピー虚部、内部時間座標とはまだ同一視しない。
`HardwareSignalCone → HasNonzeroInternalTimeReading`、`HardwareSignalCone → HeisenbergUncertaintyWitness`、
`HardwareSignalCone → RobertsonUncertaintyAssumption` のような theorem は追加していない。

## 不確定性原理 v1

ConeGauge 側には、電磁波モードを量子調和振動子として扱うための抽象 package を追加した。

- `EMFieldMode`
  - 正の周波数 `frequency` と正の波速 `waveSpeed` を持つ。
  - `EMFieldMode.physicalLight` は `waveSpeed := s.c`。
  - `EMFieldMode.effectiveDirac` は `waveSpeed := s.vF`。
- `QuantumOscillatorConstants`
  - `hbar > 0` と `omega > 0` を持つ。
- `QuadratureUncertainty`
  - `deltaQ ≥ 0` と `deltaP ≥ 0` を持つ。
- `EMModeAsOscillator`
  - 電磁波モードを量子調和振動子定数に割り当てる明示 assignment。
- `CanonicalCommutationWitness`
  - 正準交換関係を `axiom` ではなく明示 witness として持つ。
- `CanonicalCommutationScaleProxy`
  - 正準交換関係の交換子スケールを軽量 proxy として持つ。
  - 通常の読みでは `|[Q,P]|` の数値スケールが `ℏ` であることに対応する。
- `RobertsonUncertaintyAssumption`
  - canonical witness、commutator scale proxy、Robertson bound assumption を束ねる。
  - ここから `HeisenbergUncertaintyWitness` を構成できる。
- `AbstractHilbertSpaceProxy`
  - 状態型、observable 型、期待値、分散、分散非負性を持つ軽量 proxy。
  - mathlib の Hilbert 空間型クラスはまだ使わない。
- `SelfAdjointObservableProxy`
  - observable と自己共役性 witness を持つ。
- `CommutatorExpectationProxy`
  - 交換子期待値と、その実数スケールを明示的に持つ。
- `RobertsonDerivationProxy`
  - state、observable、quadrature realization、commutator expectation、Robertson bound witness を束ねる。
  - `RobertsonUncertaintyAssumption` へ変換できる。
- `HeisenbergUncertaintyWitness`
  - `hbar / 2 ≤ deltaQ * deltaP` を明示 witness として持つ。
- `QuantizedOscillatorMode`
  - oscillator assignment、quadrature、canonical witness、uncertainty witness を束ねる。

現在の安全な流れは次の通り。

```text
EMFieldMode
→ EMModeAsOscillator
→ AbstractHilbertSpaceProxy
→ SelfAdjointObservableProxy
→ CommutatorExpectationProxy
→ RobertsonDerivationProxy
→ RobertsonUncertaintyAssumption
→ HeisenbergUncertaintyWitness
```

既存の短い witness 経路も維持している。

```text
EMFieldMode
→ EMModeAsOscillator
→ CanonicalCommutationWitness + CanonicalCommutationScaleProxy
→ RobertsonUncertaintyAssumption
→ HeisenbergUncertaintyWitness
```

これは Hilbert 空間・自己共役作用素・Cauchy-Schwarz から不確定性原理を証明したものではない。
Robertson proxy も本格 Hilbert-space proof ではなく、次段階の assumption package である。
抽象 Hilbert proxy は state/observable/variance/commutator expectation の受け皿であり、
作用素交換子計算や複素ノルム計算はまだ行わない。
v1 では、量子化構造を明示 package として持つための受け皿に限定している。

次の theorem は追加していない。

- `EMFieldMode → HeisenbergUncertaintyWitness`
- `RegularTessellation → HeisenbergUncertaintyWitness`
- `SyndromeReadoutProxy → HeisenbergUncertaintyWitness`
- `EMFieldMode → CanonicalCommutationWitness`
- `EMFieldMode → RobertsonUncertaintyAssumption`
- `AbstractHilbertSpaceProxy → HeisenbergUncertaintyWitness`
- `SelfAdjointObservableProxy → HeisenbergUncertaintyWitness`
- `CommutatorExpectationProxy → HeisenbergUncertaintyWitness`

## 有限グラフ proxy と幾何 proxy

不確定性原理 v1 の次段階として、finite graph 上の mode assignment まで追加した。

- `FiniteModeGraph`
  - 有限頂点型、対称かつ loop-free な隣接関係、境界判定を持つ軽量 custom graph proxy。
  - 有限パッチ、有限メッシュ、境界つき mode の実装層。
- `FieldModeOnGraph`
  - `FiniteModeGraph` 上に `EMFieldMode` と非空 support を割り当てる。
- `QuantizedGraphMode`
  - `FieldModeOnGraph` と明示的な `QuantizedOscillatorMode` を束ねる。
  - ここからだけ既存の Heisenberg bound witness を取り出せる。
- `RobertsonGraphMode`
  - `FieldModeOnGraph`、oscillator assignment、quadrature、`RobertsonUncertaintyAssumption` を束ねる。
  - Robertson assumption を持つ graph mode からだけ `QuantizedGraphMode` と Heisenberg bound を取り出せる。
- `GraphModeHilbertAssignment`
  - `FieldModeOnGraph`、抽象 Hilbert proxy、state、自己共役 observable、`RobertsonDerivationProxy` を束ねる。
  - finite graph mode がどの抽象 Hilbert proxy に対応するかを記録する明示 assignment。
  - ここから `RobertsonGraphMode`、`QuantizedGraphMode`、Heisenberg bound を取り出せる。
- `HyperbolicTessellationProxy`
  - `{p,q}` Schläfli 記号的 proxy。
  - `4 < (p - 2) * (q - 2)` を hyperbolic witness として持つ。
  - 実双曲距離、曲率、面積は導入していない。
- `HyperbolicTessellationFinitePatch`
  - 双曲テッセレーション proxy を `FiniteModeGraph` へ落とす package。
- `RollingBodyGeometryProxy`
  - `oloid` / `sphericon` / `antiOloid` を rolling body geometry proxy として扱う。
  - 接触軌跡や holonomy は明示 witness。
- `RollingBodyFiniteMesh`
  - rolling body proxy を `FiniteModeGraph` へ落とす package。

幾何の読み分けは次の通り。

- 無限正則格子
  - 理想的・大域的・対称性を見る層。
- 有限グラフ proxy
  - 実装可能・数値近似・境界つき mode を見る層。
- オロイド等
  - 有限曲面/転がり幾何を finite graph mesh に落として扱う層。

toy example として、`Fin 3` 上の有限 graph、`{7,3}` 型 hyperbolic proxy、
`oloid` / `sphericon` / `antiOloid` proxy、`QuantizedGraphMode`、および
`RobertsonGraphMode`、`GraphModeHilbertAssignment` から Heisenberg bound を取り出す例を追加済み。

次の theorem は追加していない。

- `FiniteModeGraph → HeisenbergUncertaintyWitness`
- `HyperbolicTessellationProxy → HeisenbergUncertaintyWitness`
- `RollingBodyGeometryProxy → HeisenbergUncertaintyWitness`
- `FiniteModeGraph → CanonicalCommutationWitness`
- `FiniteModeGraph → RobertsonUncertaintyAssumption`
- `FieldModeOnGraph → RobertsonUncertaintyAssumption`
- `HyperbolicTessellationProxy → QuantizedOscillatorMode`
- `RollingBodyGeometryProxy → QuantizedOscillatorMode`

次セッションで重要なのは、`LeakageProxy`、`SyndromeReadoutProxy`、経路分岐から直接 `HasNonzeroInternalTimeReading` や `τ.pseudoEntropy.im ≠ 0` を出す theorem を作らないことである。これらから `HasInternalTimeCoordinate` や `InternalPhaseClock` を直接出す theorem も作らない。

現在の安全な流れは次の通り。

```text
PathSwitch
→ HiddenHistoryDifference
→ LeakageProxy
→ SyndromeReadoutProxy
→ explicit SyndromePseudoEntropyContribution
→ HasNonzeroInternalTimeReading
```

最後の矢印だけが、明示フィールド `τ.pseudoEntropy.im ≠ 0` に依存する。
`SyndromeReadoutProxy → HasNonzeroInternalTimeReading` や
`SyndromeReadoutProxy → τ.pseudoEntropy.im ≠ 0` は追加していない。
また、この流れは一状態の非零性で止まり、大域的な座標分離性や進行時計の単調性は含まない。

## 直近の確認コマンド

次セッション開始時には、まず以下を再実行すると状態確認しやすいです。

```bash
cd /Users/jin/Documents/シータプロジェクト/Lean
lake env lean LeanPlayground/ConeGauge/Quantum/Oscillator.lean
lake env lean LeanPlayground/ConeGauge/Quantum/GraphMode.lean
lake env lean LeanPlayground/ConeGauge/Examples/QuantumOscillator.lean
lake env lean LeanPlayground/ConeGauge.lean
lake env lean LeanPlayground/DecoratedTessellation/GeometryProxy.lean
lake env lean LeanPlayground/DecoratedTessellation/Examples/GeometryProxy.lean
lake env lean LeanPlayground/DecoratedTessellation/Leakage.lean
lake env lean LeanPlayground/DecoratedTessellation/Syndrome.lean
lake env lean LeanPlayground/DecoratedTessellation/ConeGaugeBridge.lean
lake env lean LeanPlayground/DecoratedTessellation/Examples/PathSwitch.lean
lake env lean LeanPlayground/DecoratedTessellation.lean
lake env lean LeanPlayground.lean
lake build
rg -n "\bsorry\b|\badmit\b|\baxiom\b" LeanPlayground/DecoratedTessellation LeanPlayground/DecoratedTessellation.lean
```

前回の実装確認では、DecoratedTessellation 系は `sorry` / `admit` / `axiom` なしで通る状態を目標にしていました。

## Git 状態メモ

この作業ディレクトリでは、DecoratedTessellation 系の追加ファイルが未追跡として見える可能性があります。

また、`README.md` や `.DS_Store` など、今回の Lean 実装とは別の変更・生成物が存在する可能性があります。次セッションで編集する場合は、ユーザー由来の変更を revert しない方針を維持してください。

## 推奨される次の一手

`LeakageProxy` から syndrome-like readout proxy への guarded 接続、および正方・三角・六角格子の「橋を安全に渡る最小例」は追加済みです。

次に自然なのは、次のどちらかです。

1. QEC 本体にはまだ進まず、`ShortestSyndromeReadoutProxy` 版の擬エントロピー bridge toy witness を追加する。
2. QEC 側へ進む場合は、まず `CodeSpaceProxy` / `CheckReadoutProxy` / `DecoderProxy` のような抽象 package を追加し、physical leakage や entanglement とは同一視しない。

どちらの場合も、`HasNonzeroInternalTimeReading` へ進む theorem は明示的な `τ.pseudoEntropy.im ≠ 0` を含む contribution package 経由だけにする。そこから `HasInternalTimeCoordinate` や `InternalPhaseClock` へは自動で進まない。

## 実装時の注意

- `SU2Like` / `SU3Like` という名前を使い、実 `SU(2)` / `SU(3)` と断言しない。
- 新しい物理的主張は、必ず明示仮定 package からのみ導く。
- `HasNonzeroInternalTimeReading` への新しい導出 theorem は不用意に追加しない。
- 非零の読みを、時間座標の存在や進行時計と言い換えない。
- `Entanglement` や physical leakage を導入する場合も、まずは proxy / assumption package として始める。
- 新しい theorem を追加したら、少なくとも対象ファイル、集約 import、`lake build` を確認する。

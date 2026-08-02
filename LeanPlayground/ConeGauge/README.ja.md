# ConeGauge Level 0 形式化: 何が言えて、何が言えないか

> **2026-07-22 用語改訂:** `pseudoEntropy.im = 0` は時計の不存在ではなく
> 主観時間座標の原点である。正規名は
> `HasNonzeroInternalTimeReading` / `AtInternalTimeOrigin` とする。

この文書は `LeanPlayground.ConeGauge` で現在形式化している内容の読み取りガイドである。
目的は、内部自由度・有効速度・非エルミート遷移状態・擬エントロピー虚部としての時間読みを、Lean 上で過剰な物理主張にしない形で接続することにある。

結論を先に言うと、現在の Lean 部分では「内部成分があるなら必ず内部時間読みが非ゼロ」とは言っていない。
言えるのは、実速度に関する cone 包含、擬エントロピー虚部と時間読みの定義的同値、そして明示的なモデル仮定を置いた場合の条件付き接続である。時間座標と進行時計は別構造である。

## 基本的な対象

速度スケールは `Speeds` で表す。

```lean
structure Speeds where
  c : ℝ
  vF : ℝ
  hc : 0 < c
  hvF : 0 < vF
  hvF_lt_c : vF < c
```

ここで `c` は物理光速、`vF` は Dirac/Fermi 型の有効速度である。
`vF < c` により、有効 Dirac cone は相対論的 timelike cone より狭い。

内部自由度は `InternalSpace` で抽象化する。

```lean
structure InternalSpace where
  Carrier : Type u
  Descriptor : Type v
  nontrivial : Prop
```

この段階では、内部自由度を必ず gauge group と見なさない。
spin、valley、sublattice pseudospin、電荷、将来の色荷的データなどをまとめて受けるための Level 0 の器である。

有効速度は `GaugeVelocity` で表す。

```lean
structure GaugeVelocity (𝓘 : InternalSpace) where
  re : ℝ
  hasInternalComponent : Prop
```

cone 判定に使うのは常に `re` だけである。
`hasInternalComponent` は内部成分の有無を記録するが、それ自体は空間的超光速、非零の時間読み、時間座標のいずれも意味しない。

遷移状態は `TransitionState` で表す。

```lean
structure TransitionState where
  nonHermitian : Prop
  pseudoEntropy : ℂ
```

候補的な主観時間の読みは擬エントロピーの虚部として定義する。

```lean
def InternalTimeReading (τ : TransitionState) : ℝ :=
  τ.pseudoEntropy.im

def AtInternalTimeOrigin (τ : TransitionState) : Prop :=
  InternalTimeReading τ = 0

def HasNonzeroInternalTimeReading (τ : TransitionState) : Prop :=
  InternalTimeReading τ ≠ 0
```

ここでの `InternalTimeReading` は、ConeGauge 内で擬エントロピー虚部を読むための
slot であり、それ自体は時間座標や物理的時間の存在証明ではない。
幾何条件、PCT 的 phase coherence、Page 時間、サドル遷移などを接続する場合も、
Lean 上では必ず `τ.pseudoEntropy.im ≠ 0` への明示的な寄与仮定を通す。

## Lean で証明済みのこと

### 1. Dirac cone は timelike cone に含まれる

`LeanPlayground/ConeGauge/Cone/RealCone.lean` にある。

```lean
theorem dirac_inside_timelike {s : Speeds} {v : ℝ}
    (h : DiracCone s v) : TimelikeCone s v
```

これは `|v| < vF` と `vF < c` から `|v| < c` を示すだけの、純粋な実数不等式である。
物理的には「有効 Dirac cone 内の実伝播速度は、物理光速 cone の内側にある」という主張に対応する。

### 2. 中間領域は timelike cone に含まれる

```lean
theorem intermediate_inside_timelike {s : Speeds} {v : ℝ}
    (h : IntermediateRegion s v) : TimelikeCone s v
```

`IntermediateRegion s v` は `vF ≤ |v| ∧ |v| < c` である。
したがって Dirac cone の外側にいても、物理光速 `c` の内側なら timelike である。

### 3. 内部成分つき速度でも cone 判定は実部だけを見る

`LeanPlayground/ConeGauge/Gauge/GaugeVelocity.lean` にある。

```lean
theorem gauge_intermediate_inside_timelike {s : Speeds} {𝓘 : InternalSpace}
    {v : GaugeVelocity 𝓘} (h : GaugeIntermediateRegion s v) :
    GaugeTimelikeCone s v
```

`GaugeIntermediateRegion` は、実速度が中間領域にあり、かつ内部成分があることを表す。
この定理で timelike 性を与えているのは、内部成分ではなく `v.re` の不等式である。

### 4. 非零の時間読みは擬エントロピー虚部の非ゼロ性と同値

`LeanPlayground/ConeGauge/Entropy/TransitionState.lean` にある。

```lean
theorem hasNonzeroInternalTimeReading_iff_pseudoEntropy_im_ne_zero
    (τ : TransitionState) :
    HasNonzeroInternalTimeReading τ ↔ τ.pseudoEntropy.im ≠ 0
```

これは定義展開そのものである。
これは時間座標の存在判定ではなく、現在値が原点から離れているかの判定である。

### 5. 実擬エントロピーなら時間読みは原点にある

`LeanPlayground/ConeGauge/Entropy/Reality.lean` と `Examples/RelativisticPseudoEntropy.lean` にある。

代表的には次がある。

```lean
theorem relativisticModel_atInternalTimeOrigin_of_realPseudoEntropy
    (M : Examples.RelativisticPseudoEntropyModel)
    (h : IsRealPseudoEntropy M.transition) :
    AtInternalTimeOrigin M.transition
```

相対論的、Lorentzian、または宇宙論的な読みをしても、擬エントロピーが実なら
時間読みはゼロである。ただし時計や時間座標の不存在は従わない。

### 実部スケールと中心電荷 relation

`LeanPlayground/ConeGauge/Entropy/Reality.lean` には、擬エントロピー実部の非ゼロ性だけを読む
`HasRealPseudoEntropyScale` を追加している。

```lean
def HasRealPseudoEntropyScale (τ : TransitionState) : Prop :=
  τ.pseudoEntropy.re ≠ 0
```

これは通常の CFT 的な自由度スケールを受けるための実部 slot であり、
非零の時間読みとは別の観測量として扱う。
特に `HasRealPseudoEntropyScale τ` から `HasNonzeroInternalTimeReading τ` や
`HasInternalTimeCoordinate` を導く定理は追加していない。

`LeanPlayground/ConeGauge/Entropy/CentralCharge.lean` では、中心電荷を外部の複素パラメータとして
抽象化する。

```lean
structure CentralCharge where
  value : ℂ
```

`C.value.re` や `C.value.im` は正則テッセレーションから自動的に出る量ではなく、
CFT 側・境界理論側から与える外部パラメータである。
Lean 上の relation は比例関係の明示仮定 package としてだけ置く。
実部 relation は `HasRealPseudoEntropyScale` を与えるが、非零の時間読みや時間座標には進まない。
虚部 relation は `τ.pseudoEntropy.im ≠ 0` を与えた場合に限り、既存の
同値定理を経由して `HasNonzeroInternalTimeReading` へ進む。時間座標は導かない。

### 6. 相対論的 CK row は非零の時間読みや時間座標を自動では与えない

`RelativisticPseudoEntropyModel` では CK パラメータを Lorentzian/relativistic row に置く。
それでも、非零の時間読みは擬エントロピーの非実性に依存する。

```lean
theorem relativisticModel_hasNonzeroInternalTimeReading_iff_not_realPseudoEntropy
    (M : Examples.RelativisticPseudoEntropyModel) :
    HasNonzeroInternalTimeReading M.transition ↔ ¬ IsRealPseudoEntropy M.transition
```

つまり「相対論的である」ことと「時間読みが非ゼロである」こと、さらに
「時間座標が存在する」ことは、Lean 上では別物として扱われている。

### 7. CK の速度パラメータ候補は実数不等式として扱われる

`LeanPlayground/ConeGauge/CK/Kappa.lean` にある。

```lean
noncomputable def kappaTwoRelativistic (s : Speeds) : ℝ :=
  -1 / s.c ^ 2

noncomputable def kappaTwoEffectiveDirac (s : Speeds) : ℝ :=
  -1 / s.vF ^ 2
```

証明済みなのは、どちらも負であること、また `0 < vF < c` により有効 Dirac 側の値がより負になることである。

```lean
theorem kappaTwoRelativistic_neg (s : Speeds) :
    kappaTwoRelativistic s < 0

theorem kappaTwoEffectiveDirac_neg (s : Speeds) :
    kappaTwoEffectiveDirac s < 0

theorem kappaTwoEffectiveDirac_lt_relativistic (s : Speeds) :
    kappaTwoEffectiveDirac s < kappaTwoRelativistic s
```

ただし `κ₂_eff` は有効 Dirac cone 用の候補値であり、物理時空の光速 `c` を置き換えるものではない。

### 8. 光円錐と Dirac cone は無次元化できる

`LeanPlayground/ConeGauge/Hyperbolic/Normalized.lean` では、速度比

```lean
def Alpha (s : Speeds) : ℝ := s.vF / s.c
def Beta (s : Speeds) (v : ℝ) : ℝ := v / s.c
```

を導入する。
`0 < vF < c` から `0 < Alpha s ∧ Alpha s < 1` が従う。
また `LeanPlayground/ConeGauge/Basic/Speeds.lean` では、有効光円錐を特徴づける
追加の速度定数を持つ。

```lean
noncomputable def EffectiveIndex (s : Speeds) : ℝ := s.c / s.vF
def ConeSpeedGap (s : Speeds) : ℝ := s.c - s.vF
```

`EffectiveIndex` は有効媒質的な遅延率または屈折率的倍率であり、
`ConeSpeedGap` は物理光円錐と有効 Dirac/Fermi cone の速度差である。
証明済みなのは、`0 < EffectiveIndex s`、`1 < EffectiveIndex s`、
`0 < ConeSpeedGap s`、および `Alpha s * EffectiveIndex s = 1` である。
これらは cone 幾何の定数であり、擬エントロピー、非零の時間読み、時間座標を自動では与えない。

この座標では、光円錐内部、Dirac cone 内部、中間領域はそれぞれ次の形になる。

```lean
NormalizedLightCone s β := |β| < 1
NormalizedDiracCone s β := |β| < Alpha s
NormalizedIntermediateRegion s β := Alpha s ≤ |β| ∧ |β| < 1
```

実速度での cone 判定と無次元化後の cone 判定は同値である。

```lean
theorem timelike_iff_normalized_light {s : Speeds} {v : ℝ} :
    TimelikeCone s v ↔ NormalizedLightCone s (Beta s v)

theorem dirac_iff_normalized_dirac {s : Speeds} {v : ℝ} :
    DiracCone s v ↔ NormalizedDiracCone s (Beta s v)

theorem intermediate_iff_normalized_intermediate {s : Speeds} {v : ℝ} :
    IntermediateRegion s v ↔ NormalizedIntermediateRegion s (Beta s v)
```

### 9. ラピディティ表示では Dirac cone 境界は有限 cutoff になる

`LeanPlayground/ConeGauge/Hyperbolic/Rapidity.lean` では

```lean
β = Real.tanh ρ
ρ = Real.artanh β
```

を用いる。
mathlib の `Real.tanhPartialEquiv` により、実ラピディティ全体と
開区間 `(-1, 1)` の間の強い部分同型として扱える。
Lean 上でも `RapidityToBeta` と `BetaToRapidity` は、正規化光円錐内部で
相互逆として使える。

```lean
theorem betaToRapidity_left_inv (ρ : ℝ) :
    BetaToRapidity (RapidityToBeta ρ) = ρ

theorem rapidityToBeta_right_inv {s : Speeds} {β : ℝ}
    (h : NormalizedLightCone s β) :
    RapidityToBeta (BetaToRapidity β) = β
```

Dirac cone 境界は

```lean
def DiracRapidityCutoff (s : Speeds) : ℝ :=
  Real.artanh (Alpha s)
```

で表され、`0 < DiracRapidityCutoff s` と

```lean
Real.tanh (DiracRapidityCutoff s) = Alpha s
```

が証明されている。
この読みでは、Dirac cone は有限ラピディティ cutoff の内側、物理光円錐境界は
`|β| = 1` に対応する双曲的な理想境界への極限として解釈できる。
双曲テッセレーション、境界双対、ブラックホールのエルゴ領域、アイランド公式との接続は、
この低次元の順序構造と `tanh`/`artanh` 部分同型の上に置く次段階の課題である。

### ハードウェア signal cone のメタシミュレーション

`LeanPlayground/ConeGauge/Hardware/SignalCone.lean` では、実機パラメータを仮想的に入れるための
軽量 proxy を追加した。

```lean
structure HardwareSubstrateProxy where
  physicalLightSpeed : ℝ
  signalSpeed : ℝ
  clockPeriod : ℝ
```

`signalSpeed < physicalLightSpeed` と各正値性を持たせ、同一単位系で

```text
distance ≤ signalSpeed * elapsedTime
```

を `HardwareSignalCone` として読む。
また `SignalDistancePerCycle := signalSpeed * clockPeriod` により、
1 clock あたりの到達可能距離を計算できる。

toy example では `physicalLightSpeed = 3`、`signalSpeed = 2`、`clockPeriod = 5`
を置き、Lean 上で `SignalDistancePerCycle = 10` や、
`distance = 11, elapsedTime = 5` は物理光 cone には入るが hardware signal cone には入らない、
という計算を確認している。

この層は、ハード基板上の物理的・電気的 signal bound の proxy であり、
Theta-Mobius の computational effective cone や `HasInternalTimeCoordinate` とはまだ同一視しない。
`HardwareSignalCone → HardwarePhysicalCone` は示すが、
`HardwareSignalCone → HasNonzeroInternalTimeReading` や
`HardwareSignalCone → HeisenbergUncertaintyWitness` は追加していない。

### 電磁波モードと不確定性 witness

`LeanPlayground/ConeGauge/Quantum/Oscillator.lean` では、電磁波モードを
量子調和振動子として扱うための抽象 package を追加している。

```lean
structure EMFieldMode where
  frequency : ℝ
  frequency_pos : 0 < frequency
  waveSpeed : ℝ
  waveSpeed_pos : 0 < waveSpeed

structure QuantumOscillatorConstants where
  hbar : ℝ
  hbar_pos : 0 < hbar
  omega : ℝ
  omega_pos : 0 < omega
```

`EMFieldMode.physicalLight` は `waveSpeed := c`、`EMFieldMode.effectiveDirac`
は `waveSpeed := vF` としてモードを作る。
ただし、これは古典的な場モードの速度スロットを決めるだけであり、
量子化や不確定性原理を自動では与えない。

不確定性原理 v1 では、正準交換関係と Heisenberg bound はどちらも
明示 witness として持つ。

```lean
structure CanonicalCommutationWitness (K : QuantumOscillatorConstants) where
  canonicalCommutation : Prop
  canonicalCommutation_holds : canonicalCommutation

structure HeisenbergUncertaintyWitness
    (K : QuantumOscillatorConstants) (U : QuadratureUncertainty) where
  uncertainty_bound : K.hbar / 2 ≤ U.deltaQ * U.deltaP
```

さらに Robertson proxy 層として、正準交換関係 witness、交換子の数値スケール、
Robertson bound assumption から `HeisenbergUncertaintyWitness` を組み立てる経路を追加している。

```lean
structure CanonicalCommutationScaleProxy (K : QuantumOscillatorConstants) where
  commutatorMagnitude : ℝ
  commutatorMagnitude_nonneg : 0 ≤ commutatorMagnitude
  commutatorMagnitude_eq_hbar : commutatorMagnitude = K.hbar

structure RobertsonUncertaintyAssumption
    (K : QuantumOscillatorConstants) (U : QuadratureUncertainty) where
  canonical : CanonicalCommutationWitness K
  commutationScale : CanonicalCommutationScaleProxy K
  robertson_bound :
    commutationScale.commutatorMagnitude / 2 ≤ U.deltaQ * U.deltaP
```

`LeanPlayground/ConeGauge/Quantum/HilbertProxy.lean` では、その手前の抽象 Hilbert/observable
proxy 層も追加している。

- `AbstractHilbertSpaceProxy`
  - 状態型、observable 型、期待値、分散、分散非負性を持つ軽量 proxy。
- `SelfAdjointObservableProxy`
  - observable と自己共役性 witness を持つ。
- `CommutatorExpectationProxy`
  - 交換子期待値と、その実数スケールを明示的に持つ。
- `RobertsonDerivationProxy`
  - state、observable、quadrature realization、commutator expectation、Robertson bound witness を束ねる。
  - `RobertsonUncertaintyAssumption` へ変換できる。

安全な流れは次の通りである。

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

`EMFieldMode` だけから `HeisenbergUncertaintyWitness` は導かない。
また、正則テッセレーションや syndrome-like readout から不確定性原理を
直接導く theorem も追加していない。
Robertson proxy も、Hilbert 空間・自己共役作用素・Cauchy-Schwarz による
本格的な Robertson inequality の証明ではなく、次段階の明示 assumption package である。
`AbstractHilbertSpaceProxy` も mathlib の Hilbert 空間型クラスではなく、
作用素交換子計算や複素ノルム計算はまだ行わない。

### 有限グラフ上の量子モード proxy

`LeanPlayground/ConeGauge/Quantum/GraphMode.lean` では、有限パッチや有限メッシュを
field mode の基盤として扱うための `FiniteModeGraph` を追加している。

```lean
structure FiniteModeGraph where
  Vertex : Type
  Adj : Vertex → Vertex → Prop
  boundary : Vertex → Prop
```

実際には、頂点型が finite であること、隣接関係が対称かつ loop-free であること、
境界判定があることもフィールドとして持つ。
この有限グラフは、双曲テッセレーションの有限パッチ、またはオロイド・スフェリコン等の
有限メッシュを共通に受けるための proxy である。

安全な流れは次の通りである。

```text
FiniteModeGraph
→ FieldModeOnGraph
→ QuantizedGraphMode
→ QuantizedOscillatorMode.heisenbergUncertainty
```

Robertson 経由で読む場合は次の形になる。

```text
FiniteModeGraph
→ FieldModeOnGraph
→ RobertsonGraphMode
→ QuantizedGraphMode
→ QuantizedOscillatorMode.heisenbergUncertainty
```

抽象 Hilbert proxy まで含める場合は次の形になる。

```text
FiniteModeGraph
→ FieldModeOnGraph
→ GraphModeHilbertAssignment
→ RobertsonGraphMode
→ QuantizedGraphMode
→ QuantizedOscillatorMode.heisenbergUncertainty
```

ここでも `FiniteModeGraph` だけから量子化や不確定性原理は出ない。
`QuantizedGraphMode` が明示的に `QuantizedOscillatorMode` を持つ場合、または
`RobertsonGraphMode` が明示的に `RobertsonUncertaintyAssumption` を持つ場合、
あるいは `GraphModeHilbertAssignment` が明示的に `RobertsonDerivationProxy` を持つ場合だけ、
既存の Heisenberg bound witness を取り出す。

### 10. Dirac エルゴ領域と horizon は局所境界として扱う

`LeanPlayground/ConeGauge/Cone/ErgoHorizon.lean` では、既存の中間領域に
物理的な読みを与える。

```lean
def DiracErgoRegion (s : Speeds) (v : ℝ) : Prop :=
  TimelikeCone s v ∧ ¬ DiracCone s v

def DiracHorizon (s : Speeds) (v : ℝ) : Prop :=
  |v| = s.vF

def PhysicalLightHorizon (s : Speeds) (v : ℝ) : Prop :=
  Lightlike s v
```

`DiracErgoRegion` は `IntermediateRegion` と同値である。
したがって `vF ≤ |v| ∧ |v| < c` を、物理光円錐の内側だが
有効 Dirac cone の外側にある領域として読む。
ただし `DiracHorizon` はこの段階では `|v| = vF` という局所境界であり、
一方向への脱出不能性や大域的 horizon 構造はまだ仮定していない。

### 11. 有効 Dirac 分散は `E² = Δ² + (p vF)²` として扱う

`LeanPlayground/ConeGauge/Dynamics/DiracDispersion.lean` では、画像で出てきた

```text
E² = (m* vF²)² + (p vF)²
```

を、より一般に

```lean
energySquared D = D.restEnergySq + (D.momentum * D.speeds.vF) ^ 2
```

として形式化する。
通常の実有効質量では

```lean
restEnergySq = (mEff * s.vF ^ 2) ^ 2
```

であり、この場合 `E²` は非負である。
一方、tachyonic または不安定モード候補を表したい場合のために、
`restEnergySq` 自体は一般の実数として残している。

```lean
def ImaginaryEnergyCandidate (D : DiracDispersion) : Prop :=
  D.energySquared < 0

def TachyonicGapCandidate (D : DiracDispersion) : Prop :=
  D.restEnergySq < 0
```

証明済みなのは、虚エネルギー候補なら gap 二乗スロットが負でなければならない、
という片方向である。

```lean
theorem imaginaryEnergy_implies_tachyonicGap
```

ただし、虚エネルギー候補や tachyonic gap は、それだけでは非エルミート性、
非零の時間読み、時間座標を自動では与えない。
非エルミート遷移に接続したい場合は、次のような明示的仮定を置く。

```lean
def MaySignalNonHermiticity
    (D : DiracDispersion) (τ : TransitionState) : Prop :=
  D.ImaginaryEnergyCandidate → τ.nonHermitian
```

### 12. 場所依存の signed mass profile は分散とは別に持つ

Jackiw-Rebbi 型の読みでは、Dirac ハミルトニアンの質量を場所の関数として扱う。

```text
H = vF(px σx + py σy) + m(x)vF² σz
```

`LeanPlayground/ConeGauge/Dynamics/MassProfile.lean` では、この signed mass
field を次のように別データとして持つ。

```lean
structure DiracMassProfile where
  speeds : Speeds
  mass : ℝ → ℝ
```

各点での局所分散は、既存の通常実質量 Dirac 分散へ戻す。

```lean
localRestEnergySq M x = (M.mass x * M.speeds.vF ^ 2) ^ 2
localDispersion M x momentum =
  DiracDispersion.ofRealMass M.speeds (M.mass x) momentum
```

このため、局所的には `E² ≥ 0` であり、虚エネルギー候補とは別層である。
一方で、二乗量 `restEnergySq` だけを見ると `m(x)` と `-m(x)` は区別できない。
Jackiw-Rebbi 的な情報は、次のような signed mass 側に残す。

```lean
def MassNode (M : DiracMassProfile) (x : ℝ) : Prop :=
  M.mass x = 0

def MassSignWall (M : DiracMassProfile) (x₀ : ℝ) : Prop := ...
```

ここでの区別は次の通りである。

* `DiracHorizon`: 速度空間の境界 `|v| = vF`
* `MassNode`: 実空間の境界 `m(x)=0`
* `MassSignWall`: `m(x)` の左右符号反転
* `DiracDispersion`: 各点 `x` での局所分散

ただし、符号反転から `m(x₀)=0` を導くには連続性が必要であり、境界状態や
ゼロモードの存在には作用素・境界条件などの解析的仮定が必要である。
この段階では、それらを定理としては主張しない。

### 13. 固有時は内部時間読みや時計そのものではなく、時計位相の駆動源として扱う

`LeanPlayground/ConeGauge/Dynamics/ProperTime.lean` では、光イオン時計の
固有時効果を、内部時間読みや時間座標へ直接同一視せずに中間層として置く。
時計の内部自由度は固有時で位相発展するが、SODS/vSODS のような周波数シフトは
平均固有時 `⟨τ⟩` でも半古典的に再現できる。

```lean
structure ClockTrapParameters where
  epsilonM : ℝ
  epsilonC : ℝ
  omegaC : ℝ
  time : ℝ
  meanOccupation : ℝ
  squeezeR : ℝ
```

低次近似のスカラー量として、次を記録する。

```lean
sodsShift P = -P.epsilonM * (2 * P.meanOccupation + 1) / 4
vacuumSodsShift P = -P.epsilonM / 4
squeezedSodsShift P = -P.epsilonM * Real.cosh (2 * P.squeezeR) / 4
```

squeezed visibility の低次近似は、clock-motion entanglement を示す
量子的固有時 witness 候補として扱う。

```lean
def VisibilityLossWitness (P : ClockTrapParameters) : Prop :=
  P.squeezedVisibilityApprox < 1
```

一方、qSODS は制御・射影プロトコルに依存するため、この段階では式を固定せず、
抽象 witness としてだけ残す。

```lean
inductive ClockTrapParameters.QSodsWitness
    (_P : ClockTrapParameters) : Prop
```

非零の時間読みに接続したい場合は、明示的な寄与仮定を置く。

```lean
def MayInduceNonzeroInternalTimeReading
    (P : ClockTrapParameters) (τ : TransitionState) : Prop :=
  P.QuantumProperTimeWitness → HasNonzeroInternalTimeReading τ
```

したがって、固有時効果や visibility loss だけから非零読みや時間座標は出ない。
`proper time` は `InternalTimeReading` そのものではなく、transition state の擬エントロピー虚部へ
寄与しうる外部相対論的な駆動源として扱う。

### 14. 時間反転対称な非相反光学テンソルと虚数ゲージ hopping

`Photonic.NonreciprocalTensor` では、論文の実2×2テンソルを複素行列へ埋め込む。

```lean
def nonreciprocalTensor (r a b : ℝ) : OpticalTensor2 :=
  !![(r : ℂ), (a : ℂ); (b : ℂ), (r : ℂ)]
```

この文脈の時間反転 `M* = M` は成分ごとの複素共役であり、Mathlib の
行列 star、すなわち共役転置 `Mᴴ` ではない。このため、時間反転、相反性、
エルミート性を別の述語として持つ。

```lean
def IsTimeReversalInvariant (M : OpticalTensor2) : Prop :=
  M.map star = M

def IsReciprocal (M : OpticalTensor2) : Prop :=
  M.transpose = M
```

実成分なので時間反転は常に成立する。一方、相反性とエルミート性はいずれも
`a = b` と同値であり、`a ≠ b` なら非エルミートである。
`a*b < 0` では `sqrt (-a*b)` が正となり、固有値は厳密に
`r ± i sqrt (-a*b)` の複素共役対になる。`b=-a` の場合は、円偏光基底で
`r+ia` と `r-ia` に対角化される。

`Photonic.ImaginaryGaugeHopping` は局所 hopping

```lean
right = base * Real.exp strength
left  = base * Real.exp (-strength)
```

を表す。`base ≠ 0` の下で相反性は `strength = 0` と同値であり、
積 `right * left = base^2` は強度によらない。方向反転は
`strength ↦ -strength` として左右 hopping を交換する。
ただし `base = 0` では任意の強度で左右ともゼロになるため、
非対称性の定理には `base ≠ 0` が必要である。

この虚数ゲージ強度、光学固有値の虚部、`pseudoEntropy.im` は互いに別の量である。
`Examples/PhotonicImaginaryGauge.lean` には、非零ゲージと非対称 hopping を持ちながら
擬エントロピー時間読みが原点にある具体例を置いている。

### 15. 4×4 Hatano–Nelson 遷移から擬エントロピーまで

`Photonic.HatanoNelson4` は二サイト基底 `Fin 2 × Fin 2` 上で

```text
H(g) = J (exp(g) |01><10| + exp(-g) |10><01|)
```

を定義し、Hamiltonian と時間発展が対角ゲージ行列による相似変換であることを
証明する。これは純粋な4×4行列計算である。

`QuantumValidation.HatanoNelsonTransition` 以降では証明を別層に分ける。
独立な右状態・左事後選択から `T = |R><L|` と `χ = <L|R>` を作り、
`Tr T = χ`、`partialTraceB` のトレース保存、`χ ≠ 0` の下で
`Tr τ_A = 1` を順に証明する。さらに特性多項式の因数分解を保持する
`SpectrumWitness2` により、縮約行列と完全な二固有値を接続する。

一方、

```text
backward(g) = conjugate(forward(g))
forward(-g) = backward(g)
spectrum(-g) = conjugate(spectrum(g))  （固有値ラベル交換を許す）
logBranch(conj z) = conj(logBranch(z))
```

は相似変換だけからは従わない。境界交換、固有値ラベル、対数分枝の三条件を
別々の仮定として要求し、全てが揃った場合に限って
`Sₚ(-g) = conj(Sₚ(g))` と `Im Sₚ(-g) = -Im Sₚ(g)` を導く。
したがって、純粋な行列恒等式と事後選択・分枝に依存する物理条件は Lean の
定理シグネチャ上でも区別されている。

## 明示的な仮定を置けば言えること

内部成分が非エルミート性に寄与する、という関係は定義できる。

```lean
def MayContributeToNonHermiticity {𝓘 : InternalSpace}
    (v : GaugeVelocity 𝓘) (τ : TransitionState) : Prop :=
  v.hasInternalComponent → τ.nonHermitian
```

これは法則ではなく、モデル仮定の形である。
この仮定と、実際に内部成分があることを束ねると、非エルミート性は証明できる。

```lean
structure NonHermitianContribution {𝓘 : InternalSpace}
    (v : GaugeVelocity 𝓘) (τ : TransitionState) where
  hasInternal : v.hasInternalComponent
  contributes : MayContributeToNonHermiticity v τ
```

ここから言えるのは `τ.nonHermitian` までである。
非零の時間読みまで言いたい場合は、さらに `HasNonzeroInternalTimeReading τ` を明示的に含める。

```lean
structure NonzeroInternalTimeReadingContribution {𝓘 : InternalSpace}
    (v : GaugeVelocity 𝓘) (τ : TransitionState) where
  nonHermitianContribution : NonHermitianContribution v τ
  hasNonzeroInternalTimeReading : HasNonzeroInternalTimeReading τ
```

また、より直接的な仮定の束として次もある。

```lean
def NonzeroInternalTimeReadingAssumption {𝓘 : InternalSpace}
    (v : GaugeVelocity 𝓘) (τ : TransitionState) : Prop :=
  v.hasInternalComponent ∧ τ.nonHermitian ∧ HasNonzeroInternalTimeReading τ
```

この仮定を置いた場合だけ、内部成分・非エルミート性・非零読みを同じモデル内で同時に扱える。
時間座標と進行時計は別の構造である。

## Lean では言っていないこと

### 1. 内部成分だけから非零読みや時間座標は出ない

現在のライブラリは次を定理として持たない。

```lean
v.hasInternalComponent → HasNonzeroInternalTimeReading τ
```

これは意図的である。
内部成分は時間読みに「寄与しうる」かもしれないが、必ず非零読みを生むとは置かない。

`Examples/Counterexamples.lean` には、内部成分があり、非エルミート遷移もあるが、擬エントロピーが実なので内部時間読みが原点にある例がある。

```lean
example : AtInternalTimeOrigin internalNonHermitianOriginModel.transition
```

### 2. 非エルミート性だけから非零読みや時間座標は出ない

現在のライブラリは次を定理として持たない。

```lean
τ.nonHermitian → HasNonzeroInternalTimeReading τ
```

非エルミート遷移であっても、擬エントロピー虚部が 0 なら時間読みは原点にある。

### 3. Lorentzian/relativistic CK row だけから非零の時間読みや時間座標は出ない

現在の形式化では、相対論的 CK row は時空側の分類である。
非零読みは遷移状態 `τ.pseudoEntropy.im` の非ゼロ性で決まるが、時間座標は決まらない。

したがって次のような読みは採用していない。

```lean
CK.metricKind M.params = CK.MetricKind.lorentzian → HasInternalTimeCoordinate _
```

### 4. 非可換性や holonomy だけから非零の時間読みや時間座標は出ない

`GaugeHolonomy` や `InternalGroup.NonCommutativeWitness` は、内部自由度が非自明であることや、内部群に非可換な組があることを表す。
しかし、それらは `HasNonzeroInternalTimeReading`、`HasInternalTimeCoordinate`、
または `nonHermitian` に自動接続されていない。

現在言えるのは、たとえば非自明 holonomy から内部成分つき速度を作れること、そしてその速度の cone 判定は実部だけを見ることまでである。

## 相対論的・宇宙論的擬エントロピーについての読み

相対論的または宇宙論的な擬エントロピーの文脈でも、現在の Lean 形式化では次の読みになる。

1. 背景が Lorentzian/relativistic であることは CK 側で表せる。
2. しかし、それだけでは時間座標や進行時計は出ない。
3. 擬エントロピーの虚部が非ゼロなら、原点から離れた読みだけが成立する。
4. 擬エントロピーが実なら、非エルミート性や内部成分があっても読みは原点にある。

このため、「非ゼロ内部成分なら必ず内部時間読みが非ゼロ」という読みは、相対論的文脈でも採用していない。
採用しているのは、より弱い次の読みである。

```lean
HasNonzeroInternalTimeReading τ ↔ τ.pseudoEntropy.im ≠ 0
```

内部成分や非エルミート性は、モデルによって擬エントロピー虚部に関係するかもしれない。
ただしその関係は、Lean では theorem ではなく明示的な非零読み寄与仮定として置く。

## 実装上の境界線

現在の Level 0 形式化では、まだ次を実装していない。

- `SU(3)`
- Lie algebra
- Wilson line
- trace
- 一般次元の非エルミートスペクトル理論
- 経路積分や測度論的な擬エントロピー
- 宇宙論的 horizon entropy の具体モデル

これらは将来の層で追加できる。
ただし追加する場合も、`InternalSpace`、`GaugeVelocity`、`TransitionState`、
`InternalTimeReading` の境界を保つのが安全である。
特に、群論的・幾何学的な非自明性と非零読み・時間座標・進行時計を無条件に結ぶ
theorem は、別途物理モデルの仮定なしには追加しない方がよい。

## 主要ファイル

- `LeanPlayground/ConeGauge/Basic/Speeds.lean`
  - `c`, `vF`, `0 < c`, `0 < vF`, `vF < c`
- `LeanPlayground/ConeGauge/Cone/RealCone.lean`
  - 実速度 cone と包含補題
- `LeanPlayground/ConeGauge/Gauge/InternalSpace.lean`
  - Level 0 内部自由度
- `LeanPlayground/ConeGauge/Gauge/GaugeVelocity.lean`
  - 内部成分つき速度と実部による cone 判定
- `LeanPlayground/ConeGauge/Entropy/TransitionState.lean`
  - 擬エントロピー、時間読み、原点、モデル仮定
- `LeanPlayground/ConeGauge/Entropy/InternalTimeCoordinate.lean`
  - 補助観測量と時間読みによる大域的な状態分離、および
    `PseudoEntropyCoordinateRealization` による擬エントロピー読みとの明示的接続
- `LeanPlayground/ConeGauge/Entropy/InternalPhaseClock.lean`
  - wrapped phase、winding、unwrapped time、進行方向
- `LeanPlayground/ConeGauge/Entropy/TwoVariableAutomorphismBridge.lean`
  - 二変数多項式自己同型が明示的に与えられたときの条件付き原点断面 bridge
  - 複素条件 `T = 0` から実数条件 `pseudoEntropy.im = 0` への片方向接続
- `LeanPlayground/ConeGauge/Dynamics/Contribution.lean`
  - 非エルミート寄与と非零時間読み寄与の仮定パッケージ
- `LeanPlayground/ConeGauge/CK/Kappa.lean`
  - `κ₂ = -1 / c^2` と `κ₂_eff = -1 / vF^2`
- `LeanPlayground/ConeGauge/Photonic/NonreciprocalTensor.lean`
  - 実2×2光学テンソル、時間反転、相反性、固有値、円偏光基底
- `LeanPlayground/ConeGauge/Photonic/ImaginaryGaugeHopping.lean`
  - 左右 hopping、積不変量、方向反転、増幅・減衰領域
- `LeanPlayground/ConeGauge/Photonic/GaugeSimilarity.lean`
  - 対角ゲージ相似変換、固有値・trace・det・特性多項式の不変性
  - 対数行列と縮約が相似共変である場合の擬エントロピー no-go
- `LeanPlayground/ConeGauge/Examples/PhotonicImaginaryGauge.lean`
  - 非相反・相反・等方・虚数ゲージ境界例と意味論ガードレール
- `LeanPlayground/QuantumValidation/SpectralPseudoEntropy.lean`
  - 2固有値スペクトル、対数分枝、共役反転、分枝ジャンプ公式
- `LeanPlayground/QuantumValidation/PhotonicImaginaryGaugeBridge.lean`
  - 純粋相似変換、滑らかな非EP応答、exceptional point の三対照モデル
- `LeanPlayground/ConeGauge/Examples/Counterexamples.lean`
  - 過剰主張を避けるための反例モデル
- `LeanPlayground/ConeGauge/Examples/RelativisticPseudoEntropy.lean`
  - 相対論的 CK row と擬エントロピー虚部の分離
- `LeanPlayground/ConeGauge/Specification.lean`
  - 形式化の guardrail theorem 集

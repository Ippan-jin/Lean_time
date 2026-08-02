# 量子系 Lean 横断検証環境

この環境は、互換性の異なる量子系 Lean ライブラリを一つの Lake
依存グラフへ無理に混在させず、固定コミットの独立 checkout と共通の検査規約で
横断検証するためのハーネスである。

検証対象は次の四つである。

| 対象 | Lean | 固定コミット | この環境での検査 |
| --- | --- | --- | --- |
| ローカル ConeGauge | 4.30.0 | 現在の作業ツリー | 擬エントロピー計算契約と四層意味論 |
| Lean-QIT | 4.30.0 | `48d45151754c3f6a5c2c4a46d639526e41bd7456` | 状態、部分トレース、CPTP 合成、von Neumann entropy |
| Lean-Quantum | 4.29.0-rc6 | `e8603bc958f7f1fa47d26d1b781db4cd69800679` | 非負作用素上の sandwiched Rényi DPI |
| TNLean | 4.32.0 | `eb619d24829577f056e3003e94898083bafb89c3` | MPS 基本定理と `D²` spanning bound |

外部 checkout とログは `Lean/.cache/quantum-validation/` に置かれ、Git には
追加されない。

## 実行

最小のローカル検査:

```sh
cd /Users/jin/Documents/シータプロジェクト/Lean
./QuantumValidation/check.sh local
```

個別の外部検査:

```sh
./QuantumValidation/check.sh lean-qit
./QuantumValidation/check.sh lean-quantum
./QuantumValidation/check.sh tnlean
```

全検査:

```sh
./QuantumValidation/check.sh all
```

初回の外部検査は、それぞれの Lean toolchain と Mathlib キャッシュを取得する。
ネットワークを使わず既存キャッシュだけで再検査する場合は
`QV_OFFLINE=1` を付ける。Mathlib キャッシュ取得を明示的に飛ばす場合は
`QV_SKIP_CACHE=1` を使う。

## 何を機械検査するか

各アダプタは主要な公開定理を単に `#check` するのではなく、同じ型のローカル定理として
再適用する。続いて `#print axioms` を実行し、対象定理の依存が Lean/Mathlib で通常使う
`propext`、`Classical.choice`、`Quot.sound` だけであることを
`check_axiom_log.py` が確認する。`sorryAx` や独自公理が対象定理の依存閉包へ入れば
検査は失敗する。

`audit_lean.py` はコメントと文字列を除外して、外部リポジトリ全体の `sorry`、
`admit`、`axiom` 宣言も検査する。Lean-QIT と Lean-Quantum は finding をエラーにする。
TNLean は現在の上流状態を正直に反映し、リポジトリ全体の未完証明を報告しつつ、
公開済み MPS 対象定理については別途 `#print axioms` を厳格検査する。上流で明示的に
許可されている
`hayashi_ssa_equality_characterization_forward` だけは全体監査で既知公理と表示する。

## 擬エントロピー仮説との接続

`LeanPlayground.QuantumValidation.PseudoEntropyBackend` は次の入力を要求する。

1. 境界状態間の overlap と、その非零証明
2. 正規化された遷移作用素
3. 部分系への reduction
4. 分枝規約を含む `-Tr (τ log τ)` の複素値評価
5. reduced transition の非エルミート性判定

ここから得られるのは `InternalTimeReading = Im S(p)` というスカラー読みまでである。
大域座標には `BackendCoordinateRealization` の単射性、進行時計には
`BackendClockRealization` の strictly monotone な unwrapped time を別途要求する。

ローカル実装では、任意の非正規行列の行列対数を仮定せず、
`SpectralPseudoEntropy.lean` の `LogBranch` と `ReducedSpectrum2` により
2固有値上の分枝付き対数を明示する。主要な検査内容は次の通りである。

- 相似変換で遷移作用素と対数を同時に共変輸送した場合、
  `-Tr (τ log τ)` は変化しない。
- 縮約が同じ相似変換に対して共変である場合、この no-go は縮約後にも残る。
  正規化、射影、部分縮約、ポストセレクションがこの共変性を破る場合は
  定理の仮定を満たさないため、別の具体証明が必要になる。
- `λⱼ(-g) = conj (λⱼ(g))` と共役互換な対数分枝から
  `Sₚ(-g) = conj (Sₚ(g))`、`Im Sₚ` の奇関数性、`g = 0` の原点読みを導く。
- 固有値ごとの整数分枝ラベル変更について
  `ΔS = -2πi Σⱼ kⱼλⱼ` を厳密に検査する。trace 1 で共通シフトなら
  `ΔS = -2πik` となる。

### 複素 toy spectrum と winding

ローカル toy model は
`λ₁ = a + ib`、`λ₂ = 1 - a - ib` を抽象的な trace-one spectrum と
2×2 対角行列の両方として実現する。`0 < a < 1` では両固有値が右半平面に
留まるので、固定した log branch 上で

`S(a,b,w) = Hℂ(a,b) + 2πiw`

を証明する。ここで `w` は spectrum の追加成分ではなく、選択した branch を
`-w` だけずらす整数履歴である。`b = 0` では `Hℂ(a,0) = H(a)` となり、
`Re S = H(a)`、`Im S = 2πw` を得る。二つの局所 patch の代表と winding を
反対向きに変える具体例により、局所位相・選択 branch・被覆上の実時間の
整合性を検査する。

連続側では `r > 1/2` として
`λ₁(s) = 1/2 + r exp(2πis)`、
`λ₂(s) = 1/2 - r exp(2πis)` を一周させる。切り開いた区間上で二つの
連続 log lift を明示し、endpoint で両方が同じ整数だけ変わることを証明する。
共通 shift が `+1` のとき trace-one 擬エントロピーの endpoint 差は
`-2πi`、wrapped phase の winding は `-1` である。逆経路では符号が反転する。
この定理は周期ごとの正味変化だけを述べ、連続経路上の strict monotonicity を
仮定または導出しない。

### 4×4 Hatano–Nelson からの証明鎖

`HatanoNelson4.lean`、`HatanoNelsonTransition.lean`、
`MatrixSpectrum2.lean`、`HatanoNelsonPseudoEntropy.lean` は次を分割して検査する。

1. `Fin 2 × Fin 2` 基底上の4×4 Hamiltonian と時間発展が、対角
   imaginary-gauge 行列による相似変換である。
2. 独立な右 ket・左 bra から非正規化遷移
   `T = |R⟩⟨L|` と `χ = ⟨L|R⟩` を作り、`Tr T = χ` を示す。
3. `partialTraceB` がトレースを保存し、`χ ≠ 0` の証明を受け取った場合に
   限って `τ_A = Tr_B(T)/χ` を構成し、`Tr τ_A = 1` を示す。
4. `SpectrumWitness2 τ_A` が特性多項式を2根で完全に因数分解し、二つの値が
   実際の固有値であり、他の固有値がないことを示す。単一励起部分空間では
   4×4外積から対角2×2縮約と完全固有値式まで具体的に証明済みである。
5. 前向き・後ろ向き境界データの共役、スペクトル共役（固有値ラベルの交換を
   許す）、対数分枝互換性を別々の仮定として保持し、その全てが揃ったときに
   `Sₚ(-g) = conj(Sₚ(g))` と `Im Sₚ` の奇関数性を導く。

この分離により、Hamiltonian の相似変換だけから事後選択後の共役反転や
擬エントロピー時間読みを推論していないことを定理シグネチャ上で確認できる。
また `χ ≠ 0`、対数分枝の定義域、レプリカ測定の可視度は互いに異なる条件である。

### 相対DEQ時間軌道との接続

`TemporalGaugeBridge.lean` は、時間添字 `n` と imaginary-gauge パラメータ `g` を
別の軸として保持し、次の二つの対称性を合成する。

1. `GaugeTemporalOrbit` は、相対DEQの一段更新
   `step state = phaseStep • state` と有限位数条件
   `phaseStep ^ period = 1` から
   `stateAt (n + period) g = stateAt n g` を導く。
2. `TemporalSpectralFamily` は、各時刻の完全2固有値族について、固有値交換を
   許した共役反転と対数分枝互換性から
   `Sₚ(n, -g) = conj(Sₚ(n, g))` および虚部の奇性を導く。
3. `TemporalGaugeBridge.spectrum_agrees` は、時刻付きスペクトルが相対DEQ軌道の
   状態から読み出されたスペクトルであることを明示的に要求する。これにより、
   軌道由来の `InternalTimeReading` について時間周期性とゲージ反転奇性が同時に
   成立する。

宣言された `period` は正だが、必ずしも最小周期ではない。
厳密な分周期応答は `GaugeTemporalOrbit.IsExactPeriodAt`、一段で実際に状態が変わる
ことは `HasNontrivialStepAt` として別条件にしている。また、有限軌道上の状態関数
として構成した読みは周期的であり、strictly monotone な進行時計ではない。
経過周期数を読むには、位相の連続リフトまたは巻き数を別途追加する必要がある。

`PhotonicImaginaryGaugeBridge.lean` は、次の三つの対照モデルを提供する。

1. 純粋相似変換モデル：`g ≠ 0` で hopping が非相反でも擬エントロピーは実数で、
   時間読みは原点に留まる。
2. 滑らかな非EPモデル：`sinh g = (exp g - exp (-g))/2` から作る右半平面内の
   `λ₁ = p + i sinh g`, `λ₂ = 1-p-i sinh g` を用い、`p ≠ 1/2` では
   `g = 0` の虚部一次応答が非零で、十分小さい非零 `g` に対して
   `Im Sₚ(g) ≠ 0` となる。固有値は全 `g` で非縮退し、分枝切断も横断しない。
3. EPモデル：固有値は `1/2 ± sqrt(t²-γ²)` で `g` に依存せず、
   `t² > γ²`、`t² < γ²`、`t² = γ²` の三領域を分類する。
   `t ≠ 0` かつ `t² = γ²` では固有空間が一次元である。

これにより、機械検査可能なガードレールは以下の三例へ拡張された。

- `g ≠ 0` かつ非相反だが `Im Sₚ = 0`
- EPまたは複素共役固有値対だが `Im Sₚ = 0`
- EPも分枝横断もないが、局所的に `Im Sₚ ≠ 0`

重要な境界は以下である。

- Lean-QIT の `State` は正半定値・trace 1 の密度行列であり、通常の
  `State.vonNeumann : ℝ` は複素埋め込みしても虚部がゼロである。
- Lean-Quantum は有限次元 Hilbert 空間、CPTP、作用素不等式、Rényi DPI に強いが、
  現時点のアダプタは非エルミート遷移作用素の複素対数を供給しない。
- TNLean は MPS・transfer operator・量子 Perron–Frobenius の検査に使えるが、
  MPS 基本定理そのものは擬エントロピー虚部を時間座標へ変換しない。

したがって、この環境は量子情報側の部品と証明健全性を検証できるが、
「虚部が物理的時間である」というホログラフィック解釈を証明したことにはならない。
次の実装段階は、具体的な初期状態・事後選択に対する overlap 非零性と
固有値公式、レプリカ量 `G₂`・`Z₂` と可視度条件、および連続経路が主値対数の
分枝切断を横断する位相的条件を形式化することである。

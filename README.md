# LeanPlayground

[![Lean build](https://github.com/Ippan-jin/Lean_time/actions/workflows/lean-build.yml/badge.svg?branch=main&event=push)](https://github.com/Ippan-jin/Lean_time/actions/workflows/lean-build.yml)
[![Proof audit](https://github.com/Ippan-jin/Lean_time/actions/workflows/proof-audit.yml/badge.svg?branch=main&event=push)](https://github.com/Ippan-jin/Lean_time/actions/workflows/proof-audit.yml)
[![Docs](https://github.com/Ippan-jin/Lean_time/actions/workflows/docs.yml/badge.svg?branch=main&event=push)](https://github.com/Ippan-jin/Lean_time/actions/workflows/docs.yml)

Internal-time terminology follows the 2026-07-22 coordinate-origin semantics:
a zero pseudo-entropy imaginary part is an origin reading, not absence of a
clock. Canonical APIs distinguish nonzero readings, global coordinates, and
unwrapped progressing phase clocks. See `../INTERNAL_TIME_COORDINATE_SEMANTICS_JA.md`.

Lean 4 + Mathlib の対話検証用プロジェクトです。

## Winding-resolved internal time

周期位相から得る内的時間は、基底状態上の単一値実関数とは限りません。
`ConeGauge.Entropy.PhaseCover` は wrapped phase
`State → AddCircle (2 * π)` に対し、実数被覆の pullback
`PhaseCoverState` を構成します。同じ基底状態でも整数 deck shift の異なる
sheet を区別し、実数値の `unwrappedTime` はこの拡張状態上で読みます。
経路の持ち上げから loop winding を定義し、非零 winding が連続な大域
実数 lift を妨げること、および deck-sensitive な時間が基底状態関数へ
因子化しないことを別々の no-go 定理として保持します。この pullback cover
は一般には状態空間そのものの普遍被覆ではありません。
`PeriodicPhaseLift` は tick と物理的な基底状態を分離し、基底軌道が一周期で
同じ状態へ戻っても、非零deck増分なら被覆状態は閉じず、正の増分なら実数
時間が厳密に進むことを保持します。

`LocalPhaseAtlas` は局所代表 `θᵢ` と整数 transition
`θⱼ = θᵢ + 2π kᵢⱼ` を持ち、patch 変更時に
`wⱼ = wᵢ - kᵢⱼ` と補正することで `θᵢ + 2πwᵢ` を不変にします。
したがって「状態 + winding」は大域直積の仮定ではなく、各 patch 上の
代数的な局所自明化（型同値）として現れます。現段階ではこれを
homeomorphism や完全な主束とは主張しません。擬エントロピー側では共通 log branch shift
`k` が `S ↦ S - 2πik` を与えるため、sheet winding `w` に branch
shift `-w` を対応させた条件付き bridge だけが
`Im S = unwrappedTime` を主張します。単調性は topology や winding から
推論せず、向き付き trajectory の明示的な `StrictMono` 条件です。

向き反転については、被覆上の変換 `t ↦ -t` と deck 共役
`k ↦ -k` を無条件の幾何学的則として分離しています。擬エントロピー
の共役則は、反転前後で選択 branch が一致するという追加契約の下だけで
成立します。一般の非零 winding で branch 自体も反転する場合には、別の
cross-branch 共役契約が必要であり、atlas の遷移則だけからは推論しません。
さらにatlas反転と明示的なlifted loop割当の可換性を仮定した場合に限り、
同じ定理束から擬エントロピーの偶奇性とloop winding・実時間増分の奇性を
同時に得ます。
円コンパクト化では、既存の右移動位相
`Θℓ(Cᵛ, mᵛ) = -Θℓ(C, m)` をこの被覆へ持ち上げ、T双対が
canonical liftと任意のdeck履歴 `k` をそれぞれ符号反転することも証明します。

複素二固有値 toy model では
`λ₁ = a + ib`、`λ₂ = 1 - a - ib` を trace-one spectrum として扱い、
右半平面 branch 上の局所量 `Hℂ(a,b)` と整数履歴 `w` を
`S(a,b,w) = Hℂ(a,b) + 2πiw` として合成します。`b = 0` では実部が
二項 Shannon entropy `H(p)` となり、虚部は正確に `2πw` です。
局所 patch の代表を一周分変えても winding が逆向きに補正されるため、
選択された擬エントロピーと pullback-cover 上の実時間は変わりません。

これとは別に、半径 `r > 1/2` で二固有値を原点の周りに回す連続 toy
monodromy を用意します。両 log lift が一周後に共通して `+2πi` 変わると、
trace-one 性により擬エントロピーは `-2πi` 変わります。したがって固有値の
正向き一周に対応する擬エントロピー phase winding は `-1` で、逆経路では
`+1` です。これは一周期の正味増分であり、経路途中の単調性は主張しません。

この環境では `elan` をワークスペース内の `.elan/` に入れているため、コマンドは `ELAN_HOME` を指定して実行します。

## Commands

```sh
cd /Users/jin/Documents/シータプロジェクト/Lean

env ELAN_HOME="$PWD/.elan" "$PWD/.elan/bin/lean" --version
env ELAN_HOME="$PWD/.elan" "$PWD/.elan/bin/lake" --version
env ELAN_HOME="$PWD/.elan" XDG_CACHE_HOME="$PWD/.cache" "$PWD/.elan/bin/lake" exe cache get
env ELAN_HOME="$PWD/.elan" "$PWD/.elan/bin/lake" env lean LeanPlayground/Basic.lean
env ELAN_HOME="$PWD/.elan" "$PWD/.elan/bin/lake" build
```

`LeanPlayground/Basic.lean` に命題や途中証明を書き、`lake env lean LeanPlayground/Basic.lean` で検証しながら進めます。

## Quantum validation

Lean-QIT、Lean-Quantum、TNLean は Lean/Mathlib の版が異なるため、
`QuantumValidation/` の横断検証ハーネスが固定コミットの独立 checkout で検査します。
擬エントロピー計算の共通契約、主要定理の再型検査、`#print axioms` 監査を含みます。
ローカル側には、虚数ゲージ相似変換の no-go、分枝付き2固有値擬エントロピー、
滑らかな非EP応答、2×2 exceptional point、整数 branch 履歴、および明示的な
連続 log monodromy の対照モデルも含まれます。
詳細は `QuantumValidation/README.md` を参照してください。

## Conformal sigma models

`LeanPlayground.ConformalSigma` は、世界体積の共形 Killing 対称性から
標的空間の閉ホモセティへ至る幾何学的条件を、2時間物理とは独立した
名前空間で形式化します。標的空間は有限次元実ベクトル空間上の位置依存
擬計量として扱い、重み付き閉ホモセティ
`ℒ_V G = 2κG`、`V♭ = 1/2 dW`、`V(W) = 2κW` を束ねます。

世界体積については、擬リーマン計量、接続、曲率、体積積分、境界流束を
証明付きデータとして受け取ります。この契約の上で、Sezgin--Tanii 型
ボソン作用の共形変分を境界項と標的条件の残差に分解し、閉世界体積または
零境界流束の下で作用の無限小共形変分が零になることを証明します。
物理次元 `p : ℕ` と
形式的次元パラメータ `s : ℝ` は区別し、未再規格化条件へ `p = 0` を直接
代入せず、`V = -v`、`W = -4s 𝒱` による選択済み形式族の `s = 0` 評価だけを
Bars 型閉ホモセティへ接続します。

3次元 `N = 1` 超共形部分では、世界体積 Clifford 作用、Majorana 双線形、
Fierz 恒等式を明示的な証明契約として保持します。これは既存の標的空間
`Cl(2,4)` や CP 構造とは別体系であり、具体ガンマ行列を無条件には
同一視しません。フェルミオン運動・Yukawa・四フェルミ密度と超変換の局所
縮約は模型が供給する表現非依存の演算であり、式(3.3)の基底ごとの成分展開を
構成したものではありません。共形Killingスピノルの双線形則とoff-shell
交換子分解も、この抽象スピノル契約の明示的入力です。その上で、標的条件と
境界流束零から無限小超変分が零になること、および運動方程式項を消去した
on-shell超代数閉包を定理として導出します。

基礎の場は一階Fréchet微分を証明付きで保持します。したがって
`d(V♭)=0` を微分形式として使う箇所では、対称Hessianという二階正則性を
別途明示します。平坦二次模型と1次元指数計量模型には、このHessian証拠と
閉性定理を具体的に実装しています。

## Information geometry

`LeanPlayground.InformationGeometry` は、有限次元の狭義正分布と忠実量子状態を
共通の「正錐—trace-one切片」の視点で形式化します。開アフィン領域上の
Fréchet微分、Eguchiの二点発散から得られる計量・主接続・双対接続、
HessianポテンシャルとAmari--Chentsov三次テンソル、Bregman発散の復元APIを
証明付き契約として提供します。ポテンシャルは同じHessianを持つときに同値とし、アフィン線形な
スケーリング補正と計量の自己相似性を分離します。
非正規化正錐上のKLは `-p+q` 補正を持つ一般化KLとし、通常の
`Σ p log(p/q)` とは等質量切片でのみ一致させます。

古典側では、標準Fisher計量とBW対角制限に対応する `quarterFisherMetric`
を別名で保持します。平方根振幅表示から
`d_F(p,q) = 2 arccos Σᵢ√(pᵢqᵢ)` を定義し、狭義正単体内で `d_F < π`、
`Fin 1` で距離零、二点単体の境界極限で `d_F → π` を証明します。
ここで `-π` は距離値ではなく、向き付き位相を導入した後にだけ現れる符号です。

量子側では、正定値Hermitian行列、trace-zero接ベクトル、Lyapunov方程式と
Bures--Wasserstein計量を扱います。正対角行列にはLyapunov解を具体構成し、
BW計量が `quarterFisherMetric` に縮約する係数を固定します。
`rootFidelity` / `squaredFidelity` と `buresAngle` / `buresChordDistance` は、
規格化の混同を避けるため別APIです。精製振幅の右unitary作用と射影不変性は
直接証明し、fiber同値、水平リフト、polar alignment、Petz単調性や
BKM双対性の大域的・スペクトル的部分は、仮定を隠さない証明付き契約として保持します。
CFC正平方根から `canonicalRootFidelity` は実構成しますが、trace-one上限や
任意の精製商の大域定理は契約側に残します。

古典とBWの正錐では、放射ベクトル `D = 2p` または `D = 2Σ`と
質量ポテンシャル `W` に対し、`L_D g = 2g`、`D♭ = (1/2)dW`、`g(D,D)=W`
の閉ホモセティ恒等式を形式化します。ただし正錐内では `W > 0` であり、
2Tの第一null制約 `q₁₁ = W/2 = 0` と両立しません。既存の曲がった
`sp(2, R)` 背景との接続は、不定符号liftと微分適合性が明示的に与えられた
場合だけ構成します。情報計量、Uhlmann位相、擬エントロピー虚部、内的時間の間に
無条件の等式は置いていません。

有限古典分布については、狭義正単体に加えて境界を含む
`ClosedProbabilitySimplex` を持ち、平方根埋め込みによるFisher距離の
`d_F ≤ π` と、`d_F = π` が台の非交差と同値であることを証明します。
全単射によるoutcome relabelはstrict/closedの双方で等長です。
非負な列確率kernel `FiniteStochasticMap` ではHellinger係数が減少せず、
Fisher距離が増加しないことを大域的に証明し、既存の
`FiniteMarkovMap` と互換接続します。可算分布では平方根積の総和可能性と
`0 ≤ C_H ≤ 1` を実証明し、全単射relabelの等長性を与えます。一方、
一般の無限確率kernelのデータ処理不等式は、収束条件を隠さない
`CountableDataProcessingContract` として分離しています。

## Closed strings and O(D,D)

`LeanPlayground.DoubleField` は任意の可換環と有限添字型に対する
`SplitSpace R D = (D → R) × (D → R)` と標準split pairingを定義し、
それを保存する群を `SplitOrthogonalGroup R D` として実装します。
実数版 `ODDReal` と整数格子版 `ODDIntegral` に対し、全座標swap、
任意の有限座標集合でのfactorized T双対、同時座標置換を具体元として持ち、
pairing保存、群作用、involutionを証明します。

既存の連続な `DoubledMetric` には座標自由な `DoubledIsometry` を加え、
doubled space、scalar fieldの反変pullback、strong section constraintへの
群作用を構成します。`DoubledGeneralizedMetric` は正定値対称形式と
`J = η⁻¹ H` のinvolutionを保持し、`g ∈ O(D,D)` による
`H'(x,y) = H(g⁻¹x,g⁻¹y)` の輸送と
`H'(gx,gy) = H(x,y)` を証明します。標準split sectionでは座標swapを
`DoubledIsometry` として実現し、physical liftとdual liftの交換、および
両sectionのstrong constraintを検証します。

`LeanPlayground.ClosedString` は正の `α'` と半径 `R` を持つ円背景、
整数モード `(n,w)`、`R ↦ α'/R` と `(n,w) ↦ (w,n)` を実装します。
規約 `p_L = n/R + wR/α'`、`p_R = n/R - wR/α'` の下で、左運動量の保存、
右運動量の符号反転、compact mass、level matching、円の一般化計量の
T双対共変性を証明します。この円形式は標準split metric上の
`DoubledGeneralizedMetric` としても具体構成し、座標swapによる輸送が
dual radius `α'/R` の形式に一致することを検証します。

右移動モードには、T双対で不変な正の外部長さ `ℓ` を用いた無次元の
非周期化位相 `Θℓ = ℓ p_R` も定義します。`p_R` の符号反転から
`Θℓ(C.dual,m.tDual) = -Θℓ(C,m)` が従い、巻き上げ
`exp(iΘℓ)` は複素共役へ移ります。実数位相としての `π` は `-π` へ
移りますが、両者のholonomyは同じ `-1` です。この向き付き `-π` は
非負のFisher距離には現れません。

観測層では双対を確率分布の全単射的relabelとして扱い、Fisher等長性と
半径に依存しない普遍的な `π` 上界を導きます。この上界は任意の異なる
半径の分布間距離が等しいという主張ではありません。有限box cutoffは
factorized swapだけに用い、一般の `O(D,D;ℤ)` は全可算Narain格子上の
relabelとして扱います。Bars系との接続は、独立な `Sp(2,ℝ)` 作用、
明示的admissible集合、単射埋め込み、制約面への写像、観測可換性を要求する
`BarsDFTStatisticalIntertwiner` に限定します。DFTのsection constraintと
Barsのpointwise null制約、または各体系の共形性を無条件には同一視しません。
このintertwinerは有限doubled経路にも持ち上げられます。選択した
`O(D,D)` 作用は埋め込み後の `Sp(2,ℝ)` 相対位相を保存する一方、2T経路反転と
二arm交換は符号を反転します。したがって、T奇な円位相を純粋な
symplectic intertwiningだけと同一視すると位相は零になる、という条件付き
no-goを証明します。非零位相は `O(D,D)` 作用と経路反転またはarm交換の
合成に対応する模型データを与えた場合には、両側の符号則は矛盾しません。
ここでの反転は既存TwoTime層の経路反転とCP的な向き反転であり、閉弦
worldsheet parityを実装したものではありません。

## Two-time physics

`LeanPlayground.TwoTime` は、Bars 型2時間物理の代数的コアを独立した
名前空間で形式化します。拡張位相空間、局所 `Sp(2, ℝ) ≃ SL(2, ℝ)`
作用、三つの二次制約、四次不変量、制約生成子の Poisson 関係、
署名 `(2, d)` の具体模型を含みます。さらに、制約付きゲージ軌道、
有限離散経路の中点則によるシンプレクティック作用、二経路の相対位相、
および向き付き切片対から分枝付き二固有値擬エントロピーへ移る条件付き
スペクトル橋を提供します。切片順序の反転は、共役整合的な対数枝の下で
擬エントロピー実部を保存し、虚部の符号を反転させます。二固有値玩具模型
では位相原点の虚部が零であり、実部が二項Shannonエントロピーになることも
証明します。

円T双対との擬エントロピー接続は条件付きです。円状態から向き付きBars pair
への写像、選択した `Sp(2,ℝ)` 元に対するラベル付きスペクトルのexactな
不変性、共役整合的な対数枝、および `Θℓ = Im S_pseudo` を明示的な
模型データとして要求した場合に限り、T双対で擬エントロピー全体が複素共役と
なり、実部が偶、虚部が奇になることを導きます。

曲がった背景では位相点を `V × V*` として扱い、閉ホモセティ
`(G,V,W,U)` から正規化生成子
`q₁₁=W/2`、`q₁₂=P(V)/2`、`q₂₂=(G⁻¹(P,P)+U)/2` を構成します。
その三つのPoisson関係とBars規格化版を証明しますが、位置依存計量に
有限線形 `Sp2R` 作用を導入しません。形式的次元族の `s=0` 評価は、
この局所Hamiltonゲージ代数にだけ接続されます。

`TwoTime.Clifford` は計量から普遍実Clifford代数を構成し、三制約を
`X⃥² = P⃥² = 0` および `{X⃥, P⃥} = 0` へ移します。半交換子で表した軌道
生成子は偶Clifford部分代数に属し、slashベクトルとの交換子が標準的な
`so(η)` 作用を（ここでの規格化に伴う係数2つきで）与え、`Sp(2, ℝ)` 不変で、
制約面では二乗零です。これは
Spin作用の代数的前段階であり、生成子自身がSpin群の元だとは主張しません。
また `X ∧ P` を普遍外積代数内に実装し、計量とは独立な拡張時空の向きを
導入します。内部二次元の `εⁱʲ` と署名 `(2, 4)` の六次元体積形式を区別し、
三つの軌道二形式のレビ・チビタ縮約を定義します。単一の分解可能二形式を
三回用いる縮約、および同じゲージ軌道から二つを取る縮約は零です。一方、
三制約をそれぞれ満たす三つの異なるゲージ軌道について、縮約が `+4` となる
署名 `(2, 4)` の具体例を証明しています。

署名 `(2, 4)` では、標準向き
`(time₀,time₁,space₀,space₁,space₂,space₃)` から実Clifford体積元を作り、
その二乗が `-1` であることを証明した上で、複素chirality
`Γ_* = i Γ₀Γ₁Γ₂Γ₃Γ₄Γ₅` を定義しています。`Γ_*² = 1`、任意のslashとの
反交換、任意のClifford二形式との可換性は、具体行列に依存しない定理です。
別の規約依存層では、Pauli行列の三重Kronecker積による8次元複素ガンマ行列を
与え、`(-,-,+,+,+,+)` の反交換関係、具体chiralityの二乗則、および普遍
Clifford代数の表現であることを検証しています。この表現を
`ℂ ⊗[ℝ] Cl(2,4)` へ複素線形に延長し、抽象chiralityの像が具体chiralityと
一致することも証明しています。

向き反転は偶部分の `Spin(2,4)` 元として仮定せず、奇Clifford次数を持つ
`Pin(2,4)` 元として記録します。`SpinorCPStructure` は、このPin作用と反線形な
charge conjugationの合成としてCPを実現し、向き付き切片対の反転が遷移状態の
CP変換になることを要求します。奇Pin元がSpin部分群に属さないこと、chirality
との関係、および縮約二固有値スペクトルが共役（ラベル交換まで）になることを
証明しています。具体的なparity行列やcharge-conjugation規約は模型データであり、
この抽象層では固定していません。

`SpinHolonomy` では、各二経路に選んだSpin群元の表現とシンプレクティック位相を
文字通り
`U_total = U_symplectic ⊗ U_spin`
として作用させます。Spin輸送は可逆で、Pin＋charge CPが経路反転後の全輸送と
intertwineすることを証明します。標準同型
`ℂ ⊗[ℂ] Spinor ≃ Spinor` で遷移をスピノル側へ戻し、既存の一つの
模型依存スペクトル写像から擬エントロピーを作ります。共役整合的な対数枝の下で
`S(CP·γ) = conj(S(γ))`、実部のCP偶性、虚部のCP奇性が成り立ちます。ここでの
「縮約」はこの標準同型であり、部分跡や行列固有値アルゴリズムを形式化したもの
ではありません。また、経路連結に関するSpinホロノミーの関手性も今後の層です。

`ConeGauge` の内部時間とは
`TwoTime.PseudoEntropyClockBridge` の明示的な適合条件を通してのみ
接続します。`Sp(2, ℝ)` のゲージパラメータや `Q₁₂` を擬エントロピー
の虚部と無条件に同一視するものではありません。また、単一の制約付き
`Sp(2, ℝ)` 軌道に完全に含まれる純ゲージ二経路では相対位相が零になる
no-go 定理を含み、非自明な位相には周辺位相空間または物理方向が必要です。

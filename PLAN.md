# Topology via Logic の Lean 4 形式化計画

Steven Vickers, *Topology via Logic* (Cambridge Tracts in Theoretical Computer Science 5,
Cambridge University Press, 1989) の内容を Lean 4 と Mathlib で形式化する。

この文書は設計の記録と、節ごとの詳しい進捗である。概要は [README.md](README.md)、作業上の規則は
[AGENTS.md](AGENTS.md) にある。

## 1. 可能性

- 第3〜9章はほぼ確実に形式化できる。
- 第10〜11章は重いが、書かれた証明に沿って進められる。
- 12.3節(Cohn の体スペクトル)は、本書の範囲(行列イデアルの quantale とそのスペクトル)に限れば
  形式化できる。素な行列イデアルが体への準同型から来るという Cohn の定理は対象外とする。

本書そのものの形式化は、簡単な検索では見つからなかった。関連する先行例:

- Lean: [ロケール論の基礎とロケール上の測度](https://leanprover-community.github.io/archive/stream/113488-general/topic/Formalization.20of.20caratheodory.20extension.20on.20Locales.html)
- Lean: [Scott の連続束](https://arxiv.org/pdf/2606.30782)(題名のみ確認)
- Agda: [構成的・可述的な領域理論](https://arxiv.org/pdf/2407.06956v5)

## 2. 底本

ユーザーから提供された `Topology via Logic.pdf` を用いる。`book/` に置く
(著作物なのでリポジトリには含めない)。

- 版: 第2刷以降(訂正済み)。定義12.2.4(quantale の素元)と定理12.2.7の誤りは訂正されている。
- 解像度: 400dpi
- テキスト層: あり
- ページ対応: PDF = 本のページ + 17

OCR は英文の検索には使えるが、数式には使えない(∈ が `e` や `g`、□ が `D` や `•`、
◇ が `O` になる)。数式は必ずページ画像で確認する。

## 3. 規模

番号付きの項目は約250(定義71、命題・定理・補題・系150、例28)、演習は79問。
OCR からの集計なので多少の誤差がある。

| 章 | 内容 | Mathlib の状況 | 難度 |
|---|---|---|---|
| 3 | 順序、フレーム | ほぼ既存。ビット列の例は新規 | 低 |
| 4 | 生成元と関係、被覆 | フレームの表示は見当たらず | 中 |
| 5 | システム、空間化、局所化 | `Locale`、点、随伴はあり | 低 |
| 6 | sublocale、和、積 | `Nucleus`、`Sublocale` はあり。テンソル積は見当たらず | 中 |
| 7–8 | 特殊化順序、Scott 位相、コンパクト性 | 位相側は豊富。Hofmann–Mislove、8.6.2は見当たらず | 中 |
| 9 | スペクトル代数的ロケール | `SpectralSpace`、Lawson 位相などはあり。9.3の双対性は見当たらず | 中〜高 |
| 10 | Scott 領域、SFP、領域方程式 | ほぼ新規 | 高 |
| 11 | 冪領域 | Vietoris 位相のみ | 高 |
| 12 | 環のスペクトル | `PrimeSpectrum`、quantale の基礎はあり | 中(12.3は高) |

「見当たらず」はキーワード検索の結果であり、存在しないことの確認ではない。

コード量の粗い見積もりは、第9章までで5〜8千行、本文全体で1〜1.6万行。

### 注意が必要な箇所

- **定理3.10.3**(ℝ の開集合による直観主義命題論理の完全性): 文献引用のみで証明がない。
- **定理4.3.6**(有限項の代数理論): 普遍代数の一般論は避け、半束・分配束・フレームに絞る。
- **10.7節**: 本文は概説で、実質は演習7〜16にある。bilimit を扱うならこの演習が必須。
- **補題12.3.3**: 本書は Cohn の本の補題を引用する。行・列の基本変形から直接示せた。

## 4. 設計方針

```lean
structure TopSystem where
  pt : Type u
  Opn : Type v
  [frame : Order.Frame Opn]
  sat : pt → FrameHom Opn Prop
```

1. **充足関係を `FrameHom Opn Prop` にする。** 本書5.6節にある同値な定式化で、Mathlib の
   点の定義(`Locale.PT`)とも一致する。有限の交わりと任意の結びの公理が自動的に付く。
2. **`Fr⟨G|R⟩` は自由フレームを nucleus で割って作る。** 普遍性を主な API とする。
   C-イデアル(定理4.4.2)は別の構成として与え、同型を示す。
3. **本書の定義は独自に置き、Mathlib の対応物との同値を示す。**
4. **古典論理を使う。** 圏論的な主張は、普遍性を直接示してから薄く包む。
5. **章・節ごとにファイルを分け、docstring に本の番号を付ける。** 本文の引き写しはしない。

## 5. 進め方

1. 基盤: 第5章、続いて4.4節、第6章
2. 最初の目標: Hofmann–Mislove の定理(8.2.5)
3. 第二の目標: 第9章の Stone 双対性(9.3.8)と quasicoprime の方法(9.3.9)。
   第10〜11章は 9.3.9 に依存する。
4. 拡張: 第11章の Smyth・Hoare 冪領域、第10章の関数空間、Plotkin 冪領域、bilimit の順。
   12.1〜12.2節は独立に進められる。

第3章は必要な分だけ Mathlib に対応付ける。演習は後で使うものに限る。

最初の作業範囲は、第5章と8.1〜8.2節とする。

## 6. ビルド

```sh
lake exe cache get   # 初回のみ(Mathlib のビルド済みファイルを取得)
lake build
```

Lean と Mathlib は v4.37.1 に固定している。

## 7. 進捗

| 節 | ファイル | 状態 |
|---|---|---|
| 4.4 | `TopologyViaLogic/Chapter4/Coverage.lean` | 定理4.4.2(C-イデアルのフレームとその普遍性)まで済 |
| 4.4 | `TopologyViaLogic/Chapter4/Presentation.lean` | 済。`Fr⟨G\|R⟩` は自由フレームの商として定義し、C-イデアルのフレームが対応する表示を持つことを示した。定義4.3.4 は `Fr⟨G\|R⟩` からの写像の全単射性で定義し、本書の普遍性による形との同値と、命題4.3.5(同型を除く一意性)も示した |
| 5.1–5.2 | `TopologyViaLogic/Chapter5/System.lean` | 定義はすべて済。例5.1.6 は `Space.lean` にある |
| 5.1–5.2 | `TopologyViaLogic/Chapter5/Examples.lean` | 例5.1.2〜5.1.5 と 5.2.2。プログラムは小さな言語とそのステップ実行で表した。例5.1.4・5.1.5 のフレームは3.7節の準基による表示で定義した |
| 5.3 | `TopologyViaLogic/Chapter5/Space.lean` | 済。定理5.3.2は非形式的な主張なので対象外 |
| 5.4 | `TopologyViaLogic/Chapter5/Locale.lean` | 済 |
| 3.7, 5.4 | `TopologyViaLogic/Chapter5/Kahn.lean` | 定義3.7.5と例5.4.4。任意の記号集合 `X` 上の Kahn 領域の点が、有限・無限の列であることを示した |
| 3.7 | `TopologyViaLogic/Chapter5/KahnPresentation.lean` | 済。準基 `sₙ = b` と本書の公理 (*)・(†) が Kahn 領域のフレームを表示することを、任意の記号集合について示した |
| 5.5 | `TopologyViaLogic/Chapter5/Sober.lean` | 済 |
| 6.1 | `TopologyViaLogic/Chapter6/Subsystem.lean` | 済。部分空間の位相は、本書の「finest」を「coarsest」と読み替えた(下記) |
| 6.2 | `TopologyViaLogic/Chapter6/Sublocale.lean` | 済。定理6.2.9の各表示は、それぞれ `Nucleus A` と比較した((ii) は命題6.2.2の形)。定理6.2.7 は本書の coverage による構成ではなく Mathlib の `Nucleus` の不動点のフレームで示したので、その構成のための補題6.2.7.1 は形式化していない |
| 6.3 | `TopologyViaLogic/Chapter6/Sum.lean` | 済。命題6.3.4は任意個の分解に一般化した。相補的な対は添字が `Bool` の場合 |
| 6.4 | `TopologyViaLogic/Chapter6/Product.lean` | 済。積空間 `X × Y` が `Spat` で得られることも示した |
| 6.4 | `TopologyViaLogic/Chapter6/GeneralProduct.lean` | 済。任意の族の積。本書の素描と違い、準基 `(i, a)` で表示した |
| 6.4 | `TopologyViaLogic/Chapter6/NonSpatialProduct.lean` | 済。空間的でない積の反例。本書は文献を引くだけなので、実数直線の有理数全体と無理数全体の積を使い、空でない Hausdorff 空間の互いに交わらない稠密部分空間について一般に示した |
| 6章 演習1・2 | `TopologyViaLogic/Chapter6/Assembly.lean` | 済。演習1の A′ は `Nucleus A` とし、系6.2.5 の C-イデアルのフレームについても同じ表示を示した。regular epi についての小さい活字の注意は扱わない |
| 6章 演習3・4 | `TopologyViaLogic/Chapter6/RegularOpens.lean` | 済。演習4 は記号が2つ以上の任意の集合について示した(記号が1つだと成り立たない)。第3章の演習4 のうち二重否定の部分を含む |
| 6章 演習5・6 | `TopologyViaLogic/Chapter6/OpenClosed.lean` | 済。演習6 は答えが一つに定まらない問いなので、核・合同・合同前順序・不動点・準同型像・関係の各記述について、主な演算をまとめた(すべての組み合わせではなく、C-イデアルでの記述は扱わない) |
| 6章 演習7・9・10 | `TopologyViaLogic/Chapter6/TensorIso.lean` | 済。演習7 の対称モノイダル圏についての注意は扱わない。演習9 は、各点が最小の開をもつ系の積が空間的であることから導いた |
| 6章 演習8 | `TopologyViaLogic/Chapter6/Plane.lean` | 済。第1章の「境界点を含まない集合」という説明を、ユークリッド距離で定式化した |
| 6章 演習11 | `TopologyViaLogic/Chapter6/Cantor.lean` | 済。空間的であることは、有限列を一つずつ伸ばす議論で示した。点の空間が積空間 `ℕ → Bool` であることも示した |
| 6章 演習12 | `TopologyViaLogic/Chapter6/Connected.lean` | 済。(i) は Mathlib の結果による。空の系も連結とする(本書の定義どおり) |
| 7.1 | `TopologyViaLogic/Chapter7/Specialization.lean` | 済。Mathlib の `⤳` とは向きが逆 |
| 7.2 | `TopologyViaLogic/Chapter7/Disjunction.lean` | 済。命題7.2.2の逆に対する2つの反例を含む |
| 7.3 | `TopologyViaLogic/Chapter7/Scott.lean` | 済。Mathlib の `Topology.scott` を使い、開集合が本書の定義と一致することを示した。演習5を含む |
| 8.1 | `TopologyViaLogic/Chapter8/ScottOpenFilter.lean` | 済 |
| 8.2 | `TopologyViaLogic/Chapter8/HofmannMislove.lean` | 済。定理8.2.6は連言・選言を集合の共通部分・和集合として定式化した。(i) の分配則は集合演算の分配則に帰着するため、独立した定理にはしていない |
| 8.3 | `TopologyViaLogic/Chapter8/Reals.lean` | 済。標準的な定理なので、本書のコンパクト性と Mathlib の `IsCompact` の一致を示し、証明は Mathlib のものを使った。定理8.3.6 には本書にない仮定 `x ≤ y` を加えた(下記) |
| 8.4 | `TopologyViaLogic/Chapter8/BitStreams.lean` | 済。任意の記号集合上の Kahn 領域で示した(命題8.4.2は有限集合に限る) |
| 8.5 | `TopologyViaLogic/Chapter8/CompactProduct.lean` | 済。定理8.5.8などは、空間でなく系について述べた。無限積の Tychonoff は対象外(本書でも引用のみ) |
| 8.6 | `TopologyViaLogic/Chapter8/FunctionSpace.lean` | 済。関数空間の点が連続写像であること(定理8.6.2)と、評価写像の連続性(命題8.6.3)。演習は未着手 |
| 9.1 | `TopologyViaLogic/Chapter9/Algebraic.lean` | 済。`Idl(P)` は Mathlib の `Order.Ideal`、compact 元は `IsCompactElement`(定義が本書と一致)を使った。命題9.1.6 の一般形(存在する有限の結び)は `TopologyViaLogic/Chapter10/ScottDomains.lean` の `isCompactElement_of_isLUB` |
| 9.2 | `TopologyViaLogic/Chapter9/Spectral.lean` | 済。定理9.2.2は3条件の同値として示した。空間については Mathlib の `SpectralSpace` との同値も示した。spectral locale と分配束の圏の双対性は `TopologyViaLogic/Chapter9/Categories.lean` にあり、射は compact open を保つ写像に限る |
| 9.3 | `TopologyViaLogic/Chapter9/Coprime.lean`、`TopologyViaLogic/Chapter9/StoneDuality.lean` | 済。定理9.3.8は対象の対応と射の全単射として述べ、圏同値は `TopologyViaLogic/Chapter9/Categories.lean` で示した。命題9.3.5は本書の「spectral」を「spectral algebraic」に直した(分解の存在に必要) |
| 9.4 | `TopologyViaLogic/Chapter9/Countability.lean`、`TopologyViaLogic/Chapter10/Countability.lean`、`TopologyViaLogic/Chapter11/Countability.lean` | 済。節末の注意(領域の構成が第2可算性を保つこと)は、第10章・第11章の各構成について、それぞれの章のファイルで示した。定理9.4.2も対象の対応と射の全単射として述べ、圏同値(Mathlib の `FinPartOrd` を使用)は `TopologyViaLogic/Chapter9/Categories.lean` で示した |
| 9.5 | `TopologyViaLogic/Chapter9/StoneSpace.lean`、`TopologyViaLogic/Chapter9/Categories.lean` | 済。定理9.5.4 は圏同値としても述べ、Mathlib の `Profinite` と `BoolAlg` の双対性も導いた。Booleanization は `Spec K` の点集合の部分ブール代数として構成し、普遍性を示した。Lawson 位相は Mathlib のものとの一致も示した。演習は未着手 |
| 10.2 | `TopologyViaLogic/Chapter10/Basic.lean`、`TopologyViaLogic/Chapter10/Lifting.lean` | 済。`Basic.lean` は章共通の道具(部分フレーム、随伴、点による表示の検証)。10.1節は非形式的な導入なので対象外 |
| 10.3 | `TopologyViaLogic/Chapter10/Products.lean` | 済 |
| 10.4 | `TopologyViaLogic/Chapter10/Sums.lean` | 済。普遍性は disjoint sum について示した。separated sum `(D + E)⊥` は disjoint sum の持ち上げとして定義した。coalesced sum は bottom の選択を引数に取る |
| 10.5 | `TopologyViaLogic/Chapter10/FunctionSpaces.lean`、`TopologyViaLogic/Chapter10/ScottDomains.lean` | 済。例10.5.2 は10.7節のファイルにある。積・持ち上げ・separated sum・coalesced sum・関数空間で閉じること(冪領域は第11章)と、空でない系どうしの disjoint sum は Scott domain にならないことも示した |
| 10.6 | `TopologyViaLogic/Chapter10/MubClosure.lean`、`TopologyViaLogic/Chapter10/StronglyAlgebraic.lean`、`TopologyViaLogic/Chapter10/IcdClosed.lean` | 済。定理10.6.7 は補題10.6.6 からではなく点の側(階段関数)で示し、命題10.6.3 の König の補題は昇鎖条件による帰納法に置き換えた。補題10.6.6、表示、coprime の記述は別に示した |
| 10.7 | `TopologyViaLogic/Chapter10/DomainEquations.lean`、`TopologyViaLogic/Chapter10/ReflectiveEmbedding.lean`、`TopologyViaLogic/Chapter10/InverseLimit.lean`、`TopologyViaLogic/Chapter10/Bilimit.lean`、`TopologyViaLogic/Chapter10/SFP.lean`、`TopologyViaLogic/Chapter10/RecursiveDomains.lean` | 済。`D ≅ [D → D]⊥` を含む領域方程式を bilimit で解き、解が始対象であることを示した。演習7〜10・12・15 は済み(演習15 は dcpo ではなく locale のクラスについて、関手の連続性は演習16 のように写像の有向な結びの保存として述べた)。演習11 は ΩD を dcpo とみなす後半、演習13 は filtered category への一般化を除く。演習16 は関数空間の連続性、演習6 は、Scott domain についての部分は済み、strongly algebraic locale についての部分は coalesced sum で閉じることだけが残っている(持ち上げ・積・disjoint sum・separated sum は済み)。演習3 は、Scott domain が strongly algebraic であること(`IsScottDomain.isStronglyAlgebraic`)として済み。演習14(dcpo の圏での bilimit)と演習1・2・4・5 は未着手 |
| 11.1 | `TopologyViaLogic/Chapter11/Orders.lean` | 済。有限集合の前順序と、そのイデアル完備化を扱う共通の補題も含む |
| 11.2 | `TopologyViaLogic/Chapter11/Smyth.lean` | 済。定理11.2.2、命題11.2.3、命題11.2.5 は ΩD が coherent であることだけを仮定する(命題11.2.5 では E に仮定は要らない)。命題11.2.4 の束演算は前順序集合での上限・下限として述べた |
| 11.3 | `TopologyViaLogic/Chapter11/Hoare.lean` | 済。命題11.3.3 は閉集合ではなく (ΩD)ᵒᵖ の分配則として、coprime を使って示した |
| 11.4 | `TopologyViaLogic/Chapter11/Plotkin.lean`、`TopologyViaLogic/Chapter11/PlotkinUnion.lean` | 済。定理11.4.3、命題11.4.6、命題11.4.8 は D が spectral なら成り立つ。定理11.4.4 の二段の帰納法は、点(Plotkin 集合)から coprime を選ぶ議論に置き換えた |
| 11.5 | `TopologyViaLogic/Chapter11/Lists.lean`、`TopologyViaLogic/Chapter11/ListDomain.lean`、`TopologyViaLogic/Chapter11/ListBilimit.lean`、`TopologyViaLogic/Chapter11/PlotkinHoare.lean` | 済。命題11.5.1 は領域方程式の任意の解について示し、解はリストの空間として具体的に構成した。`□a` を満たすのは、要素がすべて `a` を満たすnil で終わる有限リストだけであることも、任意の解について示した。それが bilimit 解かつ始対象であること、A が spectral algebraic(strongly algebraic)ならこの解もそうであることも示した。P_PH が spectral algebraic であることも示した。第11章の演習は未着手 |
| 12.1 | `TopologyViaLogic/Chapter12/Pierce.lean` | 済。中心冪等元と環の直積分解の対応(直積分解は、因子の同型を除いて復元される)、E(R) が Pierce スペクトルの clopen 全体と同型であることも示した |
| 12.2 | `TopologyViaLogic/Chapter12/Quantale.lean`、`TopologyViaLogic/Chapter12/Zariski.lean` | 済。quantale は Mathlib の `IsQuantale`、普遍フレームは合同関係による商。Mathlib の `PrimeSpectrum` と同相であることも示した。冒頭で触れられている Hochster の定理は対象外(本書でも引用のみ) |
| 12.3 | `TopologyViaLogic/Chapter12/MatrixIdeal.lean`、`TopologyViaLogic/Chapter12/FieldSpectrum.lean`、`TopologyViaLogic/Chapter12/SingularMatrices.lean` | 済。補題12.3.3 は Cohn の本に頼らず、行・列の基本変形から直接示した。体への準同型が素な行列イデアルを与えることも示したが、その逆(Cohn の定理)は本書でも引用のみなので対象外。第12章の演習は未着手 |

4.1〜4.3節は、4.4節で使う定義4.3.3と4.3.4をフレームに限って定式化した。一般の代数理論は扱わない。

第6章の演習13・14(系の圏の極限と余極限)は扱っていない。

本書の誤植と思われる箇所: 定義6.1.1 は部分空間の位相を「包含写像を連続にする finest な位相」とするが、
22ページの用語(finest は開集合が最も多い)に従えば「coarsest」が正しい。
命題9.3.5 は D を spectral locale とするが、compact open の coprime 分解が存在するには spectral algebraic が必要である。
定理8.3.6 は実数 x, y に条件を付けないが、x > y なら区間 [x, y] が空で最大値をとる点がないので、`x ≤ y` が必要である。

本文の第12章まで一通り済んだ。主に残っているもの:

- 各章の演習(第6章の演習1〜12、第7章の演習5、第10章の演習3と演習7〜13・15 の大部分を除く)
- 4.1〜4.3節の一般の代数理論

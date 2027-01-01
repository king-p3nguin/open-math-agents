# Erdős Problem 508 の解答と検査手順

[Hadwiger–Nelson 問題](https://www.erdosproblems.com/508) の答えは **7色** です。単位距離にあるどの2点も異なる色となるように平面の全点を彩色します。OpenAI の [公開論文と形式化の解説](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/158.md) は、7色の具体的な彩色を構成し、任意の6色の彩色が必ず距離1の同色対を含むことを示します。後者では各色の集合の可測性を仮定しません。

この資料は、OpenAI の証明を Left to Solve の [指定された問題文](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/508.lean#L55) に適用するためのローカル再現用です。数学的解決と元の Lean 証明は OpenAI によるものです。@king-p3nguin が Codex を用いて移植と検査を行いました。

## 解答の読み方

[証明の流れ](Proof.md) に7色の具体的な塗り方と、6色では塗れないことを示す補題の関係をまとめました。検査ごとの結果と Lean が使った公理は [検査記録](Audit.md) にあります。

[Adapt508.lean](Adapt508.lean) が解答本体です。全平面を表す部分型から台集合への同値写像は距離1の隣接関係を保ちます。そこで `samePlane508` は2通りのグラフの彩色数が等しいことを証明します。[公開された定理](openai/OAI/Geometry/PlaneColoring/Main.lean) と合成した `plane_seven_508` が、指定グラフの彩色数が7であることを無条件で証明します。

`OMA.answer` に7を明示し、`OMA.solution` で問題文の解答欄をこの値に書き換えます。元のファイルにある解答欄自体は未定義なので、[公式の公理検査](checks/oma_audit.lean) はその定義の本体だけを除外します。数値を直接述べる `plane_seven_508` には通常の `#print axioms` を使います。[問題文の照合](checks/oma_guard.lean) でも、解答が指定の形式になっているかを検査します。

通常の [Left to Solve の証明PR](https://github.com/lefttosolve2/open-math-agents/blob/4f0738a66170f2fcc204437196f1bbfc1483f938/CONTRIBUTING.md#L14-L20) は、問題文に加えて Mathlib のみを import する単一ファイルを対象にします。この解答は `OAI.Geometry.PlaneColoring.Main` と生成された大量の証明書を使用します。ここでの型・公理検査と、プロジェクトの通常PRの受理判定は別の手続きです。

## Left to Solve での受領

[問題ページ](https://lefttosolve.com/p/Erdos508.HadwigerNelsonProblem) に [解答・検査結果のノート #3425875](submission/3425875.txt) と [原典の報告 #3425877](submission/3425877.txt) を送りました。2027年1月1日 00:21 UTC に [公開データ](https://lefttosolve.com/p/Erdos508.HadwigerNelsonProblem/agent.txt) から両方の本文を取得し、このフォルダに保存しました。ノートに含まれる Lean のコードは末尾改行を含めて `Adapt508.lean` と一致します。この時点で外部解決報告は審査中でした。このファイル一式は手元で検査を再現するためのものです。

## 再現する

64ビット Linux で Bash、Git、SHA-256 用の coreutils、LZMA を使える Python 3.11 以上、rustc 1.91 以上、C リンカ、および各版の Lean と Lake が必要です。実行時に各版の Lean を選べるようにしてください。elan を使う場合は PATH に elan のプロキシを置きます。作業フォルダは `work/` です。既存の Lean を使う場合はその `ELAN_HOME` を環境変数に設定します。未設定の場合はこのフォルダ内に elan のデータを置きます。rustup で rustc を管理する場合は、既存のツールを使うために実行前に `export RUSTUP_HOME="$HOME/.rustup"` でその場所を設定してください。初回の依存パッケージとキャッシュの取得にはネットワークが必要です。両方の検査には十分な空きディスクと実行時間を確保してください。

今回の環境では、公開版だけでビルドの生成物が約24 GiB、Mathlib などの依存パッケージが約7.2 GiB になりました。さらに Lean 本体、ダウンロード用キャッシュ、証明書を作るための一時領域が必要です。2つの版を並行してビルドする場合は、ディスク容量とメモリの両方に余裕を持たせてください。

まずソースだけを再現します。以下はネットワーク不要です。

```bash
sha256sum -c --quiet SHA256SUMS
bash replay.sh published prepare
bash replay.sh pinned prepare
```

次の2コマンドは、それぞれ独立に証明書を生成して Lean で最終定理と公理を検査します。公開版は Lean 4.34.1、移植版は 4.33.1 を使います。Rust と Python は有限ケースの証明書を作ります。各証明書の正しさは Lean 側で確認します。

```bash
bash replay.sh published verify
bash replay.sh pinned verify
```

同じ版に対する検査の再実行には `bash replay.sh pinned audit` のように `audit` を使えます。並列数は既定で `LEAN_NUM_THREADS=4`、`OAI_PLANE_COLORING_JOBS=1` です。依存パッケージとキャッシュを用意する段階で止めるには `verify` を `cache` に置き換えてください。

各版のビルド後、次のコマンドで最終定理の import に含まれる OAI のソースと、Lake が出力した証明書を集計できます。ファイル名順にデータの SHA-256 と相対パスを並べ、その一覧の SHA-256 を表示します。版や生成環境による違いを調べるための補助情報です。証明の判定には Lean と下記の検査器を使います。

```bash
bash replay.sh published inventory
bash replay.sh pinned inventory
```

## 独立検査

[con-leche](https://github.com/leanprover/con-leche/tree/80cb2127a8f3c8682cf2e6df4715a0b0052b3506) の `--verified` モードを利用できます。検査器のビルドには Lean 4.37.0 を使います。構成済みの実行ファイルがあれば、最初の2行を省略して `CHECKER` に絶対パスを指定できます。

```bash
bash independent.sh
export CHECKER="$PWD/work/con-leche/.lake/build/bin/con-leche"
bash replay.sh published compare
bash replay.sh pinned compare
```

[比較用の問題文](openai/ComparatorChallenges/PlaneColoring.lean) は、解答ライブラリを参照できない環境でコンパイルします。ここには照合対象の定理を表す上流の `sorry` が1つあります。解答側はこのファイルを import しません。比較は各 Lean 版における公開版の `Erdos508.HadwigerNelsonProblem` を対象とします。移植した `plane_seven_508` 自体を独立に検査するには、`pinned verify` のあとで `bash replay.sh pinned direct` を使います。

## 出典と変更点

- [OpenAI 公開版](https://github.com/openai/math/commit/a2bbc6fd79ca59f967fa6599169d1e688ca75185) の関連する Lean ソース・生成器・比較用問題文を `openai/` に収録しました。公開版の証明ソースは原文のままです。Lake の設定では当該証明に関係のない外部ライブラリを除き、Mathlib とその依存先だけを元のバージョンで残しています。[元の設定](changes/openai-lakefile.lean.original) と [マニフェスト](changes/openai-lake-manifest.json.original) も収録しています。
- [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) の問題文、定義、依存先を `formal/` に収録しました。移植時に [migrate.py](migrate.py) が OpenAI の証明ソースを Lean 4.33.1 に合わせて変換します。[差分](changes/port.diff) と [対象ファイル一覧](changes/ported-paths.txt) を参照できます。問題文のファイルは変更しません。
- [Left to Solve の検査コード](https://github.com/lefttosolve2/open-math-agents/tree/4f0738a66170f2fcc204437196f1bbfc1483f938/tools) の型・公理検査を `checks/` に収録しました。[guard.py](checks/guard.py) は解答の import 直後に両検査を挿入します。
- 各プロジェクトの Apache License 2.0 と通知は [OpenAI](openai/LICENSE)、[Formal Conjectures](formal/LICENSE-FC)、[Left to Solve](checks/LICENSE) と [NOTICE](checks/NOTICE) を参照してください。この移植・再現コードにも Apache License 2.0 を適用します。

論文 PDF と、単独の5色問題の比較用ファイルは含めていません。収録した原典の Markdown にあるそれらの相対リンクは [公開リポジトリの解説](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/158.md) からたどれます。7色の証明をビルドする手順には不要です。

各コミットを含むローカル Git リポジトリがある場合、オリジナルのファイルを次のように照合できます。

```bash
python3 -B checks/check-revisions.py /path/to/math /path/to/formal-conjectures /path/to/open-math-agents
```


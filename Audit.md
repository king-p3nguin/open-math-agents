# Erdős 508 の検査記録

[解答](Adapt508.lean) の SHA-256 は `aaf38df6fa9bcb256bfc4419f06950ff53091efe9f45d77c950849aafb430bfa` です。[再現手順](README.md) と同じ入力一覧を使って、公開版と移植版を分けて検査しました。ネットワークは依存パッケージ等の取得時のみ使い、証明と証明書のビルド、照合はネットワークを分離した作業環境で行いました。

| 検査 | 結果 | 記録 |
| --- | --- | --- |
| OpenAI 公開版の Lean 4.34.1 | 数値7を含む最終定理、6色の不可能性など4件の公理検査に合格 | [Lean の出力](evidence/openai.log) |
| Formal Conjectures 指定版の Lean 4.33.1 | 問題と解答の型の照合、6件の公理検査に合格 | [Lean の出力](evidence/guard.log) |
| 4.34.1 で公開版の定理と独立の問題文を照合 | 279,979 件の宣言を検査し合格 | [検査器の出力](evidence/compare434.log) |
| 4.33.1 で公開版の定理と独立の問題文を照合 | 279,712 件の宣言を検査し合格 | [検査器の出力](evidence/compare433.log) |
| 4.33.1 で指定されたグラフの数値定理を直接検査 | 279,709 件の宣言を検査し合格 | [検査器の出力](evidence/direct433.log) |

検査器は [con-leche](https://github.com/leanprover/con-leche/commit/80cb2127a8f3c8682cf2e6df4715a0b0052b3506) の `--verified` モードです。各記録には検査結果に関係する行を抜粋しています。比較用の問題文はテスト対象のコードから隔離しています。

## 何を確認したか

- 公開版の [Erdos508.lean](openai/OAI/Geometry/PlaneColoring/Erdos508.lean) は `HadwigerNelsonProblem.answer` を7として定義しています。数値7への直接の代入を [AuditOpenAI.lean](checks/AuditOpenAI.lean) でも確認しました。
- 移植版は指定された [問題文](formal/FormalConjectures/ErdosProblems/508.lean) をそのまま使います。`plane_seven_508` はこのグラフで彩色数が7になることを直接示す定理です。Lean の公理検査で使うのは `propext`、`Classical.choice`、`Quot.sound` だけです。
- 指定の問題文は、解答欄を `sorry` で仮置きしています。このため [Audit508.lean](Audit508.lean) で `OMA.solution` を通常の `#print axioms` にかけた場合、問題文に由来する `sorryAx` まで列挙されます。解答の検査には公式の `#oma_guard value` と `#oma_axioms` を使い、その解答欄の本体だけを除外しました。数値定理の直接検査には除外を設けていません。

## 証明書とソース

公開版の最終ファイルを import した環境で、OAI のモジュールは1,085個でした。そのうち796個は Git に収録されているソースで合計4,922,283バイト、289個は自動生成された Lean ファイルで合計130,289バイトでした。さらに生成器の証明書は385個、合計4,773,285,524バイトです。両版で独立に生成した証明書と Lean ファイルは全674個で SHA-256 が一致しました。[一覧のハッシュと集計](evidence/certificate-counts.txt) も保存しています。

指定版の Mathlib 用に変更したファイルは、最終定理のビルドに使う [120ファイル](changes/ported-paths.txt) です。たとえば場合分けの補題名、測度の押し出し、確率測度の位相に関する API を合わせました。有限証明書の生成器は変更していません。ビルド時には両方の環境で Mathlib とその依存先の9リポジトリがすべて指定リビジョンに一致し、追跡ファイルに変更がないことも確かめました。原典との照合では、[確認用スクリプト](checks/check-revisions.py) で OpenAI の1,232ファイル、Formal Conjectures の290ファイル、Left to Solve の4ファイルの Git オブジェクトを確認しました。

Left to Solve の通常の証明PRは追加の OAI モジュールを import できません。検査は上記の複数ファイル環境で実施しました。

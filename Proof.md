# 平面の彩色数が7になる理由

距離がちょうど1の2点を違う色に塗ります。平面の全点を塗るのに必要な色の最小数は **7** です。以下は [OpenAI の証明](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/158.md) の読み方です。下界の詳細な証明はリンク先の各 Lean ファイルにあります。

## 7色で塗る

[三角格子](openai/OAI/Geometry/PlaneColoring/Metric.lean) の中心を整数 $a,b$ で番号付けします。

$$
c_{a,b}=\frac45\left(a+\frac b2,\frac{\sqrt3 b}2\right).
$$

正三角形の外接円の半径は $4/(5\sqrt3) < 7/15$ です。各点に、距離が $7/15$ 以下の中心を1つ選びます。[被覆の補題](openai/OAI/Geometry/PlaneColoring/Covering.lean) が選択を保証します。選んだ中心の [色](openai/OAI/Geometry/PlaneColoring/Lattice.lean) は $a+3b$ を7で割った余りとします。

- 同じ中心を選んだ2点の距離は最大でも $14/15 < 1$ です。
- 同色で異なる中心の番号の差を $(u,v)$ とします。$u\equiv -3v\pmod 7$ なので、$u^2+uv+v^2$ は7の正の倍数です。中心間の距離は少なくとも $4\sqrt7/5$ となります。したがって選んだ2点の距離は $4\sqrt7/5 - 14/15 > 1$ です。

どちらの場合も距離1の同色対は生じません。[Seven.lean](openai/OAI/Geometry/PlaneColoring/Seven.lean) の `properColoring_seven` がこの上界を与えます。

## 6色では塗れない

ここが新しい下界です。任意の彩色を出発点とするため、色ごとの集合の面積が定義できるとは仮定しません。

1. [任意の適正6彩色を確率分布に移す](openai/OAI/Geometry/PlaneColoring/Transfer/StationaryLabelField.lean) ために `Transfer.hasLaw_of_properColoring` を使います。対象は [6つの閉領域による被覆](openai/OAI/Geometry/PlaneColoring/RegularCover.lean) です。各領域は自分の内部の閉包に等しく、異なる領域の内部は交わらず、同じ領域の内部に距離1の対はありません。この被覆の [確率分布](openai/OAI/Geometry/PlaneColoring/StationaryLaw.lean) は、整数 $m,n$ に対する $(3m,3n)$ の平行移動で変わりません。
2. [特別な被覆を選ぶ](openai/OAI/Geometry/PlaneColoring/Cover/Shapes.lean) 補題 `Cover.exists_event` を適用します。境界では複数の領域が重なることがあります。点 $x$ を含む領域の色の集合が [パレット](openai/OAI/Geometry/PlaneColoring/LocalPalettes.lean) です。[局所制約](openai/OAI/Geometry/PlaneColoring/Cover/SixfoldExclusion.lean) によって、選んだ被覆では各点のパレットは高々5色になります。
3. [定常な分布が存在しないことを示す証明](openai/OAI/Geometry/PlaneColoring/StationaryLawObstruction.lean) の `Cover.not_hasLaw` は、パレットの制約と再帰性を使います。可能な配置を絞り、最後の一方の場合で曲率の制約に矛盾し、もう一方の場合では極限の境界がパレットの条件に矛盾します。有限の場合分けには生成した証明書を使い、[Lean 側の各検査器](openai/scripts/plane-coloring/README.md) がそれを証明に変換します。
4. 以上を [Main.lean](openai/OAI/Geometry/PlaneColoring/Main.lean) で組み合わせます。6色より少ない彩色も色番号をそのまま6色に埋め込めるため不可能です。

## Left to Solve の問題文につなぐ

公開版の定理は平面そのものを頂点集合とし、指定の問題文は平面の全体集合に属する点の部分型を使います。[Adapt508.lean](Adapt508.lean) の `samePlane508` は「全体集合の元である」という証明を取り除く写像がグラフ同型になることを示します。距離1ならば2点は相異なるので、ループを取り除く操作も隣接関係を変えません。これで `plane_seven_508` は指定グラフの彩色数を数値で証明できます。`OMA.solution` はこの結論を解答欄に適用します。

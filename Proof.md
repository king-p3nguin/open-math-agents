# Why the plane needs exactly seven colors

Two points at distance exactly one must receive different colors. To prove that the minimum number of colors is **seven**, we need both a seven-coloring and a proof that every six-coloring fails. This is a guide to [OpenAI’s proof](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/158.md). The linked Lean files give the detailed arguments.

## A seven-coloring

Index the centers of a [triangular lattice](openai/OAI/Geometry/PlaneColoring/Metric.lean) by integers $a,b$ and put

$$
c_{a,b}=\frac{4}{5}\left(a+\frac{b}{2},\frac{\sqrt{3}\,b}{2}\right).
$$

The lattice divides the plane into equilateral triangles with circumradius $4/(5\sqrt{3}) < 7/15$. For each point, choose any center within distance $7/15$. The [covering lemma](openai/OAI/Geometry/PlaneColoring/Covering.lean) guarantees that such a center exists. Give the point its center’s [color](openai/OAI/Geometry/PlaneColoring/Lattice.lean), the residue of $a+3b$ modulo 7.

Consider two points of the same color.

- **Same center.** Their distance is at most $14/15 < 1$ by the triangle inequality.
- **Different centers.** Let $(u,v)$ be the difference of the two index pairs. The color rule gives $u\equiv-3v\pmod{7}$, so $u^2+uv+v^2$ is a positive multiple of 7. The distance between the centers is therefore at least $4\sqrt{7}/5$. The two points are at least $4\sqrt{7}/5-14/15 > 1$ apart.

Neither case allows a monochromatic pair at distance one. The theorem `properColoring_seven` in [Seven.lean](openai/OAI/Geometry/PlaneColoring/Seven.lean) proves this upper bound.

## Why six colors cannot suffice

The lower bound starts with an arbitrary coloring. The color classes need not be measurable, so the proof cannot assume that they have well-defined areas.

1. **Pass from a coloring to a probability law on covers.** Suppose a proper six-coloring exists. The [transfer theorem](openai/OAI/Geometry/PlaneColoring/Transfer/StationaryLabelField.lean) `Transfer.hasLaw_of_properColoring` produces a [probability law](openai/OAI/Geometry/PlaneColoring/StationaryLaw.lean) on [covers by six closed regions](openai/OAI/Geometry/PlaneColoring/RegularCover.lean). Each region is the closure of its interior. Distinct regions have disjoint interiors, and no two points in the interior of a single region lie one unit apart. The law is invariant under every translation by $(3m,3n)$ with $m,n$ integers.
2. **Control the colors at boundaries.** Several regions may meet at a boundary point. The [palette](openai/OAI/Geometry/PlaneColoring/LocalPalettes.lean) of a point is the set of colors of the regions containing it. The [selection theorem](openai/OAI/Geometry/PlaneColoring/Cover/Shapes.lean) `Cover.exists_event` gives a cover with the properties needed for the argument. [Local constraints](openai/OAI/Geometry/PlaneColoring/Cover/SixfoldExclusion.lean) force every palette in this cover to have at most five colors.
3. **Rule out the stationary law.** The proof of [`Cover.not_hasLaw`](openai/OAI/Geometry/PlaneColoring/StationaryLawObstruction.lean) uses the palette constraints and recurrence to narrow the possible configurations to two cases. In one case the geometric skeleton violates a curvature bound. In the other, separated holes give a limiting boundary that violates the palette rules. For the finite case analyses, [Lean checkers](openai/scripts/plane-coloring/README.md) verify generated certificates.
4. **Conclude.** A proper six-coloring would give the law that the previous step rules out. Any coloring with fewer colors could also be viewed as a six-coloring by leaving some colors unused. [Main.lean](openai/OAI/Geometry/PlaneColoring/Main.lean) combines the lower and upper bounds.

## Matching the Left to Solve statement

OpenAI’s numerical theorem uses the plane itself as the vertex type. The pinned statement uses the subtype of points belonging to the universal set. In [Adapt508.lean](Adapt508.lean), `samePlane508` constructs a graph isomorphism by forgetting each point’s proof of membership. Its inverse adds that proof back. Points at distance one are distinct, so discarding loops preserves the adjacency relation.

The isomorphism preserves the chromatic number. The theorem `plane_seven_508` now gives the numerical answer for the specified graph, and `OMA.solution` applies that result to the answer placeholder.

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleChartFppfDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import Mathlib.CategoryTheory.Limits.Yoneda
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.FpqcLocalAtTarget

/-!
# The chart condition for a structural morphism descends along an fppf cover

Let `S` be a scheme contained in a big fppf site `B` and let `F` be a presheaf on the big fppf
site of `S`. The every-étale-chart condition of Stacks 03MJ for the structural morphism
`F ⟶ *` of `F` — that is, `AlgebraicGeometry.Space.HoldsOnEveryEtaleChart` applied to the unique
morphism to the terminal presheaf — can be checked after base change to a single object `T₀` of
the site whose structural morphism of schemes is flat, surjective and locally of finite
presentation, i.e. after an fppf covering of the base by one scheme. The property of morphisms
of schemes being tested has to be fpqc local on the target and inherited by the first factor of
a composite; étale locality on the source and target, the standing hypothesis of Stacks 03MJ, is
*not* needed.

## Main results

* `AlgebraicGeometry.Space.holdsOnEveryEtaleChart_yoneda_map_iff`: for a morphism of the site,
  the every-étale-chart condition of Stacks 03MJ is equivalent to the tested property of the
  underlying morphism of schemes.

## Implementation notes

Stacks 041S, that local finite type is fppf local on the base for morphisms of *algebraic
spaces*, quantified over all fppf coverings, is more general than the one-member,
structural-morphism, chart-level case proved here.

The hypotheses on the covering are stated for
`(BigFppfOver.toScheme B S hS).map (terminal.from T₀)`, the image under the forgetful functor of
the unique morphism of the site to its terminal object, rather than for the structural morphism
`B.inclusion.map T₀.hom` to `S`. The two agree up to the isomorphism
`AlgebraicGeometry.Space.toSchemeTerminalIso`, which identifies the underlying scheme of the
terminal object of the site with `S`; `AlgebraicGeometry.Space.toScheme_map_terminal_from` is
that comparison.

The fibre product of the base change is formed in the site, while the structural morphism is
`CategoryTheory.Limits.terminal.from` in the presheaf category; the two are compared through
`AlgebraicGeometry.Space.yonedaTerminalIso`.

No hypothesis that `F` is an algebraic space is needed: the base change happens inside the site
and the only facts used about charts are that `CategoryTheory.MorphismProperty.presheaf` is
stable under base change and that the identity of an object of the site is an étale chart of its
Yoneda presheaf.

## References

* [Stacks Project, Tag 03MJ](https://stacks.math.columbia.edu/tag/03MJ)
* [Stacks Project, Tag 041S](https://stacks.math.columbia.edu/tag/041S)
* [Stacks Project, Tag 02KX](https://stacks.math.columbia.edu/tag/02KX)
* [Stacks Project, Tag 01T8](https://stacks.math.columbia.edu/tag/01T8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The identity of an object of the big fppf site of `S` is an étale chart of its Yoneda
presheaf. -/
theorem presheaf_yoneda_map_id_etale (V : BigFppfOver B S hS) :
    (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map (𝟙 V)) := by
  refine (presheaf_yoneda_map_etale_iff B S hS (𝟙 V)).2 ?_
  rw [CategoryTheory.Functor.map_id]
  infer_instance

/-- For a morphism `k` of the big fppf site of `S` and a property `P` of morphisms of schemes
which is étale local on the source and target, the every-étale-chart condition of Stacks 03MJ
for `yoneda.map k` is equivalent to `P` for the underlying morphism of schemes. -/
theorem holdsOnEveryEtaleChart_yoneda_map_iff {P : MorphismProperty Scheme.{u}}
    (hP : IsEtaleLocalOnSourceAndTarget P) {V U : BigFppfOver B S hS} (k : V ⟶ U) :
    HoldsOnEveryEtaleChart B S hS P (yoneda.map k) ↔
      P ((BigFppfOver.toScheme B S hS).map k) := by
  refine ⟨fun h => ?_, holdsOnEveryEtaleChart_yoneda_map B S hS hP k⟩
  exact h V U (yoneda.map (𝟙 V)) (yoneda.map (𝟙 U)) k
    (presheaf_yoneda_map_id_etale B S hS V) (presheaf_yoneda_map_id_etale B S hS U) (by simp)

end AlgebraicGeometry.Space

end

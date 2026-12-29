/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/CurvePicardScheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.GroupoidSchemes.Subgroups.Defs
public import SchemeTheory.PicardSchemesOfCurves.HilbertFamilyPicardClass
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.PicardFunctor

/-!
# The Picard scheme of a curve, for a representable Picard functor

Let `X` be a smooth curve over a field `k` whose Picard functor `Pic_{X/k}` of
[Stacks, Tag 0B9L] is representable (for a smooth projective curve over a separably closed field
this is [Stacks, Tag 0B9Z]). This file names the representing object and proves two parts of
[Stacks, Tag 0BA0]:

* a `ℤ`-indexed family of open immersions into `Pic_{X/k}` with pairwise disjoint ranges
  covering it exhibits `Pic_{X/k}` as the coproduct of its members, each of which is also closed;
* a scheme `H` representing the degree-`d` Hilbert functor of `X` carries a canonical morphism
  `γ_d : H ⟶ Pic_{X/k}`, the morphism that Yoneda assigns to the class of `𝒪(D)` for the
  universal family `D` on `X ×_k H` (an effective Cartier divisor by [Stacks, Tag 0B9D], see
  `DCAG.Hilbert.HilbertFamily.picardClass`).

## Main definitions

* `DCAG.PicardFunctor.picardSchemeOver` and `DCAG.PicardFunctor.picardScheme`: the object of
  the site representing the Picard functor, and its underlying scheme.

## References

* [Stacks Project, Tag 0BA0](https://stacks.math.columbia.edu/tag/0BA0)
* [Stacks Project, Tag 0B9D](https://stacks.math.columbia.edu/tag/0B9D)
* [Stacks Project, Tag 0B9L](https://stacks.math.columbia.edu/tag/0B9L)
* [Stacks Project, Tag 0B9Z](https://stacks.math.columbia.edu/tag/0B9Z)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace DCAG.PicardFunctor

variable {k : Type u} [Field k] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of k))) (f : B.obj hX ⟶ B.obj hk)

section Representable

variable [(picardFunctor B hX hk f).IsRepresentable]

/-- **`Pic_{X/S}`, the Picard scheme**: the scheme of the site representing the Picard functor,
when it is representable ([Stacks, Tag 0B9Z]). -/
abbrev picardSchemeOver : BigFppfOver B (Spec (.of k)) hk := (picardFunctor B hX hk f).reprX

/-- The underlying scheme of `Pic_{X/S}`. -/
abbrev picardScheme : Scheme.{u} := B.inclusion.obj (picardSchemeOver B hX hk f).left

/-- The identification of the morphisms into the Picard scheme with the values of the Picard
functor, `Hom_S(T, Pic_{X/S}) ≃ Pic_{X/S}(T)`. -/
abbrev picardHomEquiv {T : BigFppfOver B (Spec (.of k)) hk} :
    (T ⟶ picardSchemeOver B hX hk f) ≃ (picardFunctor B hX hk f).obj (op T) :=
  (picardFunctor B hX hk f).representableBy.homEquiv

end Representable

/-! ### Clause (4): the morphism `γ_d : Hilb^d_{X/k} ⟶ Pic_{X/k}` -/

section Gamma

variable [(picardFunctor B hX hk f).IsRepresentable]
  [SmoothOfRelativeDimension 1 (B.inclusion.map f)]

/-- A morphism of test schemes of the big fppf site, read as a morphism of schemes over the
base. -/
abbrev testMap {T U : BigFppfOver B (Spec (.of k)) hk} (t : T ⟶ U) :
    (Over.mk (B.inclusion.map T.hom) : Over (B.inclusion.obj (B.obj hk))) ⟶
      Over.mk (B.inclusion.map U.hom) :=
  Over.homMk (B.inclusion.map t.left) (by
    simp only [Over.mk_hom, ← Functor.map_comp, Over.w])

end Gamma

end DCAG.PicardFunctor

end

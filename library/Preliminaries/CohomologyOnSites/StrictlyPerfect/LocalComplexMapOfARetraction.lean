/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/LocalComplexMapOfARetraction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.IteratedSlice
public import Preliminaries.CohomologyOnSites.BoundedLocalApproximationsGeneral
public import Preliminaries.CohomologyOnSites.PseudoCoherent.DistinguishedTriangles
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Homotopy
public import Preliminaries.CohomologyOnSites.PseudoCoherent.Representatives
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.LocalNullHomotopyOfDerivedZeroGeneral
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.LocalRepresentationOfADerivedMap
import Preliminaries.Tags.StacksAttribute

/-!
# Both parts of Stacks 08FR applied to one map

Let `(C, O)` be a ringed site, `U` an object of `C`, and let `ℰ`, `𝒦`, `ℳ` be complexes of
`O|_U`-modules with `ℰ` strictly perfect. Suppose `κ : 𝒦 ⟶ ℳ` is a map of complexes which,
in `D(O|_U)`, admits a *section* `t : ℳ ⟶ 𝒦` — that is `t ≫ κ = 𝟙`. Then for any map of
complexes `i : ℰ ⟶ ℳ` there is a covering sieve of `U` along each of whose arrows the
composite `t ∘ i` is given by a map of complexes `σ` with `σ ≫ κ` homotopic to `i`.

This is the two-step manoeuvre of the source's proof of the first assertion of Stacks 0FPV:
"we don't know that the diagram commutes, but we do know it commutes after composing with the
map `K → M`. By Lemma 08FR, after replacing `X` by the members of a covering, we may assume
that `s ∘ i` is given by a map of complexes `σ : ℰ ⟶ 𝒦`. By the same lemma we may assume the
composition of `σ` with the inclusion `𝒦 ⊂ ℳ` is homotopic to" `i`.

## Main results

* `AlgebraicGeometry.RingedSite.exists_coveringSieve_homotopy_zero_of_derived_zero_overMap`:
  Stacks 08FR (2) with the restriction along an arrow of the covering sieve written as
  `SheafOfModules.overMap` rather than as restriction to an iterated slice.

## Implementation notes

The two parts of Stacks 08FR are stated against different presentations of "restrict along
`g : V ⟶ U`". Part (1),
`AlgebraicGeometry.RingedSite.exists_coveringSieve_complexMap`, uses
`SheafOfModules.overMap O g`, landing in modules on the slice `C/V`; part (2),
`AlgebraicGeometry.RingedSite.exists_coveringSieve_homotopy_zero_of_derived_zero_general`, uses
`SheafOfModules.overFunctor (O|_U) (Over.mk g)`, landing on the iterated slice
`(C/U)/(V → U)`. The first statement here moves part (2) to the `overMap` presentation along
`DCAG.SheafOfModules.sliceBackwardComplexIso`, exactly as the proof of Stacks 08FV part (1)
does for Stacks 08FQ. Neither part had a call site before this file.

What makes the second application of 08FR possible is the computation
`Q(σ ≫ κ) = Q(i)`: part (1) produces `σ` with `Q(σ) = Q(i) ≫ t`, and `t ≫ Q(κ) = 𝟙`, so the
two composites agree in the derived category and their difference is killed by `Q`. The
identity is read through `CategoryTheory.Functor.mapDerivedCategoryFactors`, whose naturality
is what transports it across the restriction to the slice.

The two coverings are combined by transitivity of the topology. The sieve the statement
produces is the sieve of arrows along which the conclusion holds; it is downward closed because
restricting `σ` and the homotopy once more is again such a datum, which is
`AlgebraicGeometry.RingedSite.exists_lift_homotopy_of_natIso_comp` at the comparison
`DCAG.SheafOfModules.overMapCompIso`, which compares a composite restriction with the
restriction along the composite. That lemma, in
`StacksFrontier.CategoryTheory.Sites.Cohomology.PseudoCoherent.LiftHomotopyTransport`, is the form
of the file-private `exists_lift_homotopy_of_natIso` of
`Preliminaries.CohomologyOnSites.PseudoCoherent.DistinguishedTriangles` taking the
lift already over the composite; the lift of a restriction is pushed to the composite here by
`CategoryTheory.Functor.mapHomotopy`, rather than restating anything.

## References

* [Stacks Project, Tag 08FR](https://stacks.math.columbia.edu/tag/08FR)
* [Stacks Project, Tag 0FPV](https://stacks.math.columbia.edu/tag/0FPV)
* [Stacks Project, Tag 0FPD](https://stacks.math.columbia.edu/tag/0FPD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u w d

namespace AlgebraicGeometry.RingedSite

section Transport

/-- Transport of a null-homotopy along an isomorphism `P ⋙ Q ≅ T` of functors: if `P α` is
null-homotopic then so is `T α`. The companion of
`AlgebraicGeometry.RingedSite.exists_lift_homotopy_of_natIso_comp`, which transports a lift up
to homotopy. -/
private def homotopyZeroOfNatIso {A₁ A₂ A₃ : Type*}
    [Category A₁] [Category A₂] [Category A₃]
    [Preadditive A₁] [Preadditive A₂] [Preadditive A₃]
    (P : A₁ ⥤ A₂) (Q : A₂ ⥤ A₃) (T : A₁ ⥤ A₃) [P.Additive] [Q.Additive] [T.Additive]
    (ε : P.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        Q.mapHomologicalComplex (ComplexShape.up ℤ) ≅
      T.mapHomologicalComplex (ComplexShape.up ℤ))
    {E F : CochainComplex A₁ ℤ} (α : E ⟶ F)
    (hα : Homotopy ((P.mapHomologicalComplex (ComplexShape.up ℤ)).map α) 0) :
    Homotopy ((T.mapHomologicalComplex (ComplexShape.up ℤ)).map α) 0 := by
  have h := ((Q.mapHomotopy hα).compLeft (ε.inv.app E)).compRight (ε.hom.app F)
  have hnat := NatIso.naturality_1 ε α
  dsimp only [Functor.comp_map] at hnat
  simpa only [Functor.map_zero, zero_comp, comp_zero, Category.assoc, hnat] using h

end Transport

variable (X : RingedSite.{u, u, w}) (U : X.C)
variable [∀ W : X.C, HasSheafify (X.J.over W) AddCommGrpCat.{w}]
variable [∀ W : X.C, (X.J.over W).WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasDerivedCategory.{d}
    (SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U))]

/-- **Stacks 08FR (2), with the restriction to the slice over an arrow `V ⟶ U` of the covering
sieve expressed by `SheafOfModules.overMap`** rather than by restriction to an iterated slice.

This is the same statement as
`AlgebraicGeometry.RingedSite.exists_coveringSieve_homotopy_zero_of_derived_zero_general`, in
the presentation of the restriction that Stacks 08FR (1) and pseudo-coherence use. The general
form of 08FR (2) is the one read here, the module sections living in the ring universe `w`. -/
@[stacks 08FR "local_null_homotopy, along an arrow of the site"]
theorem exists_coveringSieve_homotopy_zero_of_derived_zero_overMap
    {E F : CochainComplex
      (SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U)) ℤ}
    (hE : IsStrictlyPerfect ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U) E) (α : E ⟶ F)
    (hα : DerivedCategory.Q.map α = 0) :
    ∃ S : Sieve U, S ∈ X.J U ∧ ∀ ⦃V : X.C⦄ (g : V ⟶ U), S g →
      Nonempty (Homotopy (((SheafOfModules.overMap.{w}
        (DCAG.SheafOfModules.Tensor.ringSheaf X.O) g).mapHomologicalComplex
          (ComplexShape.up ℤ)).map α) 0) := by
  obtain ⟨S, hS, hnull⟩ :=
    exists_coveringSieve_homotopy_zero_of_derived_zero_general X U hE α hα
  refine ⟨S, hS, fun V g hg => ?_⟩
  obtain ⟨h⟩ := hnull g hg
  exact ⟨homotopyZeroOfNatIso
    (SheafOfModules.overFunctor.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U)
      (Over.mk g))
    (DCAG.SheafOfModules.sliceBackward (DCAG.SheafOfModules.Tensor.ringSheaf X.O) g)
    (SheafOfModules.overMap.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) g)
    (DCAG.SheafOfModules.sliceBackwardComplexIso (DCAG.SheafOfModules.Tensor.ringSheaf X.O) g)
    α h⟩

end AlgebraicGeometry.RingedSite

end

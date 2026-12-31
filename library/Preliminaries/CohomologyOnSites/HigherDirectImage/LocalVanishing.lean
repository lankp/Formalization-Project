/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/LocallyQuasiCompact/
HigherDirectImageLocalVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Cohomology
public import Preliminaries.CohomologyOnSites.HigherDirectImage.AbelianHigherDirectImageSheafification

/-!
# Vanishing of higher direct images

Let `u` be a continuous functor of sites, which defines a direct image `f_*` of sheaves. The sheaf
`R^p f_* F` is associated to the presheaf `V ↦ H^p(u V, F)`. So it vanishes if every class in
`H^p(u V, F)` vanishes on a covering of `V`.

## Main results

* `DCAG.Cohomology.SheafifiedHigherDirectImage.isZero_presheafToSheaf_of_locallyZero`: the sheaf
  associated to a presheaf of abelian groups with locally zero sections is zero.
* `DCAG.Cohomology.SheafifiedHigherDirectImage.isZero_rightDerived_pushforward_of_locallyZero`: the
  vanishing of `R^p f_* F`.

## References

* [Stacks Project, Tag 072W](https://stacks.math.columbia.edu/tag/072W)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.Cohomology.SheafifiedHigherDirectImage

universe t v₁ u₁ v₂ u₂

section LocallyZero

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{t}] [J.HasSheafCompose (forget AddCommGrpCat.{t})]

/-- If every section of a presheaf of abelian groups vanishes on a covering, then the associated
sheaf is zero. -/
theorem isZero_presheafToSheaf_of_locallyZero (P : Cᵒᵖ ⥤ AddCommGrpCat.{t})
    (h : ∀ (U : C) (x : ToType (P.obj (op U))),
      Presheaf.equalizerSieve (F := P) (X := op U) x 0 ∈ J U) :
    IsZero ((presheafToSheaf J AddCommGrpCat.{t}).obj P) := by
  have key (T : Sheaf J AddCommGrpCat.{t}) (φ : P ⟶ T.obj) : φ = 0 := by
    ext U x
    refine T.isSeparated _ _ (h U.unop x) _ _ fun V g hg ↦ ?_
    have hg' : P.map g.op x = P.map g.op (0 : ToType (P.obj U)) := hg
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, hg']
    simp
  refine (IsZero.iff_id_eq_zero _).mpr ?_
  refine ((sheafificationAdjunction J AddCommGrpCat.{t}).homEquiv P _).injective ?_
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  simpa using key _ (toSheafify J P)

end LocallyZero

section Pushforward

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology D} {K : GrothendieckTopology C}
  (A : Type*) [Category* A] [Abelian A] [HasSheafify J A] [HasSheafify K A]
  (u : D ⥤ C) [u.IsContinuous J K] [EnoughInjectives (Sheaf K A)]

/-- If the sheaf associated to `V ↦ H^p(u V, F)` is zero, then `R^p f_* F = 0`. -/
theorem isZero_rightDerived_pushforward_of_isZero_sheafify (p : ℕ) (F : Sheaf K A)
    (h : IsZero ((presheafToSheaf J A).obj
      (((pushforwardCohomologyPresheaf (K := K) A u).rightDerived p).obj F))) :
    IsZero (((u.sheafPushforwardContinuous A J K).rightDerived p).obj F) :=
  IsZero.of_iso h ((rightDerivedPushforwardIso A u p).app F)

end Pushforward

section PushforwardSections

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology D} {K : GrothendieckTopology C}
  (u : D ⥤ C) [u.IsContinuous J K]
  [HasSheafify J AddCommGrpCat.{t}] [HasSheafify K AddCommGrpCat.{t}]
  [J.HasSheafCompose (forget AddCommGrpCat.{t})]
  [EnoughInjectives (Sheaf K AddCommGrpCat.{t})]

/-- If every class in `H^p(u V, F)` vanishes on a covering of `V`, for every object `V`, then
`R^p f_* F = 0`. -/
theorem isZero_rightDerived_pushforward_of_locallyZero (p : ℕ)
    (F : Sheaf K AddCommGrpCat.{t})
    (h : ∀ (V : D) (ξ : ToType ((((pushforwardCohomologyPresheaf (K := K)
        AddCommGrpCat.{t} u).rightDerived p).obj F).obj (op V))),
      Presheaf.equalizerSieve (X := op V) ξ 0 ∈ J V) :
    IsZero (((u.sheafPushforwardContinuous AddCommGrpCat.{t} J K).rightDerived p).obj F) :=
  isZero_rightDerived_pushforward_of_isZero_sheafify AddCommGrpCat.{t} u p F
    (isZero_presheafToSheaf_of_locallyZero J _ h)

end PushforwardSections

end DCAG.Cohomology.SheafifiedHigherDirectImage

end

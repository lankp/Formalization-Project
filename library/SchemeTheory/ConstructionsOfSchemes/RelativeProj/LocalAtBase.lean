/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProj/LocalAtBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import SchemeTheory.Divisors.RelativeProjGluing

/-!
# Properties of a relative `Proj` that are local on the base

The part over an affine open `U` of the scheme glued from a `DCAG.RelativeProj.Data` is the
chart `Proj (𝒜 U)`.  So a property that is Zariski-local on the target holds for the morphism to the
base if and only if it holds for all charts.

## Main definitions

* `DCAG.RelativeProj.Data.chartIso`: the isomorphism of the chart over `U` with the inverse image of
  `U`.

## Main results

* `DCAG.RelativeProj.Data.prop_toBase_iff`: the criterion for local properties.
* `DCAG.RelativeProj.Data.isProper_toBase`: the morphism to the base is proper if the graded rings
  are of finite type over their degree-zero parts and these are the functions on the affine opens.

## References

* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 02TX](https://stacks.math.columbia.edu/tag/02TX)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace DCAG.RelativeProj

variable {S : Scheme.{u}} {A σ : S.affineOpens → Type u} [∀ U, CommRing (A U)]
  [∀ U, SetLike (σ U) (A U)] [∀ U, AddSubgroupClass (σ U) (A U)]
  (𝒜 : ∀ U, ℕ → σ U) [∀ U, GradedRing (𝒜 U)]

/-- If the map from the functions on `U` to the degree-zero part is an isomorphism, a property of
morphisms holds for the chart over `U` if and only if it holds for `Proj.toSpecZero (𝒜 U)`. -/
theorem prop_chartToOpen_iff (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    (U : S.affineOpens) (b : Γ(S, U.1) ⟶ CommRingCat.of (𝒜 U 0)) [IsIso b] :
    P (chartToOpen 𝒜 U b) ↔ P (Proj.toSpecZero (𝒜 U)) := by
  have : IsIso (Spec.map b ≫ (isAffineOpen U).isoSpec.inv) := inferInstance
  exact P.cancel_right_of_respectsIso (Proj.toSpecZero (𝒜 U))
    (Spec.map b ≫ (isAffineOpen U).isoSpec.inv)

namespace Data

variable {𝒜} (d : Data 𝒜)

/-- The isomorphism of the chart over `U` with the inverse image of `U`. -/
def chartIso (U : S.affineOpens) :
    Proj (𝒜 U) ≅ (d.toBase ⁻¹ᵁ (U : S.Opens)).toScheme :=
  (d.isPullback_chartι U).isoIsPullback _ _
    (isPullback_morphismRestrict d.toBase (U : S.Opens))

/-- The isomorphism `chartIso` is one over `U`. -/
@[reassoc (attr := simp)]
theorem chartIso_hom_morphismRestrict (U : S.affineOpens) :
    (d.chartIso U).hom ≫ d.toBase ∣_ (U : S.Opens) = chartToOpen 𝒜 U (d.base U) :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

/-- The morphism from the chart to `U` is isomorphic to the restriction over `U` of the morphism to
the base. -/
def chartArrowIso (U : S.affineOpens) :
    CategoryTheory.Arrow.mk (chartToOpen 𝒜 U (d.base U)) ≅
      CategoryTheory.Arrow.mk (d.toBase ∣_ (U : S.Opens)) :=
  CategoryTheory.Arrow.isoMk (d.chartIso U) (Iso.refl _) (by simp)

/-- A property of morphisms holds for the restriction over `U` of the morphism to the base if and
only if it holds for the chart over `U`. -/
theorem prop_morphismRestrict_iff (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    (U : S.affineOpens) :
    P (d.toBase ∣_ (U : S.Opens)) ↔ P (chartToOpen 𝒜 U (d.base U)) :=
  (P.arrow_mk_iso_iff (d.chartArrowIso U)).symm

/-- A property that is Zariski-local on the target holds for the morphism to the base if and only if
it holds for every chart. -/
theorem prop_toBase_iff (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P] :
    P d.toBase ↔ ∀ U : S.affineOpens, P (chartToOpen 𝒜 U (d.base U)) := by
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := P)
    (fun U : S.affineOpens ↦ (U : S.Opens)) (iSup_affineOpens_eq_top S)]
  exact forall_congr' fun U ↦ d.prop_morphismRestrict_iff P U

/-- A property that is Zariski-local on the target holds for the morphism to the base if it holds
for every chart. -/
theorem prop_toBase (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    (h : ∀ U : S.affineOpens, P (chartToOpen 𝒜 U (d.base U))) : P d.toBase :=
  (d.prop_toBase_iff P).mpr h

/-- A property that is Zariski-local on the target holds for the morphism to the base if it holds
for every `Proj.toSpecZero (𝒜 U)` and the degree-zero parts are the functions on the affine opens.
-/
theorem prop_toBase_of_toSpecZero (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    (hb : ∀ U : S.affineOpens, IsIso (d.base U))
    (h : ∀ U : S.affineOpens, P (Proj.toSpecZero (𝒜 U))) : P d.toBase :=
  d.prop_toBase P fun U ↦
    have := hb U
    (prop_chartToOpen_iff 𝒜 P U (d.base U)).mpr (h U)

/-- The morphism to the base is proper if every graded ring is an algebra of finite type over its
degree-zero part and the degree-zero parts are the functions on the affine opens. -/
theorem isProper_toBase (hb : ∀ U : S.affineOpens, IsIso (d.base U))
    (hft : ∀ U : S.affineOpens, Algebra.FiniteType (𝒜 U 0) (A U)) : IsProper d.toBase :=
  d.prop_toBase_of_toSpecZero @IsProper hb fun U ↦
    have := hft U
    inferInstance

/-- A property that is Zariski-local on the target and stable under composition holds for the
morphism to the base if it holds for every `Proj.toSpecZero (𝒜 U)` and for the spectra of the maps
from the functions on `U` to the degree-zero parts. -/
theorem prop_toBase_of_comp (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    [P.IsStableUnderComposition]
    (h : ∀ U : S.affineOpens, P (Proj.toSpecZero (𝒜 U)))
    (hb : ∀ U : S.affineOpens, P (Spec.map (d.base U))) : P d.toBase :=
  d.prop_toBase P fun U ↦
    P.comp_mem _ _ (h U)
      ((P.cancel_right_of_respectsIso (Spec.map (d.base U))
        (isAffineOpen U).isoSpec.inv).mpr (hb U))

end Data

end DCAG.RelativeProj

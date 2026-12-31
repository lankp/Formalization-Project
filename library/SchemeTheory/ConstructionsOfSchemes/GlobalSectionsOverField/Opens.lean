/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GlobalSectionsOverField/Opens.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.Descent.ZariskiHomAmalgamation
public import SchemeTheory.MorphismsOfSchemes.ExternalTensorPullback.ComparisonSections
public import Mathlib.LinearAlgebra.Dimension.Finite
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.OverFieldProper
public import SchemeTheory.Varieties.NumericalIntersections.AsymptoticRiemannRoch

/-!
# Sections over an open as a vector space over the base field

Let `X` be a scheme over a field `k` and `F` a module on `X`. The sections of `F` over an open of
`X` are a vector space over `k`, and the restrictions are linear.

## Main definitions

* `AlgebraicGeometry.sectionsOverField`: the vector space of sections over an open.
* `AlgebraicGeometry.sectionsOverFieldRestrict`: the restriction as a linear map.

## Main results

* `AlgebraicGeometry.eq_zero_of_sectionsOverFieldRestrict_eq_zero`: a global section is `0` if its
  restrictions to the members of an open covering are.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.ExternalTensorPullback

universe u

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (F : X.Modules)

/-- The homomorphism `k ⟶ Γ(X, U)`. -/
abbrev sectionsScalars (U : X.Opens) : CommRingCat.of k ⟶ Γ(X, U) :=
  (Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U le_top

/-- The vector space over `k` of sections of `F` over `U`. -/
def sectionsOverField (U : X.Opens) : ModuleCat.{u} k :=
  (ModuleCat.restrictScalars
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U le_top).hom).obj
    ((SheafOfModules.evaluation X.ringCatSheaf (op U)).obj F)

/-- For opens `V ⊆ U` the homomorphism `k ⟶ Γ(X, V)` is the composite of `k ⟶ Γ(X, U)` with the
restriction. -/
theorem sectionsScalars_restrict {U V : X.Opens} (hVU : V ≤ U) (c : k) :
    X.presheaf.map (homOfLE hVU).op (sectionsScalars k f U c) = sectionsScalars k f V c := by
  have h2 : f.appLE ⊤ U le_top ≫ X.presheaf.map (homOfLE hVU).op = f.appLE ⊤ V le_top :=
    Scheme.Hom.appLE_map f le_top (homOfLE hVU).op
  have key : sectionsScalars k f U ≫ X.presheaf.map (homOfLE hVU).op = sectionsScalars k f V := by
    rw [sectionsScalars, Category.assoc, h2]
  exact (ConcreteCategory.comp_apply (sectionsScalars k f U)
    (X.presheaf.map (homOfLE hVU).op) c).symm.trans (ConcreteCategory.congr_hom key c)

/-- The restriction of sections as a `k`-linear map. -/
def sectionsOverFieldRestrict {U V : X.Opens} (hVU : V ≤ U) :
    ↑(sectionsOverField k f F U) →ₗ[k] ↑(sectionsOverField k f F V) where
  toFun s := F.presheaf.map (homOfLE hVU).op s
  map_add' s s' := map_add _ s s'
  map_smul' c s :=
    (Scheme.Modules.map_smul (M := F) (homOfLE hVU) (sectionsScalars k f U c) s).trans
      (congrArg (fun r ↦ r • F.presheaf.map (homOfLE hVU).op s)
        (sectionsScalars_restrict k f hVU c))

/-- The linear map sends a section to its restriction. -/
@[simp] theorem sectionsOverFieldRestrict_apply {U V : X.Opens} (hVU : V ≤ U)
    (s : ↑(sectionsOverField k f F U)) :
    sectionsOverFieldRestrict k f F hVU s = F.presheaf.map (homOfLE hVU).op s := rfl

/-- A global section is `0` if its restrictions to the members of an open covering are `0`. -/
theorem eq_zero_of_sectionsOverFieldRestrict_eq_zero {ι : Type*} {W : ι → X.Opens}
    (hW : ⨆ i, W i = ⊤) (s : ↑(sectionsOverField k f F ⊤))
    (h : ∀ i, sectionsOverFieldRestrict k f F (le_top (a := W i)) s = 0) : s = 0 := by
  refine section_eq_of_cover hW s 0 fun i ↦ ?_
  rw [map_zero]
  refine (presheaf_map_map F (homOfLE (le_top (a := W i)))
    (homOfLE (inf_le_right : ⊤ ⊓ W i ≤ W i))
    (homOfLE (inf_le_left : ⊤ ⊓ W i ≤ (⊤ : X.Opens))) s).symm.trans ?_
  rw [show F.presheaf.map (homOfLE (le_top (a := W i))).op s = 0 from h i, map_zero]

end AlgebraicGeometry

end

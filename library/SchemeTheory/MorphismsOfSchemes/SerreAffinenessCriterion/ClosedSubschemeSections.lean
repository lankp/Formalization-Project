/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SerreAffinenessCriterion/ClosedSubschemeSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import SchemeTheory.CohomologyOfSchemes.SerreAffinenessCriterion.UnitIdealFromCover
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionTFAE.Basic

/-!
# Functions on a closed subscheme and vanishing cohomology

Let `X` be a scheme with `H¹(X, ℐ) = 0` for every quasi-coherent ideal sheaf `ℐ`.

## Main results

* `DCAG.SerreCriterion.surjective_appTop_subschemeι`: every function on a closed subscheme of `X`
  lifts to a function on `X`.
* `DCAG.SerreCriterion.exists_basicOpen_mem_le`: a closed point `x` of `X` in an open `U` lies in a
  basic open of a function on `X` that is contained in `U`.

## References

* [Stacks Project, Tag 01XF](https://stacks.math.columbia.edu/tag/01XF)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.SerreCriterion

variable {X : Scheme.{u}}

/-- If `H¹(X, ℐ) = 0` for every quasi-coherent ideal sheaf `ℐ`, then every function on a closed
subscheme of `X` lifts to a function on `X`. -/
theorem surjective_appTop_subschemeι
    (hH₁ : ∀ J : Subobject (SheafOfModules.unit X.ringCatSheaf),
      (Subobject.underlying.obj J).IsQuasicoherent →
        IsZero (Hgroup X.ringCatSheaf ⊤ 1 (Subobject.underlying.obj J)))
    (D : X.IdealSheafData) :
    Function.Surjective
      ((SheafOfModules.unitToPushforwardObjUnit D.subschemeι.toRingCatSheafHom).val.app
        (op ⊤)) := by
  have hepi : Epi (SheafOfModules.unitToPushforwardObjUnit
      D.subschemeι.toRingCatSheafHom) :=
    DCAG.AlgebraicGeometry.ClosedImmersionTFAE.epi_unitToPushforwardObjUnit_of_isClosedImmersion
      D.subschemeι
  have hkerQC : (kernel (SheafOfModules.unitToPushforwardObjUnit
      D.subschemeι.toRingCatSheafHom)).IsQuasicoherent :=
    DCAG.AlgebraicGeometry.ClosedImmersionTFAE.isQuasicoherent_idealSheaf D.subschemeι
  have heq := Subobject.underlyingIso
    (kernel.ι (SheafOfModules.unitToPushforwardObjUnit D.subschemeι.toRingCatSheafHom))
  have hzero : IsZero (Hgroup X.ringCatSheaf ⊤ 1
      (kernel (SheafOfModules.unitToPushforwardObjUnit D.subschemeι.toRingCatSheafHom))) :=
    (hH₁ (Subobject.mk (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
        D.subschemeι.toRingCatSheafHom)))
      ((SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso heq.symm hkerQC)).of_iso
      ((Hfunctor X.ringCatSheaf ⊤ 1).mapIso heq.symm)
  exact DCAG.SerreAffinenessCriterion.surjective_app_of_isZero_hgroup_one X ⊤
    (S := ShortComplex.mk (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
        D.subschemeι.toRingCatSheafHom))
      (SheafOfModules.unitToPushforwardObjUnit D.subschemeι.toRingCatSheafHom)
      (kernel.condition _)) (ShortComplex.shortExact_mk_kernel_ι _) hzero

/-- A scheme that is the disjoint union of opens `A` and `B` has a function that is `1` on `A` and
`0` on `B`. -/
theorem exists_section_eq_one_eq_zero (Y : Scheme.{u}) (A B : Y.Opens)
    (hcover : A ⊔ B = ⊤) (hdisj : A ⊓ B = ⊥) :
    ∃ s : Γ(Y, ⊤), Y.presheaf.map (homOfLE (show A ≤ ⊤ from le_top)).op s = 1 ∧
      Y.presheaf.map (homOfLE (show B ≤ ⊤ from le_top)).op s = 0 := by
  classical
  set O : Bool → Y.Opens := fun b ↦ if b then A else B with hO
  have hcov : ⨆ b, O b = ⊤ := by
    rw [iSup_bool_eq]
    simpa [hO] using hcover
  have hcompat : TopCat.Presheaf.IsCompatible Y.sheaf.obj O (fun b ↦ if b then 1 else 0) := by
    intro i j
    by_cases hij : i = j
    · subst j
      rw [show Opens.infLELeft (O i) (O i) = Opens.infLERight (O i) (O i) from
        Subsingleton.elim _ _]
    · have hbot : O i ⊓ O j = ⊥ := by
        cases i <;> cases j <;> simp_all [inf_comm]
      have huniq : Unique (ToType (Y.presheaf.obj (op (O i ⊓ O j)))) := by
        rw [hbot]
        exact CategoryTheory.Limits.Concrete.uniqueOfTerminalOfPreserves _
          (TopCat.Sheaf.isTerminalOfEmpty Y.sheaf)
      exact (huniq.uniq _).trans (huniq.uniq _).symm
  obtain ⟨s, hs, -⟩ := Y.sheaf.existsUnique_gluing' O ⊤
    (fun b ↦ homOfLE (show O b ≤ ⊤ from le_top)) hcov.ge _ hcompat
  exact ⟨s, hs true, hs false⟩

/-- Let `Z` be the disjoint union of opens `A` and `B` and `r` a function on `Z` that is `1` on `A`
and `0` on `B`. Then `A` is the basic open of `r`. -/
private theorem basicOpen_eq_of_eq_one_of_eq_zero {Z : Scheme.{u}} {A B : Z.Opens}
    (hcover : A ⊔ B = ⊤) {r : Γ(Z, ⊤)} (hA : Z.presheaf.map (homOfLE (le_top : A ≤ ⊤)).op r = 1)
    (hB : Z.presheaf.map (homOfLE (le_top : B ≤ ⊤)).op r = 0) : Z.basicOpen r = A := by
  have h (V : Z.Opens) : Z.basicOpen (Z.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op r) =
      V ⊓ Z.basicOpen r := Scheme.basicOpen_res _ _ _
  have h₁ := h A
  have h₀ := h B
  rw [hA, Scheme.basicOpen_one] at h₁
  rw [hB, Scheme.basicOpen_zero] at h₀
  exact (top_inf_eq _).symm.trans ((congrArg (· ⊓ Z.basicOpen r) hcover.symm).trans
    (by rw [inf_sup_right, ← h₁, ← h₀, sup_bot_eq]))

/-- Let `H¹(X, ℐ) = 0` for every quasi-coherent ideal sheaf `ℐ`. A closed point `x` of `X` in an
open `U` lies in a basic open of a function on `X` that is contained in `U`. -/
theorem exists_basicOpen_mem_le
    (hH₁ : ∀ J : Subobject (SheafOfModules.unit X.ringCatSheaf),
      (Subobject.underlying.obj J).IsQuasicoherent →
        IsZero (Hgroup X.ringCatSheaf ⊤ 1 (Subobject.underlying.obj J)))
    (U : X.Opens) (x : X) (hxU : x ∈ U) (hxclosed : IsClosed ({x} : Set X)) :
    ∃ r : Γ(X, ⊤), x ∈ X.basicOpen r ∧ X.basicOpen r ≤ U := by
  let W : TopologicalSpace.Closeds X :=
    ⟨(U : Set X)ᶜ ∪ {x}, (U.isOpen.isClosed_compl).union hxclosed⟩
  let i := (Scheme.IdealSheafData.vanishingIdeal W).subschemeι
  let V : X.Opens := ⟨({x} : Set X)ᶜ, hxclosed.isOpen_compl⟩
  have hrange : Set.range i = (W : Set X) := by simp [i]
  have hy (y) : i y = x ∨ i y ∉ U := (hrange.le ⟨y, rfl⟩).symm
  have hcover : i ⁻¹ᵁ U ⊔ i ⁻¹ᵁ V = ⊤ := eq_top_iff.2 fun y _ ↦ (hy y).elim
    (fun h ↦ Or.inl (show i y ∈ U from h ▸ hxU)) fun h ↦ Or.inr fun h' ↦ h (h' ▸ hxU)
  have hdisj : i ⁻¹ᵁ U ⊓ i ⁻¹ᵁ V = ⊥ :=
    eq_bot_iff.2 fun y h ↦ (hy y).elim (fun h' ↦ h.2 h') fun h' ↦ h' h.1
  obtain ⟨s, hsU, hsV⟩ := exists_section_eq_one_eq_zero _ (i ⁻¹ᵁ U) (i ⁻¹ᵁ V) hcover hdisj
  obtain ⟨r, hr⟩ := surjective_appTop_subschemeι hH₁ _ s
  rw [← hr] at hsU hsV
  have hbasic : i ⁻¹ᵁ X.basicOpen r = i ⁻¹ᵁ U :=
    (Scheme.Hom.preimage_basicOpen_top i r).trans
      (basicOpen_eq_of_eq_one_of_eq_zero hcover hsU hsV)
  refine ⟨r, ?_, fun z hz ↦ ?_⟩
  · obtain ⟨y, hyx⟩ : x ∈ Set.range i := hrange.ge (Or.inr rfl)
    rw [← hyx]
    exact hbasic.ge (show i y ∈ U from hyx ▸ hxU)
  · by_contra hzU
    obtain ⟨y, rfl⟩ : z ∈ Set.range i := hrange.ge (Or.inl hzU)
    exact hzU (hbasic.le hz)

end DCAG.SerreCriterion

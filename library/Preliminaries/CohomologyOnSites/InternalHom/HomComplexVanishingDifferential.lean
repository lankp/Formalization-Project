/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/HomComplexVanishingDifferential.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.Single
public import Preliminaries.CohomologyOnSites.InternalHom.EvaluatingSections
public import Preliminaries.CohomologyOnSites.InternalHom.EvaluatingSectionsSums

/-!
# Internal Hom complexes with vanishing differential

Let `(C, O)` be a ringed site and `K`, `L` complexes of `O`-modules. If the differential of `L`
vanishes, then the differential of `SheafHom(K, L)` vanishes if and only if all its local sections
vanish on the images of the differential of `K`.

## Main results

* `AlgebraicGeometry.RingedSite.homSection_eq_zero`: a section of `SheafHom(K, L)` is zero if its
  values are.
* `AlgebraicGeometry.RingedSite.SheafHomComplex.d_eq_zero`: the differential of `SheafHom(K, L)`
  vanishes under these conditions.
* `AlgebraicGeometry.RingedSite.SheafHomComplex.d_eq_zero_of_single`: the case of a module in degree
  zero.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open CochainComplex.HomComplex

open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u v w

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- The zero morphism of sheaves of modules vanishes on sections. -/
theorem zero_val_app_apply {A B : _root_.SheafOfModules.{w} R} (W : Cᵒᵖ) (x : A.val.obj W) :
    (_root_.SheafOfModules.Hom.val (0 : A ⟶ B)).app W x = 0 := by
  with_unfolding_all rfl

/-- The sections of a zero object are zero. -/
theorem section_eq_zero_of_isZero {M : _root_.SheafOfModules.{w} R} (h : IsZero M) (W : Cᵒᵖ)
    (y : M.val.obj W) : y = 0 := by
  have h1 : (_root_.SheafOfModules.Hom.val (𝟙 M)).app W y =
      (_root_.SheafOfModules.Hom.val (0 : M ⟶ M)).app W y := by
    rw [h.eq_of_src (𝟙 M) 0]
  rw [zero_val_app_apply] at h1
  simpa using h1

end DCAG.SheafOfModules

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})
  {K L : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
  (H : SheafHomComplex X K L)

/-- A section of `SheafHom(K, L)` is zero if all its values are zero. -/
theorem homSection_eq_zero (U : X.C) (n : ℤ) {f : (H.obj.X n).val.obj (op U)}
    (h : ∀ (p q : ℤ) (hpq : p + n = q) (V : X.C) (i : V ⟶ U) (x : (K.X p).val.obj (op V)),
      applyHomSectionOver X H U V i n p q hpq f x = 0) : f = 0 :=
  homSection_ext X H U n fun p q hpq V i x ↦
    (h p q hpq V i x).trans (applyHomSectionOver_zero_left X H U V i n p q hpq x).symm

namespace SheafHomComplex

/-- The differential of `SheafHom(K, L)` vanishes if the differential of `L` does and all local
sections vanish on the images of the differential of `K`. -/
theorem d_eq_zero (hL : ∀ q q' : ℤ, L.d q q' = 0)
    (hd : ∀ (U V : X.C) (i : V ⟶ U) (n p q : ℤ) (hpq : p + 1 + n = q)
      (f : (H.obj.X n).val.obj (op U)) (x : (K.X p).val.obj (op V)),
      applyHomSectionOver X H U V i n (p + 1) q hpq f
        ((K.d p (p + 1)).val.app (op V) x) = 0)
    (n : ℤ) : H.obj.d n (n + 1) = 0 := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W ↦ ModuleCat.hom_ext
    (LinearMap.ext fun f ↦ ?_))
  obtain ⟨U⟩ := W
  refine homSection_eq_zero X H U (n + 1) fun p q hpq V i x ↦ ?_
  obtain rfl : q = p + n + 1 := by lia
  refine Eq.trans (applyHomSectionOver_differential X H U V i n p (p + n) (p + n + 1)
    rfl rfl f x) ?_
  rw [hd U V i n p (p + n + 1) (by lia) f x, smul_zero, add_zero, hL]
  exact DCAG.SheafOfModules.zero_val_app_apply _ _

/-- The differential of `SheafHom(K, N[0])` vanishes if all local sections vanish on the images of
the differential of `K`. Only their values in `N` are to be considered. -/
theorem d_eq_zero_of_single (N : SheafOfModules.{u} (ringSheaf X.O))
    (H : SheafHomComplex X K
      ((HomologicalComplex.single (SheafOfModules.{u} (ringSheaf X.O))
        (ComplexShape.up ℤ) 0).obj N))
    (hd : ∀ (U V : X.C) (i : V ⟶ U) (n p : ℤ) (hp : p + 1 + n = 0)
      (f : (H.obj.X n).val.obj (op U)) (x : (K.X p).val.obj (op V)),
      applyHomSectionOver X H U V i n (p + 1) 0 (by lia) f
        ((K.d p (p + 1)).val.app (op V) x) = 0)
    (n : ℤ) : H.obj.d n (n + 1) = 0 := by
  refine d_eq_zero X H (fun q q' ↦ HomologicalComplex.single_obj_d _ 0 N q q')
    (fun U V i m p q hpq f x ↦ ?_) n
  by_cases hq : q = 0
  · subst hq
    exact hd U V i m p hpq f x
  · exact DCAG.SheafOfModules.section_eq_zero_of_isZero
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 N q hq) (op V) _

end SheafHomComplex

end AlgebraicGeometry.RingedSite

end

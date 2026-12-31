/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/InverseSystem/DoubleResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Two-term resolutions given by short exact sequences

A short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` in an abelian category gives a quasi-isomorphism from
`X₁` to the complex `X₂ ⟶ X₃` in degrees `0` and `1`. An additive functor preserves it if the image
of the sequence is exact.

## Main definitions

* `DCAG.DoubleResolution.shortExactResolutionUnit`: the morphism from `X₁` to the complex.
* `DCAG.DoubleResolution.isoDoubleOfSupport`: a complex in degrees `0` and `1` is given by its
  differential.

## Main results

* `DCAG.DoubleResolution.map_shortExactResolutionUnit_quasiIso`: the image of the morphism under an
  additive functor is a quasi-isomorphism if that of the sequence is short exact.
-/

@[expose] public section

open CategoryTheory Limits

namespace DCAG.DoubleResolution

/-- The morphism from `X₁` in degree `0` to the complex `X₂ ⟶ X₃` in degrees `0` and `1` given by
the morphism `X₁ ⟶ X₂`. -/
noncomputable def shortExactResolutionUnit
    {C : Type*} [Category* C] [Abelian C] (S : ShortComplex C) :
    (CochainComplex.singleFunctor C 0).obj S.X₁ ⟶
      HomologicalComplex.double S.g (show (ComplexShape.up ℤ).Rel 0 1 by rfl) :=
  HomologicalComplex.mkHomFromSingle
    (S.f ≫ (HomologicalComplex.doubleXIso₀ S.g (by rfl)).inv) (by
      intro j hj
      obtain rfl : j = 1 := by simpa using hj.symm
      simp [HomologicalComplex.double_d])

/-- In degree `0` the morphism `shortExactResolutionUnit S` is `S.f`. -/
theorem shortExactResolutionUnit_f_zero
    {C : Type*} [Category* C] [Abelian C] (S : ShortComplex C) :
    (shortExactResolutionUnit S).f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S.X₁).hom ≫
        S.f ≫ (HomologicalComplex.doubleXIso₀ S.g (by rfl)).inv := by
  apply HomologicalComplex.mkHomFromSingle_f

/-- Let `F` be additive. If `F(X₁) ⟶ F(X₂) ⟶ F(X₃)` is exact and `F(X₁) ⟶ F(X₂)` is a monomorphism,
then the image of `shortExactResolutionUnit S` under `F` is a quasi-isomorphism in degree `0`. -/
theorem map_shortExactResolutionUnit_quasiIsoAt_zero
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] (S : ShortComplex C) (hS : (S.map F).Exact)
    [Mono (F.map S.f)] :
    QuasiIsoAt ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (shortExactResolutionUnit S)) 0 := by
  rw [quasiIsoAt_iff' _ (-1) 0 1 (by simp) (by simp),
    ShortComplex.quasiIso_iff_of_zeros _ (by simp) (by simp)
      (by simp [HomologicalComplex.double_d_eq_zero₀])]
  constructor
  · refine ShortComplex.exact_of_iso (ShortComplex.isoMk
      (F.mapIso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S.X₁)).symm
      (F.mapIso (HomologicalComplex.doubleXIso₀ S.g
        (show (ComplexShape.up ℤ).Rel 0 1 by rfl))).symm
      (F.mapIso (HomologicalComplex.doubleXIso₁ S.g
        (show (ComplexShape.up ℤ).Rel 0 1 by rfl) (by norm_num))).symm ?_ ?_) hS
    · change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
      rw [← F.map_comp, ← F.map_comp]
      congr 1
      simp [shortExactResolutionUnit_f_zero]
    · change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
      rw [← F.map_comp, ← F.map_comp]
      congr 1
      simp [HomologicalComplex.double_d]
  · change Mono (F.map ((shortExactResolutionUnit S).f 0))
    rw [shortExactResolutionUnit_f_zero, F.map_comp, F.map_comp]
    infer_instance

/-- Let `F` be additive. If the image of `S` under `F` is short exact, then that of
`shortExactResolutionUnit S` is a quasi-isomorphism. -/
theorem map_shortExactResolutionUnit_quasiIso
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] (S : ShortComplex C) (hS : (S.map F).ShortExact) :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (shortExactResolutionUnit S)) := by
  have : Mono (F.map S.f) := hS.mono_f
  have : Epi (F.map S.g) := hS.epi_g
  let G := F.mapHomologicalComplex (ComplexShape.up ℤ)
  let L := HomologicalComplex.double S.g (show (ComplexShape.up ℤ).Rel 0 1 by rfl)
  rw [quasiIso_iff]
  intro i
  by_cases hi : i = 0
  · subst i
    exact map_shortExactResolutionUnit_quasiIsoAt_zero F S hS.exact
  · rw [quasiIsoAt_iff_exactAt _ i
      ((G.obj ((CochainComplex.singleFunctor C 0).obj S.X₁)).sc i |>.exact_of_isZero_X₂
        (F.map_isZero (HomologicalComplex.isZero_single_obj_X _ 0 _ i hi)))]
    by_cases hi₁ : i = 1
    · subst i
      apply ((G.obj L).exactAt_iff' 0 1 2 (by simp) (by simp)).2
      apply (((G.obj L).sc' 0 1 2).exact_iff_epi (by
        simp [G, L, HomologicalComplex.double_d_eq_zero₀])).2
      change Epi (F.map (L.d 0 1))
      dsimp [L]
      rw [HomologicalComplex.double_d _ _ (by norm_num), F.map_comp, F.map_comp]
      infer_instance
    · exact ((G.obj L).sc i).exact_of_isZero_X₂
        (F.map_isZero (HomologicalComplex.isZero_double_X S.g
          (show (ComplexShape.up ℤ).Rel 0 1 by rfl) i hi hi₁))

/-- If `S` is short exact, then `shortExactResolutionUnit S` is a quasi-isomorphism. -/
theorem shortExactResolutionUnit_quasiIso
    {C : Type*} [Category* C] [Abelian C] (S : ShortComplex C) (hS : S.ShortExact) :
    QuasiIso (shortExactResolutionUnit S) :=
  map_shortExactResolutionUnit_quasiIso (𝟭 C) S hS

/-- A complex that is zero outside the degrees `0` and `1` is isomorphic to the two-term complex
given by its differential. -/
noncomputable def isoDoubleOfSupport
    {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
    (K : CochainComplex C ℤ) {X Y : C} (f : X ⟶ Y)
    (e₀ : K.X 0 ≅ X) (e₁ : K.X 1 ≅ Y)
    (hz : ∀ i : ℤ, i ≠ 0 → i ≠ 1 → IsZero (K.X i))
    (hd : e₀.inv ≫ K.d 0 1 ≫ e₁.hom = f) :
    K ≅ HomologicalComplex.double f (show (ComplexShape.up ℤ).Rel 0 1 by rfl) := by
  classical
  let L := HomologicalComplex.double f (show (ComplexShape.up ℤ).Rel 0 1 by rfl)
  let e : ∀ i : ℤ, K.X i ≅ L.X i := fun i ↦
    if h₀ : i = 0 then (K.XIsoOfEq h₀) ≪≫ e₀ ≪≫
      (HomologicalComplex.doubleXIso₀ f (by rfl)).symm ≪≫ (L.XIsoOfEq h₀).symm
    else if h₁ : i = 1 then (K.XIsoOfEq h₁) ≪≫ e₁ ≪≫
      (HomologicalComplex.doubleXIso₁ f (by rfl) (by norm_num)).symm ≪≫
        (L.XIsoOfEq h₁).symm
    else (hz i h₀ h₁).iso (HomologicalComplex.isZero_double_X f (by rfl) i h₀ h₁)
  refine HomologicalComplex.Hom.isoOfComponents e ?_
  intro i j hij
  have hij' : i + 1 = j := hij
  by_cases hi₀ : i = 0
  · subst i
    obtain rfl : j = 1 := by lia
    simp only [e, dite_eq_left, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Iso.symm_hom,
      Iso.trans_hom, Category.id_comp]
    dsimp [L]
    rw [HomologicalComplex.double_d _ _ (by norm_num)]
    simp only [Category.assoc]
    rw [← hd]
    simp
  · by_cases hi₁ : i = 1
    · subst i
      exact (HomologicalComplex.isZero_double_X f (by rfl) j (by lia) (by lia)).eq_of_tgt _ _
    · exact (hz i hi₀ hi₁).eq_of_src _ _

end DCAG.DoubleResolution

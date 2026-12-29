/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.PointsOfFiniteType
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Quot.PolarizedFamiliesForget
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClopenLiftOverHenselianPair
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.NoetherianOfFiniteTypeOverIntegers
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperBaseChange
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae
public import AlgebraicSpaceTheory.ToricSpaces.Defs

/-!
# Toric schemes over a Noetherian algebraic space

Let `Δ` be a fan and `X` an algebraic space over a scheme `S` over `Spec R`.  The projection
$X_Δ ×_{\mathrm{Spec}\,R} X → X$ is of finite type and quasi-separated, so
$X_Δ ×_{\mathrm{Spec}\,R} X$ is Noetherian if `X` is.  The morphism $f × \mathrm{id}_X$ of a
refinement is a base change of the morphism `f` of toric schemes.

## Main results

* `DCAG.Toric.isNoetherianSpace_toricProduct`: $X_Δ ×_{\mathrm{Spec}\,R} X$ is Noetherian.
* `DCAG.Toric.isPullback_toricProductMap`: $f × \mathrm{id}_X$ is a base change of `f`.
* `DCAG.Toric.isProperHom_toricProductMap_of_isProper`: it is proper if `f` is.

## References

* [Lan26m] P. Lank, Reminder B.1.

## Tags

toric scheme, algebraic space, Noetherian
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace
open scoped TensorProduct

universe u v

namespace DCAG.Toric

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {K : Type v} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {R : Type u} [CommRing R] (b : S ⟶ Spec (.of R))
  {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {Δ Δ' : Set (PointedCone K (K ⊗[ℤ] Module.Dual ℤ M))} [IsFan Δ] [IsFan Δ']
  {X : AlgebraicSpaces B S hS}

/-! ### The projection to the algebraic space -/

variable (B S hS) in
/-- The algebraic space of the final object `S` of the big fppf site over `S` is final. -/
private theorem isIso_from_schemeSpace_idObj :
    IsIso (terminal.from (schemeSpace (Over.mk (𝟙 (B.obj hS))) : AlgebraicSpaces B S hS)) := by
  have ht : IsTerminal (yoneda.obj (Over.mk (𝟙 (B.obj hS)))) :=
    IsTerminal.isTerminalObj yoneda _ Over.mkIdTerminal
  let t : IsTerminal (schemeSpace (Over.mk (𝟙 (B.obj hS))) : AlgebraicSpaces B S hS) :=
    .ofUniqueHom (fun A ↦ ObjectProperty.homMk (ht.from A.obj))
      fun _ _ ↦ ObjectProperty.hom_ext _ (ht.hom_ext _ _)
  exact (t.uniqueUpToIso terminalIsTerminal).isIso_hom

variable (Δ X) in
/-- The projection $X_Δ ×_{\mathrm{Spec}\,R} X → X$ is a base change of the projection of schemes
$X_Δ ×_{\mathrm{Spec}\,R} S → S$. -/
theorem isPullback_toricProduct_snd :
    ∃ x : X ⟶ schemeSpace (Over.mk (𝟙 (B.obj hS))),
      IsPullback (prod.fst : toricProduct b Δ X ⟶ _) prod.snd
        (schemeSpaceMap (Over.mkIdTerminal.from (toricObject hS b Δ))) x := by
  have := isIso_from_schemeSpace_idObj B S hS
  have e := asIso (terminal.from (schemeSpace (Over.mk (𝟙 (B.obj hS))) : AlgebraicSpaces B S hS))
  refine ⟨terminal.from X ≫ e.inv, (IsPullback.of_is_product (prodIsProd (toricSpace hS b Δ) X)
    terminalIsTerminal).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e.symm
      (by simp) (by simp) ?_ ((Subsingleton.elim _ _ =≫ e.inv).trans (Category.id_comp _).symm)⟩
  exact ((Iso.comp_inv_eq e).2 (Subsingleton.elim _ _)).trans (Category.id_comp _).symm

/-- The structure morphism of $X_Δ ×_{\mathrm{Spec}\,R} S$ in the site is the projection to `S`. -/
theorem map_from_toricObject :
    (BigFppfOver.toScheme B S hS).map (Over.mkIdTerminal.from (toricObject hS b Δ)) =
      pullback.snd (toricScheme.toSpec R Δ) b := by
  exact (Category.comp_id _).symm.trans (congrArg (fun a ↦ a.hom)
    (Over.w (Over.mkIdTerminal.from (toricObject hS b Δ))))

/-- **Reminder B.1** (`remind:cd2-toric`), the last sentence: if `X` is a Noetherian algebraic
space, then so is $X_Δ ×_{\mathrm{Spec}\,R} X$.

Source statement: "Hence, $X_\Delta \times_{\operatorname{Spec}(\mathbb{Z})} B$ is a Noetherian
algebraic space for every Noetherian algebraic space $B$ [...]." -/
@[paper Lan26m "remind:cd2-toric" "(Noetherian)"]
theorem isNoetherianSpace_toricProduct (hX : IsNoetherianSpace X) :
    IsNoetherianSpace (toricProduct b Δ X) := by
  obtain ⟨x, sq⟩ := isPullback_toricProduct_snd b Δ X
  have h := map_from_toricObject (hS := hS) b (Δ := Δ)
  have h₁ : LocallyOfFiniteType (pullback.snd (toricScheme.toSpec R Δ) b) := inferInstance
  have h₂ : QuasiCompact (pullback.snd (toricScheme.toSpec R Δ) b) := inferInstance
  have h₃ : QuasiSeparated (pullback.snd (toricScheme.toSpec R Δ) b) := inferInstance
  refine isNoetherian_of_isFiniteType_of_isQuasiSeparated B.contains_terminal
    (toricProduct b Δ X).2 X.2 (prod.snd : toricProduct b Δ X ⟶ X).hom ?_ ?_ hX
  · refine (isFiniteType_isStableUnderBaseChange B S hS).of_isPullback sq ⟨?_, ?_⟩
    · exact (isLocallyOfFiniteType_yoneda_map_iff B S hS _).2 (by rw [h]; exact h₁)
    · exact isQuasiCompact_yoneda_map B S hS _ (by rw [h]; exact h₂)
  · exact (isQuasiSeparated_isStableUnderBaseChange B S hS).of_isPullback sq
      ((isQuasiSeparated_yoneda_map_iff B S hS _).2 (by rw [h]; exact h₃))

/-! ### The morphism of a refinement -/

variable (hS) in
/-- The morphism $X_{Δ'} ×_{\mathrm{Spec}\,R} S → X_Δ ×_{\mathrm{Spec}\,R} S$ of a refinement is a
base change of $X_{Δ'} → X_Δ$. -/
theorem isPullback_map_toricObjectMap (h : IsRefinement Δ' Δ) :
    IsPullback (pullback.fst (toricScheme.toSpec R Δ') b)
      ((BigFppfOver.toScheme B S hS).map (toricObjectMap hS b h)) (toricScheme.map R h)
      (pullback.fst (toricScheme.toSpec R Δ) b) := by
  have e : (BigFppfOver.toScheme B S hS).map (toricObjectMap hS b h) ≫
      pullback.snd (toricScheme.toSpec R Δ) b = pullback.snd (toricScheme.toSpec R Δ') b :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have sq (p) (hp : p = pullback.snd (toricScheme.toSpec R Δ') b) (q)
      (hq : q = toricScheme.toSpec R Δ') :
      IsPullback (pullback.fst (toricScheme.toSpec R Δ') b) p q b := by
    rw [hp, hq]
    exact .of_hasPullback _ _
  exact .of_bot (sq _ e _ (toricScheme.map_toSpec R h)) (pullback.lift_fst _ _ _).symm
    (.of_hasPullback (toricScheme.toSpec R Δ) b)

@[reassoc (attr := simp)]
theorem toricProductMap_fst (h : IsRefinement Δ' Δ) :
    toricProductMap b h X ≫ prod.fst = prod.fst ≫ toricSpaceMap hS b h :=
  prod.map_fst _ _

@[reassoc (attr := simp)]
theorem toricProductMap_snd (h : IsRefinement Δ' Δ) :
    toricProductMap b h X ≫ prod.snd = prod.snd :=
  (prod.map_snd _ _).trans (Category.comp_id _)

variable (hS) in
/-- The morphism of a composite of refinements is the composite, over `S`. -/
theorem toricObjectMap_comp {Δ'' : Set (PointedCone K (K ⊗[ℤ] Module.Dual ℤ M))} [IsFan Δ'']
    (h' : IsRefinement Δ'' Δ') (h : IsRefinement Δ' Δ) :
    toricObjectMap hS b h' ≫ toricObjectMap hS b h = toricObjectMap hS b (h'.trans h) := by
  refine Over.OverMorphism.ext (ObjectProperty.hom_ext _ (pullback.hom_ext ?_ ?_))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans ?_)))
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (toricScheme.map_comp_map R h' h)).trans
      (pullback.lift_fst _ _ _).symm)
  · exact congrArg (fun a ↦ a.hom) ((Over.w (toricObjectMap hS b h' ≫ toricObjectMap hS b h)).trans
      (Over.w (toricObjectMap hS b (h'.trans h))).symm)

/-- The morphism of a composite of refinements is the composite, over `X`. -/
@[reassoc]
theorem toricProductMap_comp {Δ'' : Set (PointedCone K (K ⊗[ℤ] Module.Dual ℤ M))} [IsFan Δ'']
    (h' : IsRefinement Δ'' Δ') (h : IsRefinement Δ' Δ) :
    toricProductMap b h' X ≫ toricProductMap b h X = toricProductMap b (h'.trans h) X := by
  have e : toricSpaceMap hS b h' ≫ toricSpaceMap hS b h = toricSpaceMap hS b (h'.trans h) :=
    (ObjectProperty.hom_ext _ (yoneda.map_comp _ _)).symm.trans
      (congrArg schemeSpaceMap (toricObjectMap_comp hS b h' h))
  refine Limits.prod.hom_ext ?_ ?_
  · rw [Category.assoc, toricProductMap_fst, toricProductMap_fst_assoc, e, toricProductMap_fst]
  · rw [Category.assoc, toricProductMap_snd, toricProductMap_snd, toricProductMap_snd]

variable (X) in
/-- The morphism $f × \mathrm{id}_X$ of a refinement is a base change of `f`. -/
theorem isPullback_toricProductMap (h : IsRefinement Δ' Δ) :
    IsPullback prod.fst (toricProductMap b h X) (toricSpaceMap hS b h) prod.fst :=
  .of_prod_fst_with_id _ _

/-- The morphism $f × \mathrm{id}_X$ of a refinement is proper if the morphism `f` of toric schemes
is proper. -/
theorem isProperHom_toricProductMap_of_isProper (h : IsRefinement Δ' Δ)
    [hf : IsProper (toricScheme.map R h)] : IsProperHom (toricProductMap b h X) :=
  (isProper_isStableUnderBaseChange B S hS).of_isPullback (isPullback_toricProductMap b X h)
    ((isProper_yoneda_map_iff B S hS _).2
      (MorphismProperty.of_isPullback (P := @IsProper) (isPullback_map_toricObjectMap hS b h) hf))

end DCAG.Toric

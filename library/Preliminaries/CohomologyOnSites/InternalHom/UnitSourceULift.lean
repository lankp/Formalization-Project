/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/RaisedUnitSource.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.CohomologyOnSites.InternalHom.EvaluatingSections
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexTerms
public import SchemeTheory.Descent.SectionUniverseLiftColimits

/-!
# The internal Hom complex out of the structure sheaf in one degree, over any universes

Let `X` be a ringed site whose objects, morphisms and rings lie in universes `u`, `v` and `w`, and
let `E` be a complex of `O`-modules which is `O` in degree `k` and zero in the others. The sections
of `SheafHom(E, F)` lie in `Type (max u v w)`, and `SheafHom(E, F)ⁿ` is the universe lift of
`Fᵏ⁺ⁿ`.

## Main definitions

* `AlgebraicGeometry.RingedSite.homUnitEvaluationULift`: the evaluation at the section `1` of
  `Eᵏ ≅ O`, from `SheafHom(E, F)ⁿ` to the universe lift of `Fᵏ⁺ⁿ`.
* `AlgebraicGeometry.RingedSite.homUnitShortComplexULiftIso`: the isomorphism of
  `SheafHom(E, F)ⁿ⁻¹ ⟶ SheafHom(E, F)ⁿ ⟶ SheafHom(E, F)ⁿ⁺¹` with the universe lift of
  `Fᵏ⁺ⁿ⁻¹ ⟶ Fᵏ⁺ⁿ ⟶ Fᵏ⁺ⁿ⁺¹`.

## References

* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u v w

namespace AlgebraicGeometry.RingedSite

/-- The cochains of degree `n` out of a complex which is zero outside degree `k` are the morphisms
`Eᵏ ⟶ Fᵏ⁺ⁿ`. -/
private def cochainEquivOfIsZero {A : Type*} [Category* A] [Preadditive A]
    (E F : CochainComplex A ℤ) (k n : ℤ) (hE : ∀ p, p ≠ k → IsZero (E.X p)) :
    Cochain E F n ≃ (E.X k ⟶ F.X (k + n)) where
  toFun c := c.v k (k + n) rfl
  invFun f := Cochain.single f n
  left_inv c := by
    refine Cochain.ext _ _ fun p q hpq ↦ ?_
    by_cases hp : p = k
    · subst p q
      simp
    · exact (hE p hp).eq_of_src _ _
  right_inv f := Cochain.single_v f n rfl

variable (X : RingedSite.{u, v, w}) {E F : CochainComplex (SheafOfModules.{w} (ringSheaf X.O)) ℤ}

/-- The evaluation at the section `1` of `Eᵏ ≅ O`, from `SheafHom(E, F)ⁿ` to the universe lift of
`Fᵏ⁺ⁿ`. -/
def homUnitEvaluationULift (k n : ℤ) (e : E.X k ≅ SheafOfModules.unit (ringSheaf X.O)) :
    (sheafHomComplex X E F).obj.X n ⟶
      SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w} (F.X (k + n)) where
  val.app U := ModuleCat.ofHom
    { toFun s := ULift.up (applyHomSection X (sheafHomComplex X E F) U.unop n k (k + n) rfl s
        (e.inv.val.app U (1 : (ringSheaf X.O).obj.obj U)))
      map_add' s t := congrArg ULift.up (applyHomSection_add_left X _ U.unop n k _ rfl s t _)
      map_smul' r s := congrArg ULift.up (applyHomSection_smul_left X _ U.unop r n k _ rfl s _) }
  val.naturality {U V} f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun s ↦ congrArg ULift.up ?_)
    have he : (E.X k).val.map f (e.inv.val.app U (1 : (ringSheaf X.O).obj.obj U)) =
        e.inv.val.app V (1 : (ringSheaf X.O).obj.obj V) :=
      (PresheafOfModules.naturality_apply e.inv.val f _).symm.trans
        (congrArg (e.inv.val.app V) (map_one ((ringSheaf X.O).obj.map f).hom))
    refine (applyHomSectionOver_restrict X _ U.unop V.unop f.unop n k _ rfl s _).symm.trans ?_
    rw [← he]
    exact applyHomSectionOver_map X _ U.unop V.unop f.unop n k _ rfl s _

/-- If `E` is `O` in degree `k` and zero in the others, then `homUnitEvaluationULift` is bijective
on sections. -/
private lemma bijective_homUnitEvaluationULift (k n : ℤ)
    (e : E.X k ≅ SheafOfModules.unit (ringSheaf X.O)) (hE : ∀ p, p ≠ k → IsZero (E.X p))
    (U : X.Cᵒᵖ) : Function.Bijective ((homUnitEvaluationULift X (F := F) k n e).val.app U) :=
  let R := SheafOfModules.overFunctor (ringSheaf X.O) U.unop
  let e₁ := ((sheafHomComplex X E F).sectionsEquiv U.unop n).toEquiv
  let e₂ := cochainEquivOfIsZero (restrictComplex X E U.unop) (restrictComplex X F U.unop) k n
    fun p hp ↦ R.map_isZero (hE p hp)
  let e₃ := Iso.homCongr (R.mapIso e) (Iso.refl ((F.X (k + n)).over U.unop))
  ((((e₁.trans e₂).trans e₃).trans (unitOverHomEquiv X (F.X (k + n)) U.unop)).trans
    Equiv.ulift.symm).bijective

/-- If `E` is `O` in degree `k` and zero in the others, then `homUnitEvaluationULift` is an
isomorphism. -/
theorem isIso_homUnitEvaluationULift (k n : ℤ)
    (e : E.X k ≅ SheafOfModules.unit (ringSheaf X.O)) (hE : ∀ p, p ≠ k → IsZero (E.X p)) :
    IsIso (homUnitEvaluationULift X (F := F) k n e) := by
  let t := homUnitEvaluationULift X (F := F) k n e
  have (U : X.Cᵒᵖ) : IsIso (t.val.app U) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_homUnitEvaluationULift X k n e hE U)
  have : IsIso ((SheafOfModules.forget (ringSheaf X.O)).map t) :=
    (PresheafOfModules.isoMk (fun U ↦ asIso (t.val.app U)) fun _ _ g ↦ t.val.naturality g).isIso_hom
  have := (SheafOfModules.fullyFaithfulForget.{max u v w} (ringSheaf X.O)).reflectsIsomorphisms
  exact isIso_of_reflects_iso t (SheafOfModules.forget (ringSheaf X.O))

/-- If the differential `Eᵏ ⟶ Eᵏ⁺¹` is zero, then `homUnitEvaluationULift` commutes with the
differentials. -/
theorem homUnitEvaluationULift_d (k n m : ℤ) (hnm : n + 1 = m)
    (e : E.X k ≅ SheafOfModules.unit (ringSheaf X.O)) (hd : E.d k (k + 1) = 0) :
    (sheafHomComplex X E F).obj.d n m ≫ homUnitEvaluationULift X (F := F) k m e =
      homUnitEvaluationULift X (F := F) k n e ≫
        SheafOfModules.uliftForPresentationMap.{u, v, w, w, max u v w} (F.d (k + n) (k + m)) := by
  subst hnm
  refine sheafOfModules_hom_ext_apply fun U s ↦ congrArg ULift.up ?_
  refine (applyHomSectionOver_differential X _ U.unop U.unop (𝟙 _) n k (k + n) (k + (n + 1)) rfl
    (by lia) s _).trans ?_
  have h0 (x : (E.X k).val.obj U) : (E.d k (k + 1)).val.app U x = 0 :=
    congrArg (fun φ : E.X k ⟶ E.X (k + 1) ↦ φ.val.app U x) hd
  refine (congrArg (_ + _ • ·) ((congrArg (applyHomSectionOver X _ U.unop U.unop (𝟙 _) n (k + 1) _
    (by lia) s) (h0 _)).trans (map_zero _))).trans ?_
  exact (congrArg (_ + ·) (smul_zero _)).trans (add_zero _)

/-- The isomorphism of `SheafHom(E, F)ⁿ` with the universe lift of `Fᵏ⁺ⁿ`, for a complex `E` which
is `O` in degree `k` and zero in the others. -/
def homUnitEvaluationULiftIso (k n : ℤ) (e : E.X k ≅ SheafOfModules.unit (ringSheaf X.O))
    (hE : ∀ p, p ≠ k → IsZero (E.X p)) :
    (sheafHomComplex X E F).obj.X n ≅
      SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w} (F.X (k + n)) :=
  have := isIso_homUnitEvaluationULift X (F := F) k n e hE
  asIso (homUnitEvaluationULift X (F := F) k n e)

/-- For a complex `E` which is `O` in degree `k` and zero in the others, three consecutive terms of
`SheafHom(E, F)` are the universe lifts of three consecutive terms of `F`, shifted by `k`. -/
def homUnitShortComplexULiftIso (k i n j : ℤ) (hi : i + 1 = n) (hj : n + 1 = j)
    (e : E.X k ≅ SheafOfModules.unit (ringSheaf X.O))
    (hd : E.d k (k + 1) = 0) (hE : ∀ p, p ≠ k → IsZero (E.X p)) :
    ((sheafHomComplex X E F).obj.sc' i n j) ≅
      (F.sc' (k + i) (k + n) (k + j)).map
        (SheafOfModules.uliftForPresentationFunctor.{u, v, w, w, max u v w}) :=
  ShortComplex.isoMk (homUnitEvaluationULiftIso X k i e hE) (homUnitEvaluationULiftIso X k n e hE)
    (homUnitEvaluationULiftIso X k j e hE) (homUnitEvaluationULift_d X k i n hi e hd).symm
    (homUnitEvaluationULift_d X k n j hj e hd).symm

end AlgebraicGeometry.RingedSite

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/InternalHomUnitSource.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; docstrings; shorter proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.InternalHom.Bifunctor
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexTerms
public import Preliminaries.CohomologyOnSites.InternalHom.TermwiseSplitShortExact
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexOfAStrictlyPerfectComplex
public import Preliminaries.SitesAndSheaves.GlobalSections
public import Preliminaries.Tags.StacksAttribute

/-!
# The internal Hom complex out of the structure sheaf in one degree

Let `(C, O)` be a ringed site and `E` a complex of `O`-modules whose only term is `E^k ≅ O`, for
example `O[-k]`. The evaluation at the section `1` gives isomorphisms `SheafHom(E, F)^n ≅ F^{k+n}`
that are natural in `F` and compatible with the differentials. So `SheafHom(E, -)` preserves
quasi-isomorphisms.

## Main definitions

* `AlgebraicGeometry.RingedSite.homUnitEvaluation`: the evaluation.
* `AlgebraicGeometry.RingedSite.homUnitEvaluationIso`: the isomorphism.

## Main results

* `AlgebraicGeometry.RingedSite.homMap_quasiIso_of_unit`

## References

* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
* [Stacks Project, Tag 08JH](https://stacks.math.columbia.edu/tag/08JH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})

/-- Let `E` be a complex whose only term is `E^k`. A cochain of degree `n` from `E` to `F` is a
morphism `E^k ⟶ F^{k+n}`. -/
private def cochainSingleSourceEquiv {A : Type*} [Category A] [Preadditive A]
    (E F : CochainComplex A ℤ) (k n : ℤ) (hE : ∀ p, p ≠ k → IsZero (E.X p)) :
    Cochain E F n ≃ (E.X k ⟶ F.X (k + n)) where
  toFun c := c.v k (k + n) rfl
  invFun f := Cochain.single f n
  left_inv c := by
    ext p q hpq
    by_cases hp : p = k
    · subst p
      subst q
      simp
    · exact (hE p hp).eq_of_src _ _
  right_inv f := Cochain.single_v f n rfl

variable {E F : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}

/-- The cochain on `U` that a section of `SheafHom(E, F)^n` over `U` gives. -/
abbrev sectionCochain {n : ℤ} {U : X.C} (s : ((sheafHomComplex X E F).obj.X n).val.obj (op U)) :
    Cochain (restrictComplex X E U) (restrictComplex X F U) n :=
  AddCommGrpCat.Hom.hom (((sheafHomComplex X E F).sectionsIso U).hom.f n) s

variable {X} in
/-- The section over `U` that corresponds to `1` under an isomorphism `A ≅ O`. -/
abbrev unitSection {A : SheafOfModules.{u} (ringSheaf X.O)}
    (e : A ≅ SheafOfModules.unit (ringSheaf X.O)) (U : X.Cᵒᵖ) : A.val.obj U :=
  e.inv.val.app U (1 : (ringSheaf X.O).obj.obj U)

variable {X} in
/-- The sections that correspond to `1` are restrictions of each other. -/
lemma map_unitSection {A : SheafOfModules.{u} (ringSheaf X.O)}
    (e : A ≅ SheafOfModules.unit (ringSheaf X.O)) {U V : X.Cᵒᵖ} (f : U ⟶ V) :
    A.val.map f (unitSection e U) = unitSection e V :=
  (A.unitHomEquiv e.inv).property f

/-- The value of the component `E^k|_U ⟶ F^{k+n}|_U` of a section at a section over `U` is
compatible with restrictions. -/
lemma sectionCochain_v_map {n k : ℤ} {U V : X.Cᵒᵖ} (f : U ⟶ V)
    (s : ((sheafHomComplex X E F).obj.X n).val.obj U) (x : (E.X k).val.obj U) :
    ((sectionCochain X (E := E) (F := F) (n := n) (U := V.unop)
      (((sheafHomComplex X E F).obj.X n).val.map f s)).v k (k + n) rfl).val.app
        (op (Over.mk (𝟙 V.unop))) ((E.X k).val.map f x) =
      (F.X (k + n)).val.map f
        (((sectionCochain X s).v k (k + n) rfl).val.app (op (Over.mk (𝟙 U.unop))) x) := by
  have h₁ := PresheafOfModules.naturality_apply ((sectionCochain X s).v k (k + n) rfl).val
    (Over.homMk (U := Over.mk f.unop) (V := Over.mk (𝟙 U.unop)) f.unop (by simp)).op x
  have h₂ := (sheafHomComplex X E F).restrict_natural f.unop n k (k + n) rfl s (𝟙 V.unop)
    ((E.X k).val.map f x)
  rw [Category.id_comp] at h₂
  exact h₂.symm.trans h₁

/-- Let `E^k ≅ O`. The morphism `SheafHom(E, F)^n ⟶ F^{k+n}` that evaluates the component
`E^k ⟶ F^{k+n}` at the section of `E^k` that corresponds to `1`. -/
def homUnitEvaluation (k n : ℤ) (e : E.X k ≅ SheafOfModules.unit (ringSheaf X.O)) :
    (sheafHomComplex X E F).obj.X n ⟶ F.X (k + n) where
  val :=
    { app U := ModuleCat.ofHom
        { toFun s := ((sectionCochain X s).v k (k + n) rfl).val.app (op (Over.mk (𝟙 U.unop)))
            (unitSection e U)
          map_add' a b := congrArg
            (fun c : Cochain (restrictComplex X E U.unop) (restrictComplex X F U.unop) n ↦
              (c.v k (k + n) rfl).val.app (op (Over.mk (𝟙 U.unop))) (unitSection e U))
            (map_add (AddCommGrpCat.Hom.hom
                (((sheafHomComplex X E F).sectionsIso U.unop).hom.f n)) a b)
          map_smul' r s := by
            have h := (sheafHomComplex X E F).smul_natural U.unop r n k (k + n) rfl s (𝟙 U.unop)
              (unitSection e U)
            rw [op_id, (ringSheaf X.O).obj.map_id] at h
            exact h }
      naturality {U V} f := ModuleCat.hom_ext (LinearMap.ext fun s ↦
        (congrArg _ (map_unitSection e f).symm).trans (sectionCochain_v_map X f s _)) }

/-- If `E^k ≅ O` is the only term of `E`, then the evaluation is an isomorphism. -/
theorem homUnitEvaluation_isIso (k n : ℤ)
    (e : E.X k ≅ SheafOfModules.unit (ringSheaf X.O))
    (hE : ∀ p, p ≠ k → IsZero (E.X p)) :
    IsIso (homUnitEvaluation X (F := F) k n e) := by
  let t := homUnitEvaluation X (F := F) k n e
  have ht (U : X.Cᵒᵖ) : IsIso (t.val.app U) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    let e₁ := (HomologicalComplex.Hom.isoApp
      ((sheafHomComplex X E F).sectionsIso U.unop) n).addCommGroupIsoToAddEquiv.toEquiv
    let e₂ := cochainSingleSourceEquiv (restrictComplex X E U.unop)
      (restrictComplex X F U.unop) k n
      (fun p hp ↦ (SheafOfModules.overFunctor (ringSheaf X.O) U.unop).map_isZero (hE p hp))
    let e₃ := Iso.homCongr
      ((SheafOfModules.overFunctor (ringSheaf X.O) U.unop).mapIso e)
        (Iso.refl ((F.X (k + n)).over U.unop))
    exact ((e₁.trans e₂).trans (e₃.trans (unitOverHomEquiv X (F.X (k + n)) U.unop))).bijective
  have : IsIso ((SheafOfModules.forget (ringSheaf X.O)).map t) :=
    (PresheafOfModules.isoMk (fun U ↦ asIso (t.val.app U))
      fun _ _ g ↦ t.val.naturality g).isIso_hom
  have := (SheafOfModules.fullyFaithfulForget.{u} (ringSheaf X.O)).reflectsIsomorphisms
  exact isIso_of_reflects_iso t (SheafOfModules.forget (ringSheaf X.O))

/-- If `d^k = 0` in `E`, then the evaluation is compatible with the differentials. -/
theorem homUnitEvaluation_d (k n m : ℤ) (hnm : n + 1 = m)
    (e : E.X k ≅ SheafOfModules.unit (ringSheaf X.O))
    (hd : E.d k (k + 1) = 0) :
    (sheafHomComplex X E F).obj.d n m ≫ homUnitEvaluation X (F := F) k m e =
      homUnitEvaluation X (F := F) k n e ≫ F.d (k + n) (k + m) := by
  ext U s
  have hs : sectionCochain X (((sheafHomComplex X E F).obj.d n m).val.app U s) =
      δ n m (sectionCochain X s) :=
    (congrArg (fun z ↦ AddCommGrpCat.Hom.hom z s)
      (((sheafHomComplex X E F).sectionsIso U.unop).hom.comm n m)).symm
  have hd' : (restrictComplex X E U.unop).d k (k + 1) = 0 :=
    (congrArg _ hd).trans (Functor.map_zero (SheafOfModules.overFunctor (ringSheaf X.O) U.unop) _ _)
  have hv : (δ n m (sectionCochain X s)).v k (k + m) rfl =
      (sectionCochain X s).v k (k + n) rfl ≫ (restrictComplex X F U.unop).d (k + n) (k + m) := by
    rw [δ_v n m hnm _ k (k + m) rfl (k + n) (k + 1) (by lia) rfl, hd', zero_comp, smul_zero,
      add_zero]
  exact congrArg (fun φ : (restrictComplex X E U.unop).X k ⟶ _ ↦
    φ.val.app (op (Over.mk (𝟙 U.unop))) (unitSection e U))
      ((congrArg (fun c : Cochain _ _ m ↦ c.v k (k + m) rfl) hs).trans hv)

/-- The evaluation is natural in `F`. -/
theorem homUnitEvaluation_naturality
    {G : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (f : F ⟶ G) (k n : ℤ)
    (e : E.X k ≅ SheafOfModules.unit (ringSheaf X.O)) :
    (homMap X (𝟙 E) f).f n ≫ homUnitEvaluation X (F := G) k n e =
      homUnitEvaluation X (F := F) k n e ≫ f.f (k + n) := by
  ext U s
  exact congrArg (fun φ : (restrictComplex X E U.unop).X k ⟶ _ ↦
    φ.val.app (op (Over.mk (𝟙 U.unop))) (unitSection e U))
      (sectionsIso_homMap_v X (𝟙 E) f U.unop n k (k + n) rfl s)

/-- The isomorphism `SheafHom(E, F)^n ≅ F^{k+n}` if `E^k ≅ O` is the only term of `E`. -/
def homUnitEvaluationIso (k n : ℤ)
    (e : E.X k ≅ SheafOfModules.unit (ringSheaf X.O))
    (hE : ∀ p, p ≠ k → IsZero (E.X p)) :
    (sheafHomComplex X E F).obj.X n ≅ F.X (k + n) :=
  @asIso _ _ _ _ (homUnitEvaluation X (F := F) k n e) (homUnitEvaluation_isIso X k n e hE)

/-- The three-term parts of `SheafHom(E, F)` are those of `F`, shifted by `k`. -/
def homUnitShortComplexIso (k i n j : ℤ) (hi : i + 1 = n) (hj : n + 1 = j)
    (e : E.X k ≅ SheafOfModules.unit (ringSheaf X.O))
    (hd : E.d k (k + 1) = 0) (hE : ∀ p, p ≠ k → IsZero (E.X p)) :
    ((sheafHomComplex X E F).obj.sc' i n j) ≅ F.sc' (k + i) (k + n) (k + j) :=
  ShortComplex.isoMk (homUnitEvaluationIso X k i e hE) (homUnitEvaluationIso X k n e hE)
    (homUnitEvaluationIso X k j e hE)
    (homUnitEvaluation_d X k i n hi e hd).symm
    (homUnitEvaluation_d X k n j hj e hd).symm

/-- Let `E^k ≅ O` be the only term of `E`, and let `F ⟶ G` be a quasi-isomorphism. Then
`SheafHom(E, F) ⟶ SheafHom(E, G)` is a quasi-isomorphism. -/
theorem homMap_quasiIso_of_unit
    {G : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (f : F ⟶ G) [QuasiIso f] (k : ℤ)
    (e : E.X k ≅ SheafOfModules.unit (ringSheaf X.O))
    (hd : E.d k (k + 1) = 0) (hE : ∀ p, p ≠ k → IsZero (E.X p)) :
    QuasiIso (homMap X (𝟙 E) f) := by
  refine ⟨fun n ↦ ?_⟩
  rw [quasiIsoAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)]
  have hf : ShortComplex.QuasiIso
      ((HomologicalComplex.shortComplexFunctor' _ _ (k + (n - 1)) (k + n)
        (k + (n + 1))).map f) :=
    (quasiIsoAt_iff' f (k + (n - 1)) (k + n) (k + (n + 1))
      (by simp; lia) (by simp; lia)).1 inferInstance
  refine (ShortComplex.quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk
    (homUnitShortComplexIso X (F := F) k (n - 1) n (n + 1) (by lia) rfl e hd hE)
    (homUnitShortComplexIso X (F := G) k (n - 1) n (n + 1) (by lia) rfl e hd hE) ?_)).2 hf
  exact ShortComplex.hom_ext _ _ (homUnitEvaluation_naturality X f k (n - 1) e).symm
    (homUnitEvaluation_naturality X f k n e).symm
    (homUnitEvaluation_naturality X f k (n + 1) e).symm

end AlgebraicGeometry.RingedSite

end

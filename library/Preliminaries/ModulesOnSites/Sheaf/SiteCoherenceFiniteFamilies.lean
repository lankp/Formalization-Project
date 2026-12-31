/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SiteCoherenceFiniteFamilies.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; corrected; reduced to the
declarations that this library needs; names of modules, docstrings. It was changed by Pat Lank in
2026.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceSums
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Finite direct sums of coherent sheaves of modules

## References

* [Stacks Project, Tag 01BY](https://stacks.math.columbia.edu/tag/01BY)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.SheafOfModules

universe u v w m

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- A section of a zero sheaf of modules is zero. -/
theorem eq_zero_of_isZero {Z : SheafOfModules.{m} R} (hZ : IsZero Z) (X : Cᵒᵖ)
    (x : Z.val.obj X) : x = 0 := by
  have h : (𝟙 Z : Z ⟶ Z).val.app X x = (0 : Z ⟶ Z).val.app X x := by
    rw [hZ.eq_of_src (𝟙 Z) 0]
  have h0 : (0 : Z ⟶ Z).val.app X x = 0 := by
    change (0 : Z.val ⟶ Z.val).app X x = 0
    simp
  simpa [h0] using h

/-- The objects of a site cover the final object. -/
private theorem coversTop_id (J : GrothendieckTopology C) : J.CoversTop (id : C → C) := fun X ↦
  J.covering_of_eq_top (Sieve.id_mem_iff_eq_top.mp
    ((Sieve.mem_ofObjects_iff (id : C → C) (𝟙 X)).2 ⟨X, ⟨𝟙 X⟩⟩))

/-- The presheaf of a zero sheaf of modules is of finite type. -/
theorem isFiniteType_presheaf_of_isZero {Z : SheafOfModules.{m} R} (hZ : IsZero Z) :
    PresheafOfModules.IsFiniteType J Z.val := by
  refine isFiniteType_presheaf_of_coversTop id (coversTop_id J) (fun W ↦ ⟨0, Fin.elim0, ?_⟩)
  intro V f t
  refine ⟨⊤, J.top_mem V, fun W' g _ ↦ ⟨Fin.elim0, ?_⟩⟩
  exact (Finset.sum_empty).trans (eq_zero_of_isZero hZ _ _).symm

/-- Every tuple of coefficients is a relation among sections of a zero sheaf. -/
private def zeroRelation {Z : SheafOfModules.{m} R} (hZ : IsZero Z) {U : C} {n : ℕ}
    (s : Fin n → Z.val.obj (op U)) (V : (Over U)ᵒᵖ)
    (a : Fin n → R.obj.obj (op V.unop.left)) :
    (PresheafOfModules.relations Z.val s).obj V :=
  ⟨a, eq_zero_of_isZero hZ _ _⟩

private theorem zeroRelation_val {Z : SheafOfModules.{m} R} (hZ : IsZero Z) {U : C} {n : ℕ}
    (s : Fin n → Z.val.obj (op U)) (V : (Over U)ᵒᵖ)
    (a : Fin n → R.obj.obj (op V.unop.left)) (j : Fin n) :
    (zeroRelation hZ s V a).val j = a j := rfl

/-- The relations among sections of a zero sheaf of modules form a presheaf of finite type. -/
theorem isFiniteType_relations_of_isZero {Z : SheafOfModules.{m} R} (hZ : IsZero Z) (U : C)
    (n : ℕ) (s : Fin n → Z.val.obj (op U)) :
    PresheafOfModules.IsFiniteType (J.over U) (PresheafOfModules.relations Z.val s) := by
  classical
  refine isFiniteType_presheaf_of_coversTop id (coversTop_id _) fun W ↦ ?_
  refine ⟨n, fun l ↦ zeroRelation hZ s _ (Pi.single l 1), fun V f x ↦ ?_⟩
  refine ⟨⊤, (J.over U).top_mem V, fun W' g _ ↦ ?_⟩
  obtain ⟨xv, hxv⟩ := x
  refine ⟨fun l ↦ R.obj.map g.left.op (xv l), Subtype.ext (funext fun j ↦ ?_)⟩
  rw [relations_coe_sum]
  refine (Finset.sum_eq_single j (fun l _ hlj ↦ ?_)
    (fun hj ↦ absurd (Finset.mem_univ j) hj)).trans ?_
  · rw [relations_coe_restrict, zeroRelation_val, Pi.single_eq_of_ne (Ne.symm hlj), map_zero,
      mul_zero]
  · rw [relations_coe_restrict, zeroRelation_val, Pi.single_eq_same, map_one]
    exact (mul_one ..)

/-- A zero sheaf of modules is coherent. -/
theorem isCoherentOnSite_zero {Z : SheafOfModules.{m} R} (hZ : IsZero Z) :
    SheafOfModules.IsCoherentOnSite Z :=
  .mk' (isFiniteType_presheaf_of_isZero hZ) (isFiniteType_relations_of_isZero hZ)

/-- Sheaves of modules have finite coproducts. -/
private theorem hasColimitsOfShape_discrete_fin [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] (n : ℕ) :
    HasColimitsOfShape (Discrete (Fin n)) (SheafOfModules.{w} R) :=
  have : HasColimitsOfShape (Discrete (Fin n)) (PresheafOfModules.{w} R.obj) :=
    PresheafOfModules.hasColimitsOfShape _ _
  SheafOfModules.instHasColimitsOfShapeOfPresheafOfModulesObjFunctorOppositeRingCatIsSheaf _ _

/-- Finite families of sheaves of modules have a coproduct. -/
theorem hasCoproduct_fin [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] {n : ℕ} (M : Fin n → SheafOfModules.{w} R) :
    HasCoproduct M :=
  have := hasColimitsOfShape_discrete_fin (R := R) n
  inferInstance

attribute [local instance] hasCoproduct_fin

section Coproducts

variable [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The projection of `∐ M` to `M 0`. -/
private noncomputable def splitFst {n : ℕ} (M : Fin (n + 1) → SheafOfModules.{w} R) :
    (∐ M) ⟶ M 0 :=
  Sigma.desc (Fin.cases (𝟙 (M 0)) (fun k ↦ (0 : M k.succ ⟶ M 0)))

/-- The projection of `∐ M` to the coproduct of the other summands. -/
private noncomputable def splitSnd {n : ℕ} (M : Fin (n + 1) → SheafOfModules.{w} R) :
    (∐ M) ⟶ ∐ (fun k : Fin n ↦ M k.succ) :=
  Sigma.desc (Fin.cases 0 (fun k ↦ Sigma.ι (fun k : Fin n ↦ M k.succ) k))

/-- The inclusion of the coproduct of the other summands in `∐ M`. -/
private noncomputable def splitInr {n : ℕ} (M : Fin (n + 1) → SheafOfModules.{w} R) :
    (∐ fun k : Fin n ↦ M k.succ) ⟶ ∐ M :=
  Sigma.desc (fun k ↦ Sigma.ι M k.succ)

/-- The projections and inclusions of the decomposition of `∐ M` add up to the identity. -/
private theorem splitTotal {n : ℕ} (M : Fin (n + 1) → SheafOfModules.{w} R) :
    splitFst M ≫ Sigma.ι M 0 + splitSnd M ≫ splitInr M = 𝟙 _ := by
  refine Sigma.hom_ext _ _ fun j ↦ ?_
  rw [Preadditive.comp_add, Category.comp_id]
  refine Fin.cases ?_ ?_ j
  · simp [splitFst, splitSnd]
  · intro k
    simp [splitFst, splitSnd, splitInr]

/-- A finite direct sum of coherent sheaves of modules is coherent, indexed by `Fin n`. -/
@[ega "0 5.3.2" "more general"]
theorem isCoherentOnSite_coprodFin : ∀ (n : ℕ) (M : Fin n → SheafOfModules.{w} R),
    (∀ i, SheafOfModules.IsCoherentOnSite (M i)) →
      SheafOfModules.IsCoherentOnSite (∐ M)
  | 0, _, _ => isCoherentOnSite_zero (by
      rw [IsZero.iff_id_eq_zero]
      exact Sigma.hom_ext _ _ fun j ↦ j.elim0)
  | n + 1, M, hM =>
      isCoherentOnSite_of_split (splitFst M) (splitSnd M) (Sigma.ι M 0) (splitInr M)
        (fun X x ↦ by
          let ev : ((∐ M) ⟶ (∐ M)) →+ (∐ M).val.obj X :=
            { toFun := fun f ↦ f.val.app X x
              map_zero' := rfl
              map_add' := fun _ _ ↦ rfl }
          exact (map_add ev (splitFst M ≫ Sigma.ι M 0) (splitSnd M ≫ splitInr M)).symm.trans
            (congrArg ev (splitTotal M)))
        (hM 0) (isCoherentOnSite_coprodFin n (fun k ↦ M k.succ) fun k ↦ hM k.succ)

/-- A finite direct sum of coherent sheaves of modules is coherent. -/
theorem isCoherentOnSite_sigma {I : Type*} [Finite I] (M : I → SheafOfModules.{w} R)
    [HasCoproduct M] (hM : ∀ i, SheafOfModules.IsCoherentOnSite (M i)) :
    SheafOfModules.IsCoherentOnSite (∐ M) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  exact isCoherentOnSite_of_iso
    (Sigma.whiskerEquiv e.symm (fun k ↦ Iso.refl (M (e.symm k))))
    (isCoherentOnSite_coprodFin n (fun k ↦ M (e.symm k)) fun k ↦ hM _)

end Coproducts

end DCAG.SheafOfModules

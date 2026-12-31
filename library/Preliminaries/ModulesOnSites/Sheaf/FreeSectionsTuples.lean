/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FreeSectionsTuples.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite

/-!
# The sections of a finite free sheaf of modules

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.SheafOfModules

universe u v w w' m m'

section Transport

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Let `M` and `N` be presheaves of modules over isomorphic presheaves of rings. If `M ≅ N`
compatibly and `M` is of finite type, then so is `N`. -/
theorem isFiniteType_of_sectionwiseEquiv
    {R : Cᵒᵖ ⥤ RingCat.{w}} {S : Cᵒᵖ ⥤ RingCat.{w'}}
    {M : PresheafOfModules.{m} R} {N : PresheafOfModules.{m'} S}
    (eR : ∀ V, R.obj V ≃+* S.obj V) (e : ∀ V, M.obj V ≃+ N.obj V)
    (he : ∀ V (a : R.obj V) (x : M.obj V), e V (a • x) = eR V a • e V x)
    (hn : ∀ {V W} (f : V ⟶ W) (x : M.obj V),
      e W (M.restrictₛₗ f x) = N.restrictₛₗ f (e V x))
    (h : PresheafOfModules.IsFiniteType J M) : PresheafOfModules.IsFiniteType J N := by
  obtain ⟨I, U, hU, hg⟩ := h.exists_generators
  refine ⟨I, U, hU, ?_⟩
  intro i
  obtain ⟨n, s, hs⟩ := hg i
  refine ⟨n, fun j ↦ e (op (U i)) (s j), ?_⟩
  intro V f t
  obtain ⟨T, hT, ht⟩ := hs V f ((e (op V)).symm t)
  refine ⟨T, hT, ?_⟩
  intro W g hgW
  obtain ⟨a, ha⟩ := ht W g hgW
  refine ⟨fun j ↦ eR (op W) (a j), ?_⟩
  have h' := congrArg (e (op W)) ha
  simpa only [map_sum, he, hn, AddEquiv.apply_symm_apply] using h'

end Transport

section FreeSections

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- The functor of sections over an object is additive. -/
theorem sheafEvaluation_additive (R : Sheaf J RingCat.{w}) (V : Cᵒᵖ) :
    (_root_.SheafOfModules.evaluation R V).Additive :=
  inferInstanceAs ((_root_.SheafOfModules.forget R) ⋙
    PresheafOfModules.evaluation R.obj V).Additive

attribute [local instance] sheafEvaluation_additive

/-- The inclusions of `A` in the module `A^I`. -/
noncomputable abbrev finFreeCofan (A : Type w) [Ring A] (I : Type w) [Fintype I]
    [DecidableEq I] : Cofan (fun _ : I ↦ ModuleCat.of A A) :=
  Cofan.mk (ModuleCat.of A (I → A))
    (fun i ↦ ModuleCat.ofHom (LinearMap.single A (fun _ : I ↦ A) i))

/-- The module `A^I` is the coproduct of copies of `A`, for a finite `I`. -/
noncomputable def isColimitFinFreeCofan (A : Type w) [Ring A] (I : Type w) [Fintype I]
    [DecidableEq I] : IsColimit (finFreeCofan A I) := by
  refine Cofan.IsColimit.mk _ (fun s ↦ ModuleCat.ofHom
    (Fintype.linearCombination A (fun i ↦ s.inj i 1))) ?_ ?_
  · intro s i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change (∑ j, Pi.single (M := fun _ : I ↦ A) i a j • s.inj j 1) = s.inj i a
    simp only [Pi.single_apply, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    simpa only [smul_eq_mul, mul_one] using (map_smul (s.inj i).hom a (1 : A)).symm
  · intro s mm hm
    ext a
    change mm a = ∑ i, a i • s.inj i 1
    calc
      mm a = mm (∑ i, Pi.single i (a i)) := congrArg mm.hom (Finset.univ_sum_single a).symm
      _ = ∑ i, mm (Pi.single i (a i)) := map_sum mm.hom _ _
      _ = ∑ i, a i • s.inj i 1 := by
        apply Finset.sum_congr rfl
        intro i _
        have hi := ConcreteCategory.congr_hom (hm i) (1 : A)
        change mm (Pi.single i 1) = s.inj i 1 at hi
        rw [← hi, ← map_smul]
        congr 1
        simpa only [smul_eq_mul, mul_one] using
          (Pi.single_smul (f := fun _ : I ↦ A) i (a i) (1 : A))

/-- The sections of the free sheaf on a finite `I` are the coproduct of copies of `R(V)`. -/
noncomputable def isColimitFreeCofanEval
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (I : Type w) [Fintype I] (V : Cᵒᵖ) :
    IsColimit (Cofan.mk ((_root_.SheafOfModules.free (R := R) I).val.obj V)
      (fun i ↦ (_root_.SheafOfModules.evaluation R V).map
        (_root_.SheafOfModules.ιFree (I := I) i))) :=
  (Cofan.isColimitMapCoconeEquiv (_root_.SheafOfModules.evaluation R V)
    (fun _ : I ↦ _root_.SheafOfModules.unit R) (_root_.SheafOfModules.freeCofan I))
      (isColimitOfPreserves (_root_.SheafOfModules.evaluation R V)
        (_root_.SheafOfModules.isColimitFreeCofan I))

/-- The sections of the free sheaf on a finite `I` are the tuples in `R(V)^I`. -/
noncomputable def freeSectionsIso
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (I : Type w) [Fintype I] [DecidableEq I] (V : Cᵒᵖ) :
    ModuleCat.of (R.obj.obj V) (I → R.obj.obj V) ≅
      (_root_.SheafOfModules.free (R := R) I).val.obj V :=
  (isColimitFinFreeCofan (R.obj.obj V) I).coconePointUniqueUpToIso
    (isColimitFreeCofanEval (R := R) I V)

/-- `freeSectionsIso` sends a tuple `a` to `∑ i, a i • e_i`. -/
theorem freeSectionsIso_hom_apply
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (I : Type w) [Fintype I] [DecidableEq I] (V : Cᵒᵖ) (a : I → R.obj.obj V) :
    (freeSectionsIso (R := R) I V).hom a =
      ∑ i, SMul.smul (M := R.obj.obj V)
        (α := (_root_.SheafOfModules.free (R := R) I).val.obj V)
        (a i) ((_root_.SheafOfModules.freeSection (R := R) i).val V) := by
  have key : ∀ (i : I) (b : R.obj.obj V),
      (freeSectionsIso (R := R) I V).hom (Pi.single i b) =
        SMul.smul (M := R.obj.obj V)
          (α := (_root_.SheafOfModules.free (R := R) I).val.obj V) b
          ((_root_.SheafOfModules.freeSection (R := R) (I := I) i).val V) := by
    intro i b
    have h := ConcreteCategory.congr_hom
      ((isColimitFinFreeCofan (R.obj.obj V) I).comp_coconePointUniqueUpToIso_hom
        (isColimitFreeCofanEval (R := R) I V) ⟨i⟩) b
    change (freeSectionsIso (R := R) I V).hom (Pi.single i b) =
      (_root_.SheafOfModules.ιFree (R := R) (I := I) i).val.app V b at h
    refine h.trans ?_
    refine Eq.trans ?_ (map_smul
      ((_root_.SheafOfModules.ιFree (R := R) (I := I) i).val.app V).hom b
      (1 : R.obj.obj V))
    exact congrArg _ (by simp)
  calc (freeSectionsIso (R := R) I V).hom a
      = (freeSectionsIso (R := R) I V).hom (∑ i, Pi.single i (a i)) :=
        congrArg (fun z ↦ (freeSectionsIso (R := R) I V).hom z)
          (Finset.univ_sum_single a).symm
    _ = ∑ i, (freeSectionsIso (R := R) I V).hom (Pi.single i (a i)) :=
        map_sum ((freeSectionsIso (R := R) I V).hom).hom _ _
    _ = _ := Finset.sum_congr rfl (fun i _ ↦ key i (a i))

end FreeSections

end DCAG.SheafOfModules

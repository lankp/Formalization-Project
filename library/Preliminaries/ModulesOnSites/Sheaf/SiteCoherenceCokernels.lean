/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SiteCoherenceCokernels.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; corrected; names of modules,
docstrings. It was changed by Pat Lank in 2026.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeLocality

/-!
# Cokernels of morphisms of coherent sheaves of modules

## References

* [Stacks Project, Tag 01BY](https://stacks.math.columbia.edu/tag/01BY)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.SheafOfModules

universe u v w m

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {S : Cᵒᵖ ⥤ RingCat.{w}}

/-- A morphism of presheaves of modules commutes with restriction. -/
private theorem app_restrictₛₗ {N Q : PresheafOfModules.{m} S} (p : N ⟶ Q) {X Y : Cᵒᵖ}
    (f : X ⟶ Y) (x : N.obj X) :
    p.app Y (N.restrictₛₗ f x) = Q.restrictₛₗ f (p.app X x) :=
  PresheafOfModules.naturality_apply p f x

/-- A relation among lifts and sections of the kernel gives one among the images. -/
private theorem comb_append_eq {N Q : PresheafOfModules.{m} S} (p : N ⟶ Q) (L : N.Submodule)
    (hL : ∀ (X : Cᵒᵖ) (x : N.obj X), x ∈ L.obj X ↔ p.app X x = 0)
    {U : C} {n q : ℕ} (t : Fin n → Q.obj (op U)) (t' : Fin n → N.obj (op U))
    (ht : ∀ j, p.app (op U) (t' j) = t j) (l : Fin q → L.toPresheafOfModules.obj (op U))
    {Y : C} (f : Y ⟶ U) (c : Fin (n + q) → S.obj (op Y))
    (hc : ∑ i, c i • N.restrictₛₗ f.op (Fin.append t' (fun k ↦ (l k).val) i) = 0) :
    ∑ j, c (Fin.castAdd q j) • Q.restrictₛₗ f.op (t j) = 0 := by
  have hzero : ∀ k : Fin q, p.app (op U) ((l k).val) = 0 :=
    fun k ↦ (hL (op U) ((l k).val)).mp (l k).2
  have h := congrArg (fun z ↦ p.app (op Y) z) hc
  simp only [map_sum, map_smul, app_restrictₛₗ p f.op, map_zero] at h
  rw [Fin.sum_univ_add] at h
  simp only [Fin.append_left, Fin.append_right, ht, hzero, map_zero, smul_zero,
    Finset.sum_const_zero, add_zero] at h
  exact h

/-- A relation among the images extends to one among lifts and sections of the kernel. -/
private theorem append_comb_eq_zero {N : PresheafOfModules.{m} S} (L : N.Submodule)
    {U : C} {n q : ℕ} (t' : Fin n → N.obj (op U))
    (l : Fin q → L.toPresheafOfModules.obj (op U))
    {Y Z : C} (e : Y ⟶ U) (k : Z ⟶ Y) (xv : Fin n → S.obj (op Y))
    (b : Fin q → S.obj (op Z))
    (hb : ∑ i, b i • N.restrictₛₗ (k ≫ e).op ((l i).val)
      = N.restrictₛₗ k.op (∑ j, xv j • N.restrictₛₗ e.op (t' j))) :
    ∑ i, Fin.append (fun j ↦ ConcreteCategory.hom (S.map k.op) (xv j)) (fun i ↦ -(b i)) i •
        N.restrictₛₗ (k ≫ e).op (Fin.append t' (fun i ↦ (l i).val) i) = 0 := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [← restrict_sum_smul N e k xv t']
  have h2 : ∑ i, (-(b i)) • N.restrictₛₗ (k ≫ e).op ((l i).val)
      = -(N.restrictₛₗ k.op (∑ j, xv j • N.restrictₛₗ e.op (t' j))) := by
    rw [← hb, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [neg_smul]
  rw [h2, add_neg_cancel]

/-- The morphism from the relations among lifts and sections of the kernel to those among the
images. -/
private noncomputable def relComparison {N Q : PresheafOfModules.{m} S} (p : N ⟶ Q)
    (L : N.Submodule)
    (hL : ∀ (X : Cᵒᵖ) (x : N.obj X), x ∈ L.obj X ↔ p.app X x = 0)
    {U : C} {n q : ℕ} (t : Fin n → Q.obj (op U)) (t' : Fin n → N.obj (op U))
    (ht : ∀ j, p.app (op U) (t' j) = t j) (l : Fin q → L.toPresheafOfModules.obj (op U)) :
    PresheafOfModules.relations N (Fin.append t' (fun k ↦ (l k).val)) ⟶
      PresheafOfModules.relations Q t where
  app X := ModuleCat.ofHom
    { toFun := fun c ↦ ⟨fun j ↦ c.val (Fin.castAdd q j), by
        rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
        refine comb_append_eq p L hL t t' ht l X.unop.hom c.val ?_
        have hc := c.2
        rwa [LinearMap.mem_ker, Fintype.linearCombination_apply] at hc⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  naturality {X Y} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    rfl

/-- A relation among the images lies locally in the image of `relComparison`. -/
private theorem locallyMem_relComparison {N Q : PresheafOfModules.{m} S} (p : N ⟶ Q)
    (L : N.Submodule)
    (hL : ∀ (X : Cᵒᵖ) (x : N.obj X), x ∈ L.obj X ↔ p.app X x = 0)
    {U : C} {n q : ℕ} (t : Fin n → Q.obj (op U)) (t' : Fin n → N.obj (op U))
    (ht : ∀ j, p.app (op U) (t' j) = t j) (l : Fin q → L.toPresheafOfModules.obj (op U))
    (hl : PresheafOfModules.Generates J L.toPresheafOfModules l)
    (Y : Over U) (x : (PresheafOfModules.relations Q t).obj (op Y)) :
    ∃ T : Sieve Y, T ∈ (J.over U) Y ∧ ∀ (Y'' : Over U) (h : Y'' ⟶ Y), T h →
      (PresheafOfModules.relations Q t).restrictₛₗ h.op x ∈
        (imageSubmodule (relComparison p L hL t t' ht l)).obj (op Y'') := by
  obtain ⟨xv, hxv⟩ := x
  have hx : ∑ j, xv j • Q.restrictₛₗ Y.hom.op (t j) = 0 := by
    rwa [LinearMap.mem_ker, Fintype.linearCombination_apply] at hxv
  have hmem : (∑ j, xv j • N.restrictₛₗ Y.hom.op (t' j)) ∈ L.obj (op Y.left) := by
    rw [hL, map_sum]
    simp only [map_smul, app_restrictₛₗ p Y.hom.op, ht]
    exact hx
  obtain ⟨T₀, hT₀, hT₀gen⟩ := hl Y.left Y.hom ⟨_, hmem⟩
  refine ⟨(Sieve.overEquiv Y).symm T₀, J.overEquiv_symm_mem_over Y T₀ hT₀, ?_⟩
  intro Y'' h hh
  rw [Sieve.overEquiv_symm_iff] at hh
  obtain ⟨b, hb⟩ := hT₀gen Y''.left h.left hh
  have hbval : ∑ i, b i • N.restrictₛₗ (h.left ≫ Y.hom).op ((l i).val)
      = N.restrictₛₗ h.left.op (∑ j, xv j • N.restrictₛₗ Y.hom.op (t' j)) := by
    have h0 := congrArg (fun z ↦ L.ι.app (op Y''.left) z) hb
    rw [map_sum] at h0
    simp only [map_smul] at h0
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (Eq.trans h0 ?_)
    · exact congrArg (fun y ↦ b i • y)
        (PresheafOfModules.naturality_apply L.ι (h.left ≫ Y.hom).op (l i)).symm
    · exact PresheafOfModules.naturality_apply L.ι h.left.op ⟨_, hmem⟩
  have hhom : h.left ≫ Y.hom = Y''.hom := Over.w h
  refine ⟨⟨Fin.append (fun j ↦ ConcreteCategory.hom (S.map h.left.op) (xv j))
      (fun k ↦ -(b k)), ?_⟩, ?_⟩
  · rw [LinearMap.mem_ker, Fintype.linearCombination_apply, ← hhom]
    exact append_comb_eq_zero L t' l Y.hom h.left xv b hbval
  · exact Subtype.ext (funext fun j ↦
      Eq.trans (Fin.append_left (fun j ↦ ConcreteCategory.hom (S.map h.left.op) (xv j))
        (fun k ↦ -(b k)) j) (relations_coe_restrict t h.op ⟨xv, hxv⟩ j).symm)

/-- Let `p : N ⟶ Q` have a kernel generated by finitely many sections. If the relations among these
and lifts of the `t j` are of finite type, then so are those among the `t j`. -/
theorem isFiniteType_relations_of_lift {N Q : PresheafOfModules.{m} S} (p : N ⟶ Q)
    (L : N.Submodule)
    (hL : ∀ (X : Cᵒᵖ) (x : N.obj X), x ∈ L.obj X ↔ p.app X x = 0)
    {U : C} {n q : ℕ} (t : Fin n → Q.obj (op U)) (t' : Fin n → N.obj (op U))
    (ht : ∀ j, p.app (op U) (t' j) = t j) (l : Fin q → L.toPresheafOfModules.obj (op U))
    (hl : PresheafOfModules.Generates J L.toPresheafOfModules l)
    (hN : ∀ (V : C) (k : ℕ) (s : Fin k → N.obj (op V)),
      PresheafOfModules.IsFiniteType (J.over V) (PresheafOfModules.relations N s)) :
    PresheafOfModules.IsFiniteType (J.over U) (PresheafOfModules.relations Q t) :=
  isFiniteType_of_locallyMem (imageSubmodule (relComparison p L hL t t' ht l))
    (locallyMem_relComparison p L hL t t' ht l hl)
    (isFiniteType_imageSubmodule _ (hN U (n + q) _))

section Cokernel

variable {R : Sheaf J RingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasSheafify J AddCommGrpCat.{w}]

/-- A section as one of the presheaf of abelian groups. -/
private abbrev abGroupSection {N : PresheafOfModules.{w} R.obj} (X : Cᵒᵖ) (x : N.obj X) :
    ((PresheafOfModules.toPresheaf R.obj).obj N).obj X := x

/-- A section of the target of an epimorphism of sheaves of modules lifts on a covering sieve. -/
theorem exists_cover_preimage_of_epi {M N : SheafOfModules.{w} R} (f : M ⟶ N) [Epi f]
    (V : C) (x : N.val.obj (op V)) :
    ∃ T : Sieve V, T ∈ J V ∧ ∀ (W : C) (g : W ⟶ V), T g →
      ∃ y : M.val.obj (op W), f.val.app (op W) y = N.val.restrictₛₗ g.op x := by
  have hls : Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf R.obj).map f.val) :=
    DCAG.SheafOfModules.EpiMono.isLocallySurjective_of_epi f
  refine ⟨Presheaf.imageSieve ((PresheafOfModules.toPresheaf R.obj).map f.val)
    (abGroupSection (op V) x), Presheaf.imageSieve_mem J _ _, ?_⟩
  intro W g hg
  obtain ⟨y, hy⟩ := hg
  exact ⟨y, hy⟩

/-- The cokernel of a morphism to a sheaf of finite type is of finite type. -/
theorem isFiniteType_presheaf_cokernel {M N : SheafOfModules.{w} R} (φ : M ⟶ N)
    (hN : PresheafOfModules.IsFiniteType J N.val) :
    PresheafOfModules.IsFiniteType J (cokernel φ).val :=
  isFiniteType_of_locallySurjective (cokernel.π φ).val
    (exists_cover_preimage_of_epi (cokernel.π φ)) hN

/-- The image of a morphism from a sheaf of finite type is of finite type. -/
theorem isFiniteType_kerObj_cokernelπ {M N : SheafOfModules.{w} R} (φ : M ⟶ N)
    (hM : PresheafOfModules.IsFiniteType J M.val) :
    PresheafOfModules.IsFiniteType J (SheafOfModules.kerObj (cokernel.π φ)).val := by
  let e : SheafOfModules.kerObj (cokernel.π φ) ≅ kernel (cokernel.π φ) :=
    (SheafOfModules.kerIsLimit (cokernel.π φ)).conePointUniqueUpToIso
      (limit.isLimit (parallelPair (cokernel.π φ) 0))
  have hι : e.hom ≫ kernel.ι (cokernel.π φ) = SheafOfModules.kerIota (cokernel.π φ) :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  have hfac : SheafOfModules.kerLift φ (cokernel.condition φ) ≫ e.hom
      = Abelian.factorThruImage φ := by
    rw [← cancel_mono (kernel.ι (cokernel.π φ)), Category.assoc, hι,
      SheafOfModules.kerLift_comp, kernel.lift_ι]
  have hepi : Epi (SheafOfModules.kerLift φ (cokernel.condition φ)) := by
    have h1 : SheafOfModules.kerLift φ (cokernel.condition φ)
        = Abelian.factorThruImage φ ≫ e.inv := by
      rw [← hfac, Category.assoc, e.hom_inv_id, Category.comp_id]
    rw [h1]
    infer_instance
  exact isFiniteType_of_locallySurjective (SheafOfModules.kerLift φ (cokernel.condition φ)).val
    (exists_cover_preimage_of_epi (SheafOfModules.kerLift φ (cokernel.condition φ))) hM

/-- The cokernel of a morphism of coherent sheaves of modules is coherent. -/
theorem isCoherentOnSite_cokernel {M N : SheafOfModules.{w} R} (φ : M ⟶ N)
    (hM : SheafOfModules.IsCoherentOnSite M) (hN : SheafOfModules.IsCoherentOnSite N) :
    SheafOfModules.IsCoherentOnSite (cokernel φ) := by
  classical
  refine .mk' (isFiniteType_presheaf_cokernel φ hN.isFiniteType) ?_
  intro U n t
  choose Tl hTl hTlift using fun j : Fin n ↦
    exists_cover_preimage_of_epi (cokernel.π φ) U (t j)
  obtain ⟨I, A, hA, hgenL⟩ :=
    (isFiniteType_kerObj_cokernelπ φ hM.isFiniteType).exists_generators
  have hS1 : (Finset.univ.inf Tl) ∈ J U := by
    have hfin : ∀ s : Finset (Fin n), s.inf Tl ∈ J U := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        simpa [Finset.inf_insert, hi] using J.intersection_covering (hTl i) ih
    exact hfin Finset.univ
  refine isFiniteType_relations_of_cover _ t (J.intersection_covering hS1 (hA U)) ?_
  intro V g hg
  have hlift : ∀ j : Fin n, ∃ y : N.val.obj (op V),
      (cokernel.π φ).val.app (op V) y = (cokernel φ).val.restrictₛₗ g.op (t j) := by
    intro j
    have hle : Finset.univ.inf Tl ≤ Tl j := Finset.inf_le (Finset.mem_univ j)
    exact hTlift j V g (hle _ hg.1)
  choose t' ht' using hlift
  obtain ⟨i, ⟨a⟩⟩ := (Sieve.mem_ofObjects_iff A g).mp hg.2
  obtain ⟨q, l, hl⟩ := hgenL i
  exact isFiniteType_relations_of_lift (cokernel.π φ).val
    (SheafOfModules.kerSubmodule (cokernel.π φ)).toSubmodule
    (SheafOfModules.mem_kerSubmodule (cokernel.π φ))
    _ t' ht' (fun k ↦ (SheafOfModules.kerObj (cokernel.π φ)).val.restrictₛₗ a.op (l k))
    (Sectionwise.generates_restrict a l hl) hN.kernel_isFiniteType

end Cokernel

end DCAG.SheafOfModules

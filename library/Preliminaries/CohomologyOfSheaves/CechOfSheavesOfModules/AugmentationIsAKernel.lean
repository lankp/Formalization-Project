/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechOfSheavesOfModules/AugmentationIsAKernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.CechOfSheavesOfModules.InjectiveVanishing
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Čech cohomology of a sheaf of modules in degree zero

For a cover `V = ⋃ i, U i` of an open subset of a space carrying a sheaf of rings, the
augmented module-valued Čech complex

`0 ⟶ Γ(V, ℱ) ⟶ Č⁰(𝒰, ℱ) ⟶ Č¹(𝒰, ℱ)`

of a sheaf of modules `ℱ` is exact: the augmentation is a kernel of the first Čech
differential.  This is the sheaf condition for the cover, and it is the degree-zero clause of
[Stacks, Tag 01EP].

## Main definitions

* `DCAG.Cohomology.CechSheaf.cechAugmentation`: the augmentation `Γ(V, ℱ) ⟶ Č⁰(𝒰, ℱ)`, as a
  morphism of `R(V)`-modules.

## Main results

* `DCAG.Cohomology.CechSheaf.mcomp_cechAugmentation`: its components are the restrictions of
  the given section.
* `DCAG.Cohomology.CechSheaf.injective_cechAugmentation` and
  `DCAG.Cohomology.CechSheaf.exists_cechAugmentation_eq`: separatedness and gluing, in the
  componentwise form the Čech complex presents them.
* `DCAG.Cohomology.CechSheaf.cechAugmentationNatTrans`: **the augmentation is natural in the
  sheaf of modules**, which is what makes the comparison of [Stacks, Tag 0133] functorial.
* `DCAG.Cohomology.CechSheaf.sectionsTerminalFunctorIso`: and its source, sections at the
  terminal object of the slice over `V`, is `SheafOfModules.evaluation` at `V`.

## References

* [Stacks Project, Tag 01EP](https://stacks.math.columbia.edu/tag/01EP)
* [Stacks Project, Tag 01FG](https://stacks.math.columbia.edu/tag/01FG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.CategoryTheory.CechComplex
open DCAG.Cohomology.Basis (res res_id res_res res_zero res_sub res_sum res_zsmul)

universe uX uR uM uI

attribute [local instance] ModuleCat.hasLimitsOfSize
attribute [local instance] AddCommGrpCat.hasLimitsOfSize

namespace DCAG.Cohomology.CechSheaf

noncomputable section

variable {X : Type uX} [TopologicalSpace X]
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{uR}}
  {ι : Type uI} [UnivLE.{uI, uM}]
  (V : Opens X) (U : ι → Opens X) (hU : V = ⨆ i, U i) (I : SheafOfModules.{uM} R)

/-! ### Reindexing tuples of length one -/

omit [UnivLE.{uI, uM}] in
/-- A tuple of length one is the constant tuple at its only value. -/
theorem eq_const_of_fin_one (x : Fin 1 → ι) : x = fun _ ↦ x 0 :=
  funext (Fin.forall_fin_one.2 rfl)

omit [UnivLE.{uI, uM}] in
include hU in
/-- Each member of the cover is contained in the covered open. -/
theorem le_covered (i : ι) : U i ≤ V := by
  rw [hU]; exact le_iSup U i

/-- **A section over `V` in the presentation the Čech complex uses, read as a section of the
underlying abelian sheaf.** -/
def secV (t : ToType ((sectionsPresheaf V I).obj (op (Over.mk (𝟙 V))))) :
    ToType ((abSections I).obj (op V)) := t

/-- The inverse of `secV`, also the identity. -/
def secVInv (t : ToType ((abSections I).obj (op V))) :
    ToType ((sectionsPresheaf V I).obj (op (Over.mk (𝟙 V)))) := t

omit [UnivLE.{uI, uM}] in
/-- `secV` is injective, being the identity. -/
theorem secV_injective : Function.Injective (secV V I) := fun _ _ h ↦ h

omit [UnivLE.{uI, uM}] in
/-- `secV` undoes `secVInv`. -/
@[simp]
theorem secV_secVInv (t : ToType ((abSections I).obj (op V))) : secV V I (secVInv V I t) = t := rfl

/-! ### The augmentation -/

/-- **The augmentation of the module-valued Čech complex**: the map from the sections of `ℱ`
over `V` to the degree-zero term of the Čech complex, given on each factor by restriction.

The source is the sections at the terminal object of the slice over `V`, which is the
presentation the Čech complex itself uses. -/
def cechAugmentation :
    (sectionsPresheaf V I).obj (op (Over.mk (𝟙 V))) ⟶
      ((cechComplexFunctor (coverObject U hU)).obj (sectionsPresheaf V I)).X 0 :=
  lift (coverObject U hU) (sectionsPresheaf V I)
    fun _ ↦ (sectionsPresheaf V I).map (Over.mkIdTerminal.from _).op

/-- The raw component of the augmentation at a tuple is the restriction of the given section to
the open underlying the corresponding product in the slice category. -/
theorem rawcomp_cechAugmentation
    (t : ToType ((sectionsPresheaf V I).obj (op (Over.mk (𝟙 V))))) (x : Fin 1 → ι) :
    rawcomp V U hU I (ConcreteCategory.hom (cechAugmentation V U hU I) t) x =
      res (abSections I)
        (leOfHom (Over.mkIdTerminal.from (inter (coverObject U hU) x)).left) (secV V I t) := by
  rw [rawcomp, cechAugmentation, ← ConcreteCategory.comp_apply]
  exact ConcreteCategory.congr_hom (lift_comp_π (coverObject U hU) (sectionsPresheaf V I) _ x) t

/-- **The components of the augmentation** are the restrictions of the given section to the
opens selected by the tuples. -/
theorem mcomp_cechAugmentation
    (t : ToType ((sectionsPresheaf V I).obj (op (Over.mk (𝟙 V))))) (x : Fin 1 → ι) :
    mcomp V U hU I (ConcreteCategory.hom (cechAugmentation V U hU I) t) x =
      res (abSections I) (V := inter U x) (inter_le_covered (m := 0) V U hU x) (secV V I t) := by
  rw [mcomp, rawcomp_cechAugmentation, res_res]

/-- **The augmentation is a cocycle**, on elements: both terms of the degree-zero differential
are the restriction of the same section over `V`. -/
theorem md_cechAugmentation
    (t : ToType ((sectionsPresheaf V I).obj (op (Over.mk (𝟙 V))))) :
    md V U hU I (ConcreteCategory.hom (cechAugmentation V U hU I) t) = 0 := by
  refine mcech_ext V U hU I _ _ fun y ↦ ?_
  rw [mcomp_md, mcomp_zero, Fin.sum_univ_two]
  simp only [mcomp_cechAugmentation, res_res, Fin.isValue, Fin.val_zero, Fin.val_one, pow_zero,
    pow_one, one_zsmul, neg_one_zsmul]
  exact add_neg_cancel _

/-- The augmentation is a cycle of the Čech complex. -/
theorem cechAugmentation_comp_d :
    cechAugmentation V U hU I ≫
        ((cechComplexFunctor (coverObject U hU)).obj (sectionsPresheaf V I)).d 0 1 = 0 := by
  ext t
  exact md_cechAugmentation V U hU I t

omit [UnivLE.{uI, uM}] in
/-- **A morphism of presheaves acts componentwise on the Čech complex.**  The degree-`n` term is
the product indexed by the tuples, and the induced morphism is the product of the morphisms on
the factors. -/
@[reassoc (attr := simp)]
theorem cech_map_comp_π {C' : Type*} [Category C'] [HasFiniteProducts C'] {κ : Type uM}
    (W : κ → C') {A' : Type*} [Category A'] [Preadditive A'] [HasProducts.{uM} A']
    {P Q : C'ᵒᵖ ⥤ A'} (φ : P ⟶ Q) (n : ℕ) (x : Fin (n + 1) → κ) :
    ((cechComplexFunctor W).map φ).f n ≫ π W Q n x = π W P n x ≫ φ.app (op (inter W x)) :=
  limMap_π _ _

/-! ### The two sheaf axioms, componentwise -/

/-- **Separatedness, componentwise.**  A section over `V` is determined by its restrictions to
the members of the cover, so the augmentation is injective. -/
theorem injective_cechAugmentation :
    Function.Injective (ConcreteCategory.hom (cechAugmentation V U hU I)) := by
  intro t t' h
  refine secV_injective V I
    (Basis.eq_of_res_eq (abSheaf I) U (le_covered V U hU) hU.le _ _ fun i ↦ ?_)
  have h0 := congrArg (fun z ↦ mcomp V U hU I z (fun _ : Fin 1 ↦ i)) h
  simp only [mcomp_cechAugmentation] at h0
  have key : ∀ s : ToType ((sectionsPresheaf V I).obj (op (Over.mk (𝟙 V)))),
      res (abSections I) (le_covered V U hU i) (secV V I s) =
        res (abSections I) (inter_eq_single U fun _ ↦ i).ge
          (res (abSections I) (inter_le_covered (m := 0) V U hU (fun _ ↦ i)) (secV V I s)) :=
    fun s ↦ (res_res _ _ _ (secV V I s)).symm
  rw [key t, key t', h0]

/-- The components of a degree-zero cocycle agree on every open contained in two members of the
cover. -/
private theorem res_mcomp_eq_of_md_eq_zero
    (s : ToType (((cechComplexFunctor (coverObject U hU)).obj (sectionsPresheaf V I)).X 0))
    (hs : md V U hU I s = 0) {i j : ι} {W : Opens X} (h₁ : W ≤ U i) (h₂ : W ≤ U j) :
    res (abSections I) h₁
        (res (abSections I) (inter_eq_single U fun _ ↦ i).ge (mcomp V U hU I s fun _ ↦ i)) =
      res (abSections I) h₂
        (res (abSections I) (inter_eq_single U fun _ ↦ j).ge (mcomp V U hU I s fun _ ↦ j)) := by
  have h0 : ![i, j] ∘ (0 : Fin 2).succAbove = fun _ : Fin 1 ↦ j :=
    funext (Fin.forall_fin_one.2 rfl)
  have h1 : ![i, j] ∘ (1 : Fin 2).succAbove = fun _ : Fin 1 ↦ i :=
    funext (Fin.forall_fin_one.2 rfl)
  have hW : W ≤ inter U ![i, j] := by
    rw [inter_eq_inf U ![i, j]]
    exact le_inf h₁ h₂
  have h := sum_res_mcomp_eq_zero V U hU I s hs ![i, j] hW
  rw [Fin.sum_univ_two] at h
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul,
    neg_one_zsmul] at h
  have hle (i : Fin 2) := hW.trans (FlasqueCech.inter_le_inter U _ i.succAbove)
  rw [res_res, res_res, ← res_mcomp_congr V U hU I s h1 (hle 1),
    ← res_mcomp_congr V U hU I s h0 (hle 0)]
  exact (add_neg_eq_zero.1 h).symm

/-- **Gluing, componentwise.**  A degree-zero cocycle of the Čech complex is the augmentation of
a section over `V`: its components agree on the pairwise intersections, which is exactly the
compatibility the sheaf condition asks for. -/
@[ega "III 1.2.4" "partial"]
theorem exists_cechAugmentation_eq
    (s : ToType (((cechComplexFunctor (coverObject U hU)).obj (sectionsPresheaf V I)).X 0))
    (hs : md V U hU I s = 0) :
    ∃ t, ConcreteCategory.hom (cechAugmentation V U hU I) t = s := by
  set sf : ∀ i : ι, ToType ((abSections I).obj (op (U i))) := fun i ↦
    res (abSections I) (inter_eq_single U fun _ ↦ i).ge (mcomp V U hU I s (fun _ ↦ i)) with hsf
  obtain ⟨t, ht⟩ := Basis.exists_res_eq_of_compatible (abSheaf I) U (le_covered V U hU) hU.le sf
    fun _ _ _ h₁ h₂ ↦ res_mcomp_eq_of_md_eq_zero V U hU I s hs h₁ h₂
  refine ⟨secVInv V I t, mcech_ext V U hU I _ _ fun x ↦ ?_⟩
  have hx : x = fun _ : Fin 1 ↦ x 0 := eq_const_of_fin_one x
  have hle : inter U x ≤ inter U (fun _ : Fin 1 ↦ x 0) := by rw [← hx]
  have hle2 : inter U x ≤ U (x 0) := hle.trans (inter_eq_single U fun _ ↦ x 0).le
  have hta : res (abSections I) (le_covered V U hU (x 0)) (secV V I (secVInv V I t)) =
      sf (x 0) := ht (x 0)
  have e1 : mcomp V U hU I s x =
      res (abSections I) hle (mcomp V U hU I s (fun _ : Fin 1 ↦ x 0)) :=
    (res_id _ _).symm.trans (res_mcomp_congr V U hU I s hx le_rfl hle)
  have e2 : res (abSections I) (inter_le_covered (m := 0) V U hU x) (secV V I (secVInv V I t)) =
      res (abSections I) hle2
        (res (abSections I) (le_covered V U hU (x 0)) (secV V I (secVInv V I t))) :=
    (res_res _ _ _ _).symm
  rw [mcomp_cechAugmentation, e2, hta, hsf, res_res, e1]

/-! ### The augmentation is a kernel of the first differential -/

/-- The augmented complex `Γ(V, ℱ) ⟶ Č⁰(𝒰, ℱ) ⟶ Č¹(𝒰, ℱ)`. -/
def augmentedShortComplex : ShortComplex (ModuleCat.{uM} (SectionRing R V)) :=
  ShortComplex.mk _ _ (cechAugmentation_comp_d V U hU I)

/-- **The augmented Čech complex is exact in degree zero**: this is the sheaf condition for the
cover, through `exists_cechAugmentation_eq`. -/
theorem exact_augmentedShortComplex : (augmentedShortComplex V U hU I).Exact := by
  rw [augmentedShortComplex, ShortComplex.moduleCat_exact_iff]
  intro s hs
  exact exists_cechAugmentation_eq V U hU I s hs

/-- The augmentation is a monomorphism, by separatedness. -/
instance mono_cechAugmentation : Mono (cechAugmentation V U hU I) :=
  (ModuleCat.mono_iff_injective _).2 (injective_cechAugmentation V U hU I)

/-! ### The augmentation as a natural transformation -/

/-- **Sections over `V` in the presentation the Čech complex uses, as a functor of the sheaf of
modules**: the sections of the restriction to the slice over `V`, at the terminal object of that
slice.  This is the source of `cechAugmentation`, functorially. -/
def sectionsTerminalFunctor :
    SheafOfModules.{uM} R ⥤ ModuleCat.{uM} (SectionRing R V) :=
  sectionsPresheafFunctor.{uX, uR, uM} V ⋙
    (evaluation (Over V)ᵒᵖ (ModuleCat.{uM} (SectionRing R V))).obj (op (Over.mk (𝟙 V)))

/-- **A morphism of sheaves of modules, as a morphism of the presheaves of sections on the
slice.** -/
def sectionsPresheafMap {I J : SheafOfModules.{uM} R} (f : I ⟶ J) :
    sectionsPresheaf.{uX, uR, uM} V I ⟶ sectionsPresheaf.{uX, uR, uM} V J :=
  (sectionsPresheafFunctor.{uX, uR, uM} V).map f

/-- **The components of the augmentation**: against the Čech projection at a tuple `x`, the
augmentation is the restriction map to the open selected by `x`. -/
@[reassoc (attr := simp)]
theorem cechAugmentation_comp_π (I : SheafOfModules.{uM} R) (x : Fin 1 → ι) :
    cechAugmentation V U hU I ≫ π (coverObject U hU) (sectionsPresheaf V I) 0 x =
      (sectionsPresheaf V I).map (Over.mkIdTerminal.from (inter (coverObject U hU) x)).op := by
  rw [cechAugmentation, lift_comp_π]

/-- **The augmentation `Γ(V, ℱ) ⟶ Č⁰(𝒰, ℱ)` is natural in the sheaf of modules.** -/
def cechAugmentationNatTrans :
    sectionsTerminalFunctor.{uX, uR, uM} V ⟶
      cechComplexFunctorOfCover.{uX, uR, uM} V U hU ⋙
        HomologicalComplex.eval (ModuleCat.{uM} (SectionRing R V)) (ComplexShape.up ℕ) 0 where
  app I := cechAugmentation V U hU I
  naturality I J f := by
    change (sectionsPresheafMap.{uX, uR, uM} V f).app (op (Over.mk (𝟙 V))) ≫
        cechAugmentation V U hU J =
      cechAugmentation V U hU I ≫
        ((cechComplexFunctor (coverObject U hU)).map (sectionsPresheafMap.{uX, uR, uM} V f)).f 0
    refine hom_ext (coverObject U hU) (sectionsPresheaf V J) (fun x ↦ ?_)
    rw [Category.assoc, cechAugmentation_comp_π, Category.assoc, cech_map_comp_π,
      cechAugmentation_comp_π_assoc]
    exact ((sectionsPresheafMap.{uX, uR, uM} V f).naturality
      (Over.mkIdTerminal.from (inter (coverObject U hU) x)).op).symm

omit [UnivLE.{uI, uM}] in
/-- **The structure ring map out of the terminal object of the slice is the identity.** -/
theorem over_map_terminal_hom_eq_id :
    ((R.over V).obj.map (Over.mkIdTerminal.op.to (op (Over.mk (𝟙 V))))).hom =
      RingHom.id ((R.over V).obj.obj (op (Over.mk (𝟙 V)))) := by
  rw [Over.mkIdTerminal.op.hom_ext (Over.mkIdTerminal.op.to (op (Over.mk (𝟙 V)))) (𝟙 _),
    CategoryTheory.Functor.map_id]
  exact RingCat.hom_id

/-! ### Sections at the terminal object are sections over `V` -/

/-- **Sections at the terminal object of the slice over `V` are sections over `V`.** -/
def sectionsTerminalFunctorIso :
    sectionsTerminalFunctor.{uX, uR, uM} V ≅ SheafOfModules.evaluation.{uM} R (op V) :=
  NatIso.ofComponents
    (fun F ↦ ModuleCat.restrictScalarsId'App _ (over_map_terminal_hom_eq_id.{uX, uR} V)
      ((SheafOfModules.evaluation.{uM} R (op V)).obj F))
    (fun _ ↦ ModuleCat.restrictScalarsId'App_hom_naturality _
      (over_map_terminal_hom_eq_id.{uX, uR} V) _)

end

end DCAG.Cohomology.CechSheaf

end

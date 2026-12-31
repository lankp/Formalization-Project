/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatFiniteFreeSummand.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.Pseudoelements
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Preliminaries.Categories.Functor.Bifunctor
public import Preliminaries.ModulesOnSites.Colimits
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.ModulesOnSites.Sheaf.FlatEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.FreeProjection
public import Preliminaries.ModulesOnSites.Sheaf.OverFiniteFree
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
import Preliminaries.Tags.StacksAttribute

/-!
# Flat sheaves of modules of finite presentation are locally summands of finite free ones

## References

* [Stacks Project, Tag 08FC](https://stacks.math.columbia.edu/tag/08FC)
* [Stacks Project, Tag 08FD](https://stacks.math.columbia.edu/tag/08FD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u v₁ u₁

namespace DCAG.SheafOfModules

attribute [local instance] AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective

/-! ### Splitting a cokernel -/

/-- Let `p : X ⟶ M` be the cokernel of `d`. If `p = g ≫ q` with `d ≫ g = 0`, then `q` has a section.
-/
private lemma exists_section_of_isColimit_cokernelCofork
    {A : Type u} [Category.{v} A] [Preadditive A] {W X M N : A}
    (d : W ⟶ X) (p : X ⟶ M) (hp : d ≫ p = 0)
    (hc : IsColimit (CokernelCofork.ofπ p hp))
    (g : X ⟶ N) (q : N ⟶ M) (hg : d ≫ g = 0) (hgp : g ≫ q = p) :
    ∃ i : M ⟶ N, i ≫ q = 𝟙 M := by
  obtain ⟨i, hi : p ≫ i = g⟩ := CokernelCofork.IsColimit.desc' hc g hg
  have : Epi p := epi_of_isColimit_cofork hc
  exact ⟨i, (cancel_epi p).1 (by simp [reassoc_of% hi, hgp])⟩

/-! ### Morphisms between finite free sheaves of modules and their matrices -/

section FreeMatrix

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The morphism of free sheaves of modules of a matrix. -/
private noncomputable def freeMatrix {I L : Type w} [Fintype I] [Fintype L]
    (A : I → L → (_root_.SheafOfModules.unit R ⟶ _root_.SheafOfModules.unit R)) :
    _root_.SheafOfModules.free (R := R) I ⟶ _root_.SheafOfModules.free (R := R) L :=
  (_root_.SheafOfModules.freeHomEquiv _).symm fun i ↦
    (_root_.SheafOfModules.free (R := R) L).unitHomEquiv
      (∑ l, A i l ≫ _root_.SheafOfModules.ιFree (R := R) l)

/-- The rows of `freeMatrix A` are those of `A`. -/
private lemma ιFree_comp_freeMatrix {I L : Type w} [Fintype I] [Fintype L]
    (A : I → L → (_root_.SheafOfModules.unit R ⟶ _root_.SheafOfModules.unit R)) (i : I) :
    _root_.SheafOfModules.ιFree (R := R) i ≫ freeMatrix A =
      ∑ l, A i l ≫ _root_.SheafOfModules.ιFree (R := R) l := by
  apply (_root_.SheafOfModules.unitHomEquiv
    (_root_.SheafOfModules.free (R := R) L)).injective
  change _root_.SheafOfModules.freeHomEquiv (_root_.SheafOfModules.free (R := R) L)
      (freeMatrix A) i =
    (_root_.SheafOfModules.free (R := R) L).unitHomEquiv
      (∑ l, A i l ≫ _root_.SheafOfModules.ιFree (R := R) l)
  simp [freeMatrix]

/-- Two morphisms from a free sheaf of modules that agree on the generators are equal. -/
private lemma free_hom_ext {I : Type w} {M : _root_.SheafOfModules.{w} R}
    {f g : _root_.SheafOfModules.free (R := R) I ⟶ M}
    (h : ∀ i, _root_.SheafOfModules.ιFree (R := R) i ≫ f =
      _root_.SheafOfModules.ιFree (R := R) i ≫ g) : f = g := by
  apply (_root_.SheafOfModules.freeHomEquiv _).injective
  funext i
  exact congrArg (_root_.SheafOfModules.unitHomEquiv _) (h i)

/-- Two matrices with product zero give morphisms with composition zero. -/
private lemma freeMatrix_comp_eq_zero {I L P : Type w} [Fintype I] [Fintype L] [Fintype P]
    (A : I → L → (_root_.SheafOfModules.unit R ⟶ _root_.SheafOfModules.unit R))
    (B : L → P → (_root_.SheafOfModules.unit R ⟶ _root_.SheafOfModules.unit R))
    (h : ∀ i p, ∑ l, A i l ≫ B l p = 0) :
    freeMatrix A ≫ freeMatrix B = 0 := by
  refine free_hom_ext fun i ↦ ?_
  rw [← Category.assoc, ιFree_comp_freeMatrix, Preadditive.sum_comp, comp_zero]
  simp_rw [Category.assoc, ιFree_comp_freeMatrix, Preadditive.comp_sum]
  rw [Finset.sum_comm]
  simp_rw [← Category.assoc, ← Preadditive.sum_comp, h, zero_comp, Finset.sum_const_zero]

end FreeMatrix

/-! ### Sections over an object as morphisms out of the unit sheaf on the slice -/

section Terminal

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- A section over a terminal object as a global section. -/
private noncomputable def sectionsOfIsTerminal {M : _root_.SheafOfModules.{w} R}
    (T : C) (hT : IsTerminal T) (s : M.val.obj (op T)) : M.sections := by
  refine ⟨fun U ↦ (M.val.presheaf ⋙ forget AddCommGrpCat.{w}).map (hT.from U.unop).op
    (show (M.val.presheaf ⋙ forget AddCommGrpCat.{w}).obj (op T) from s), ?_⟩
  intro U V f
  have h : (M.val.presheaf ⋙ forget AddCommGrpCat.{w}).map (hT.from U.unop).op ≫
      (M.val.presheaf ⋙ forget AddCommGrpCat.{w}).map f.unop.op =
      (M.val.presheaf ⋙ forget AddCommGrpCat.{w}).map (hT.from V.unop).op := by
    rw [← Functor.map_comp, ← op_comp]
    exact congrArg _ (congrArg Quiver.Hom.op (hT.hom_ext _ _))
  exact ConcreteCategory.congr_hom h
    (show (M.val.presheaf ⋙ forget AddCommGrpCat.{w}).obj (op T) from s)

/-- `sectionsOfIsTerminal T hT s` is `s` over `T`. -/
private lemma sectionsOfIsTerminal_val {M : _root_.SheafOfModules.{w} R}
    (T : C) (hT : IsTerminal T) (s : M.val.obj (op T)) :
    (sectionsOfIsTerminal T hT s).val (op T) = s := by
  change (M.val.presheaf ⋙ forget AddCommGrpCat.{w}).map (hT.from T).op
    (show (M.val.presheaf ⋙ forget AddCommGrpCat.{w}).obj (op T) from s) = _
  rw [hT.from_self, op_id]
  exact ConcreteCategory.congr_hom (CategoryTheory.Functor.map_id ..) _

/-- Two morphisms from the unit sheaf that agree over a terminal object are equal. -/
private lemma unitHom_ext_isTerminal {M : _root_.SheafOfModules.{w} R}
    (T : C) (hT : IsTerminal T) {f g : _root_.SheafOfModules.unit R ⟶ M}
    (h : (M.unitHomEquiv f).val (op T) = (M.unitHomEquiv g).val (op T)) : f = g := by
  apply M.unitHomEquiv.injective
  apply Subtype.ext
  funext V
  calc
    (M.unitHomEquiv f).val V =
        (M.val.presheaf ⋙ forget AddCommGrpCat.{w}).map (hT.from V.unop).op
          ((M.unitHomEquiv f).val (op T)) :=
      ((M.unitHomEquiv f).property (hT.from V.unop).op).symm
    _ = _ := congrArg _ h
    _ = _ := (M.unitHomEquiv g).property (hT.from V.unop).op

/-- An endomorphism of the unit sheaf acts on sections by a scalar. -/
private lemma unitHomEquiv_comp_val_smul {M : _root_.SheafOfModules.{w} R}
    (a : _root_.SheafOfModules.unit R ⟶ _root_.SheafOfModules.unit R)
    (g : _root_.SheafOfModules.unit R ⟶ M) (T : Cᵒᵖ)
    (r : R.obj.obj T) (m : M.val.obj T)
    (hr : r = ((_root_.SheafOfModules.unit R).unitHomEquiv a).val T)
    (hm : m = (M.unitHomEquiv g).val T) :
    ((M.unitHomEquiv (a ≫ g)).val T : M.val.obj T) = r • m := by
  have ha : ((a.val.app T).hom (show (_root_.SheafOfModules.unit R).val.obj T from
      (1 : R.obj.obj T)) : R.obj.obj T) = r := hr.symm
  have hg : ((g.val.app T).hom (show (_root_.SheafOfModules.unit R).val.obj T from
      (1 : R.obj.obj T)) : M.val.obj T) = m := hm.symm
  change (g.val.app T).hom ((a.val.app T).hom
    (show (_root_.SheafOfModules.unit R).val.obj T from (1 : R.obj.obj T))) = r • m
  calc
    (g.val.app T).hom ((a.val.app T).hom
          (show (_root_.SheafOfModules.unit R).val.obj T from (1 : R.obj.obj T)))
        = (g.val.app T).hom
            (r • show (_root_.SheafOfModules.unit R).val.obj T from (1 : R.obj.obj T)) := by
      congr 1
      change ((a.val.app T).hom (show (_root_.SheafOfModules.unit R).val.obj T from
        (1 : R.obj.obj T)) : R.obj.obj T) = r * (1 : R.obj.obj T)
      rw [ha, mul_one]
    _ = r • (g.val.app T).hom
            (show (_root_.SheafOfModules.unit R).val.obj T from (1 : R.obj.obj T)) :=
      (g.val.app T).hom.map_smul r _
    _ = r • m := by rw [hg]

/-- The section of a sum of morphisms from the unit sheaf is the sum of the sections. -/
private lemma unitHomEquiv_sum_val {M : _root_.SheafOfModules.{w} R} {I : Type*} [Fintype I]
    (f : I → (_root_.SheafOfModules.unit R ⟶ M)) (T : Cᵒᵖ) :
    (M.unitHomEquiv (∑ i, f i)).val T = ∑ i, (M.unitHomEquiv (f i)).val T := by
  classical
  have hmap (s : Finset I) : (s.sum f).val = s.sum fun i ↦ (f i).val := by
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, _root_.SheafOfModules.add_val, ih]
  have happ (s : Finset I) :
      (s.sum fun i ↦ (f i).val).app T = s.sum fun i ↦ (f i).val.app T := by
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, PresheafOfModules.add_app, ih]
  simp only [_root_.SheafOfModules.unitHomEquiv_apply_coe]
  rw [hmap Finset.univ, happ Finset.univ]
  simp only [ModuleCat.hom_sum]
  calc
    _ = ∑ i, ((f i).val.app T).hom
          (show (_root_.SheafOfModules.unit R).val.obj T from (1 : R.obj.obj T)) :=
      LinearMap.sum_apply Finset.univ (fun i ↦ ((f i).val.app T).hom) _
    _ = ∑ i, (ConcreteCategory.hom ((f i).val.app T)) (1 : R.obj.obj T) :=
      Finset.sum_congr rfl fun i _ ↦ rfl

/-- The morphism `O|_T ⟶ M|_T` of a section over `T`. -/
private noncomputable def moduleHomOfSection {M : _root_.SheafOfModules.{w} R}
    (T : C) (s : M.val.obj (op T)) :
    _root_.SheafOfModules.unit (R.over T) ⟶ M.over T :=
  ((M.over T).unitHomEquiv).symm
    (sectionsOfIsTerminal (Over.mk (𝟙 T)) Over.mkIdTerminal
      (show (M.over T).val.obj (op (Over.mk (𝟙 T))) from s))

/-- The endomorphism of `O|_T` of a section of `O` over `T`. -/
private noncomputable def scalarHomOfSection (R : Sheaf J RingCat.{w}) (T : C)
    (r : R.obj.obj (op T)) :
    _root_.SheafOfModules.unit (R.over T) ⟶ _root_.SheafOfModules.unit (R.over T) :=
  ((_root_.SheafOfModules.unit (R.over T)).unitHomEquiv).symm
    (sectionsOfIsTerminal (Over.mk (𝟙 T)) Over.mkIdTerminal
      (show (_root_.SheafOfModules.unit (R.over T)).val.obj (op (Over.mk (𝟙 T))) from r))

/-- The section of `moduleHomOfSection T s` is `s`. -/
private lemma moduleHomOfSection_val {M : _root_.SheafOfModules.{w} R}
    (T : C) (s : M.val.obj (op T)) :
    ((M.over T).unitHomEquiv (moduleHomOfSection T s)).val (op (Over.mk (𝟙 T))) = s := by
  simpa only [moduleHomOfSection, Equiv.apply_symm_apply] using
    sectionsOfIsTerminal_val (Over.mk (𝟙 T)) Over.mkIdTerminal
      (show (M.over T).val.obj (op (Over.mk (𝟙 T))) from s)

/-- The section of `scalarHomOfSection R T r` is `r`. -/
private lemma scalarHomOfSection_val (R : Sheaf J RingCat.{w}) (T : C)
    (r : R.obj.obj (op T)) :
    ((_root_.SheafOfModules.unit (R.over T)).unitHomEquiv
      (scalarHomOfSection R T r)).val (op (Over.mk (𝟙 T))) = r := by
  simpa only [scalarHomOfSection, Equiv.apply_symm_apply] using
    sectionsOfIsTerminal_val (Over.mk (𝟙 T)) Over.mkIdTerminal
      (show (_root_.SheafOfModules.unit (R.over T)).val.obj (op (Over.mk (𝟙 T))) from r)

/-- The section of the composition for `r` and `m` is `r • m`. -/
private lemma scalarHomOfSection_comp_moduleHomOfSection_val
    {M : _root_.SheafOfModules.{w} R} (T : C) (r : R.obj.obj (op T)) (m : M.val.obj (op T)) :
    ((M.over T).unitHomEquiv
      (scalarHomOfSection R T r ≫ moduleHomOfSection T m)).val
        (op (Over.mk (𝟙 T))) = r • m :=
  unitHomEquiv_comp_val_smul (scalarHomOfSection R T r) (moduleHomOfSection T m)
    (op (Over.mk (𝟙 T))) (show (R.over T).obj.obj (op (Over.mk (𝟙 T))) from r)
    (show (M.over T).val.obj (op (Over.mk (𝟙 T))) from m)
    (scalarHomOfSection_val R T r).symm (moduleHomOfSection_val T m).symm

/-- The section of the composition for `r` and `s` is their product. -/
private lemma scalarHomOfSection_comp_val (R : Sheaf J RingCat.{w}) (T : C)
    (r s : R.obj.obj (op T)) :
    ((_root_.SheafOfModules.unit (R.over T)).unitHomEquiv
      (scalarHomOfSection R T r ≫ scalarHomOfSection R T s)).val
        (op (Over.mk (𝟙 T))) = r * s := by
  refine (unitHomEquiv_comp_val_smul (scalarHomOfSection R T r) (scalarHomOfSection R T s)
    (op (Over.mk (𝟙 T))) (show (R.over T).obj.obj (op (Over.mk (𝟙 T))) from r)
    (show (_root_.SheafOfModules.unit (R.over T)).val.obj (op (Over.mk (𝟙 T))) from s)
    (scalarHomOfSection_val R T r).symm (scalarHomOfSection_val R T s).symm).trans ?_
  change r • s = r * s
  exact smul_eq_mul _ _

/-- The restriction of the endomorphism of `r` is that of the restriction of `r`. -/
private lemma scalarHomOfSection_restrict (R : Sheaf J RingCat.{w}) {V W : C} (f : V ⟶ W)
    (a : _root_.SheafOfModules.unit (R.over W) ⟶ _root_.SheafOfModules.unit (R.over W)) :
    (_root_.SheafOfModules.overMapUnitIso (R := R) f).inv ≫
        (_root_.SheafOfModules.overMap R f).map a ≫
          (_root_.SheafOfModules.overMapUnitIso (R := R) f).hom =
      scalarHomOfSection R V ((R.obj.map f.op).hom
        (show R.obj.obj (op W) from
          ((_root_.SheafOfModules.unit (R.over W)).unitHomEquiv a).val
            (op (Over.mk (𝟙 W))))) := by
  apply unitHom_ext_isTerminal (Over.mk (𝟙 V)) Over.mkIdTerminal
  rw [scalarHomOfSection_val]
  have h := ((_root_.SheafOfModules.unit (R.over W)).unitHomEquiv a).property
    (Over.homMk f (by simp) : Over.mk f ⟶ Over.mk (𝟙 W)).op
  change (a.val.app (op (Over.mk (𝟙 V ≫ f)))).hom (1 : R.obj.obj (op V)) = _
  rw [Category.id_comp]
  exact h.symm

/-- The section of the restriction of a morphism from the unit sheaf is the restriction of its
section. -/
private lemma moduleHom_restrict_val (F : _root_.SheafOfModules.{w} R) {V W : C} (f : V ⟶ W)
    (g : _root_.SheafOfModules.unit (R.over W) ⟶ F.over W) :
    (((_root_.SheafOfModules.overMap R f).obj (F.over W)).unitHomEquiv
      ((_root_.SheafOfModules.overMapUnitIso (R := R) f).inv ≫
        (_root_.SheafOfModules.overMap R f).map g)).val (op (Over.mk (𝟙 V))) =
      (F.val.map f.op).hom
        (show F.val.obj (op W) from
          ((F.over W).unitHomEquiv g).val (op (Over.mk (𝟙 W)))) := by
  have h := (((F.over W).unitHomEquiv g).property
    (Over.homMk f (by simp) : Over.mk f ⟶ Over.mk (𝟙 W)).op).symm
  change (g.val.app (op (Over.mk (𝟙 V ≫ f)))).hom (1 : R.obj.obj (op V)) = _
  rw [Category.id_comp]
  exact h

end Terminal

/-! ### The matrix of a finite presentation -/

section Presentation

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The matrix of a finite presentation. -/
private noncomputable def presentationMatrix {M : _root_.SheafOfModules.{w} R}
    (P : M.Presentation) [Fintype P.generators.I] [Fintype P.relations.I] :
    P.relations.I → P.generators.I →
      (_root_.SheafOfModules.unit R ⟶ _root_.SheafOfModules.unit R) :=
  fun j i ↦ ((kernel P.generators.π).unitHomEquiv.symm (P.relations.s j) ≫
    kernel.ι P.generators.π) ≫ _root_.SheafOfModules.freeProjection (R := R) i

/-- The relations of a finite presentation are the morphism of its matrix. -/
private lemma presentation_relations_eq_freeMatrix {M : _root_.SheafOfModules.{w} R}
    (P : M.Presentation) [Fintype P.generators.I] [Fintype P.relations.I] :
    P.relations.π ≫ kernel.ι P.generators.π = freeMatrix (presentationMatrix P) := by
  refine free_hom_ext fun j ↦ ?_
  rw [← Category.assoc, ιFree_comp_freeMatrix]
  calc
    _ = (_root_.SheafOfModules.unitHomEquiv (kernel P.generators.π)).symm
          (P.relations.s j) ≫ kernel.ι P.generators.π := by
      rw [← _root_.SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply]
      simp [_root_.SheafOfModules.GeneratingSections.π]
    _ = _ := by
      simpa [presentationMatrix] using
        _root_.SheafOfModules.eq_sum_comp_freeProjection_comp_ιFree (R := R)
          ((_root_.SheafOfModules.unitHomEquiv (kernel P.generators.π)).symm
            (P.relations.s j) ≫ kernel.ι P.generators.π)

/-- The matrix of a presentation annihilates the morphisms of the generators. -/
private lemma sum_presentationMatrix_comp_eq_zero {M : _root_.SheafOfModules.{w} R}
    (P : M.Presentation) [Fintype P.generators.I] [Fintype P.relations.I] (j : P.relations.I) :
    ∑ i, presentationMatrix P j i ≫
      _root_.SheafOfModules.ιFree (R := R) i ≫ P.generators.π = 0 := by
  classical
  calc
    _ = (∑ i, presentationMatrix P j i ≫
          _root_.SheafOfModules.ιFree (R := R) i) ≫ P.generators.π := by
      rw [Preadditive.sum_comp]; simp only [Category.assoc]
    _ = _root_.SheafOfModules.ιFree (R := R) j ≫
          (P.relations.π ≫ kernel.ι P.generators.π) ≫ P.generators.π := by
      rw [← Category.assoc, presentation_relations_eq_freeMatrix,
        ιFree_comp_freeMatrix (R := R) (presentationMatrix P) j]
    _ = 0 := by simp

/-- The matrix of a finite presentation annihilates the generators. -/
private lemma presentationMatrix_smul_sum_eq_zero {M : _root_.SheafOfModules.{w} R}
    (P : M.Presentation) [Fintype P.generators.I] [Fintype P.relations.I]
    (j : P.relations.I) (T : Cᵒᵖ) :
    ∑ i, (show R.obj.obj T from ((_root_.SheafOfModules.unit R).unitHomEquiv
        (presentationMatrix P j i)).val T) •
      (show M.val.obj T from (M.unitHomEquiv
        (_root_.SheafOfModules.ιFree (R := R) i ≫ P.generators.π)).val T) = 0 := by
  classical
  have hval := congrArg (fun q ↦ (M.unitHomEquiv q).val T)
    (sum_presentationMatrix_comp_eq_zero P j)
  rw [unitHomEquiv_sum_val] at hval
  have hzero : (M.unitHomEquiv (0 : _root_.SheafOfModules.unit R ⟶ M)).val T = 0 := by
    rw [_root_.SheafOfModules.unitHomEquiv_apply_coe]; rfl
  have hterm (i : P.generators.I) :
      (M.unitHomEquiv (presentationMatrix P j i ≫
        _root_.SheafOfModules.ιFree (R := R) i ≫ P.generators.π)).val T =
        (show R.obj.obj T from ((_root_.SheafOfModules.unit R).unitHomEquiv
          (presentationMatrix P j i)).val T) •
        (show M.val.obj T from (M.unitHomEquiv
          (_root_.SheafOfModules.ιFree (R := R) i ≫ P.generators.π)).val T) := by
    simpa only [Category.assoc] using
      unitHomEquiv_comp_val_smul (presentationMatrix P j i)
        (_root_.SheafOfModules.ιFree (R := R) i ≫ P.generators.π) T
        (show R.obj.obj T from ((_root_.SheafOfModules.unit R).unitHomEquiv
          (presentationMatrix P j i)).val T)
        (show M.val.obj T from (M.unitHomEquiv
          (_root_.SheafOfModules.ιFree (R := R) i ≫ P.generators.π)).val T) rfl rfl
  have hval' : ∑ i, (M.unitHomEquiv
      (presentationMatrix P j i ≫ _root_.SheafOfModules.ιFree (R := R) i ≫
        P.generators.π)).val T = 0 := by
    simpa only [hzero] using hval
  change ∑ i, (show M.val.obj T from (M.unitHomEquiv
    (presentationMatrix P j i ≫ _root_.SheafOfModules.ιFree (R := R) i ≫
      P.generators.π)).val T) = 0 at hval'
  simpa only [hterm] using hval'

/-- The matrix of a finite presentation annihilates the generators, with indices in `Fin`. -/
private lemma presentationMatrix_smul_sum_eq_zero_fin {M : _root_.SheafOfModules.{w} R}
    (P : M.Presentation) [Fintype P.generators.I] [Fintype P.relations.I]
    (j : Fin (Fintype.card P.relations.I)) (T : Cᵒᵖ) :
    ∑ i : Fin (Fintype.card P.generators.I),
        (show R.obj.obj T from ((_root_.SheafOfModules.unit R).unitHomEquiv
          (presentationMatrix P ((Fintype.equivFin P.relations.I).symm j)
            ((Fintype.equivFin P.generators.I).symm i))).val T) •
        (show M.val.obj T from (M.unitHomEquiv
          (_root_.SheafOfModules.ιFree (R := R)
            ((Fintype.equivFin P.generators.I).symm i) ≫ P.generators.π)).val T) = 0 :=
  (Equiv.sum_comp (Fintype.equivFin P.generators.I).symm
    (fun i : P.generators.I ↦
      (show R.obj.obj T from ((_root_.SheafOfModules.unit R).unitHomEquiv
        (presentationMatrix P ((Fintype.equivFin P.relations.I).symm j) i)).val T) •
      (show M.val.obj T from (M.unitHomEquiv
        (_root_.SheafOfModules.ιFree (R := R) i ≫ P.generators.π)).val T))).trans
    (presentationMatrix_smul_sum_eq_zero P ((Fintype.equivFin P.relations.I).symm j) T)

end Presentation

/-! ### Transporting a presentation along a functor -/

section Map

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u₁} [Category.{v₁} D] {K : GrothendieckTopology D}
  {R : Sheaf J RingCat.{w}} {S : Sheaf K RingCat.{w}}
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- An additive functor that preserves the unit sheaf takes the morphism of a matrix to that of its
image. -/
private lemma map_freeMatrix
    (G : _root_.SheafOfModules.{w} R ⥤ _root_.SheafOfModules.{w} S) [G.Additive]
    (η : _root_.SheafOfModules.unit S ≅ G.obj (_root_.SheafOfModules.unit R))
    {I L : Type w} [Fintype I] [Fintype L]
    (A : I → L → (_root_.SheafOfModules.unit R ⟶ _root_.SheafOfModules.unit R)) :
    (_root_.SheafOfModules.mapFreeIso G I η).hom ≫ G.map (freeMatrix A) ≫
        (_root_.SheafOfModules.mapFreeIso G L η).inv =
      freeMatrix (fun i l ↦ η.hom ≫ G.map (A i l) ≫ η.inv) := by
  refine free_hom_ext fun i ↦ ?_
  rw [← Category.assoc, ← Category.assoc, ιFree_comp_freeMatrix]
  calc
    _ = η.hom ≫ G.map (_root_.SheafOfModules.ιFree i ≫ freeMatrix A) ≫
        (_root_.SheafOfModules.mapFreeIso G L η).inv := by
      simp only [← Category.assoc, _root_.SheafOfModules.ιFree_mapFreeIso_hom, G.map_comp]
    _ = η.hom ≫ G.map (∑ l, A i l ≫ _root_.SheafOfModules.ιFree l) ≫
        (_root_.SheafOfModules.mapFreeIso G L η).inv := by rw [ιFree_comp_freeMatrix]
    _ = _ := by
      simp only [G.map_sum, G.map_comp, Preadditive.comp_sum, Preadditive.sum_comp,
        Category.assoc, _root_.SheafOfModules.map_ιFree_mapFreeIso_inv]

/-- Let `G` be an additive functor that preserves finite colimits and the unit sheaf. If the images
of the generators of `M` factor through a finite free sheaf, compatibly with the relations, then
`G(M)` is a direct summand of that sheaf. -/
private lemma exists_retract_free_of_factorization
    (G : _root_.SheafOfModules.{w} R ⥤ _root_.SheafOfModules.{w} S) [G.Additive]
    [PreservesFiniteColimits G]
    (η : _root_.SheafOfModules.unit S ≅ G.obj (_root_.SheafOfModules.unit R))
    {M : _root_.SheafOfModules.{w} R} (P : M.Presentation)
    [Fintype P.generators.I] [Fintype P.relations.I] {L : Type w} [Fintype L]
    (B : L → P.generators.I →
      (_root_.SheafOfModules.unit S ⟶ _root_.SheafOfModules.unit S))
    (t : L → (_root_.SheafOfModules.unit S ⟶ G.obj M))
    (hfac : ∀ i, η.hom ≫ G.map (_root_.SheafOfModules.ιFree i ≫ P.generators.π) =
      ∑ l, B l i ≫ t l)
    (hmat : ∀ l j, ∑ i,
      (η.hom ≫ G.map (presentationMatrix P j i) ≫ η.inv) ≫ B l i = 0) :
    ∃ (i : G.obj M ⟶ _root_.SheafOfModules.free (R := S) L)
      (q : _root_.SheafOfModules.free (R := S) L ⟶ G.obj M), i ≫ q = 𝟙 _ := by
  let eI := _root_.SheafOfModules.mapFreeIso G P.generators.I η
  let eJ := _root_.SheafOfModules.mapFreeIso G P.relations.I η
  let g := eI.inv ≫ freeMatrix (fun i l ↦ B l i)
  let q := (G.obj M).freeHomEquiv.symm (fun l ↦ (G.obj M).unitHomEquiv (t l))
  have hq (l : L) : _root_.SheafOfModules.ιFree l ≫ q = t l := by
    apply (G.obj M).unitHomEquiv.injective
    change (G.obj M).freeHomEquiv q l = _
    simp [q]
  have hgp : g ≫ q = G.map P.generators.π := by
    apply (cancel_epi eI.hom).1
    simp only [g, Category.assoc, Iso.hom_inv_id_assoc]
    refine free_hom_ext fun i ↦ ?_
    rw [← Category.assoc, ιFree_comp_freeMatrix, Preadditive.sum_comp]
    simp only [Category.assoc, hq]
    rw [← hfac i]
    simp only [eI, G.map_comp, ← Category.assoc,
      _root_.SheafOfModules.ιFree_mapFreeIso_hom]
  have hg : G.map (P.relations.π ≫ kernel.ι P.generators.π) ≫ g = 0 := by
    apply (cancel_epi eJ.hom).1
    simp only [comp_zero, g]
    rw [presentation_relations_eq_freeMatrix, ← Category.assoc, ← Category.assoc,
      Category.assoc eJ.hom,
      show eJ.hom ≫ G.map (freeMatrix (presentationMatrix P)) ≫ eI.inv =
        freeMatrix (fun j i ↦ η.hom ≫ G.map (presentationMatrix P j i) ≫ η.inv) from
          map_freeMatrix G η (presentationMatrix P)]
    exact freeMatrix_comp_eq_zero _ _ fun j l ↦ hmat l j
  obtain ⟨i, hi⟩ := exists_section_of_isColimit_cokernelCofork _ _
    (by rw [← G.map_comp]; simp) (CokernelCofork.mapIsColimit _ P.isColimit G) g q hg hgp
  exact ⟨i, q, hi⟩

end Map

/-! ### Restriction along a morphism of the site -/

section Restrict

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ T : C, HasWeakSheafify (J.over T) AddCommGrpCat.{w}]
  [∀ T : C, (J.over T).WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J RingCat.{w}}

/-- Restriction along a morphism of the site preserves finite colimits. -/
private lemma overMap_preservesFiniteColimits {V W : C} (f : V ⟶ W) :
    PreservesFiniteColimits (_root_.SheafOfModules.overMap.{w} R f) :=
  LocalCokernel.overMap_preservesFiniteColimits f

/-- The restriction of a summand of a finite free sheaf is one. -/
private lemma exists_retract_free_over {F : _root_.SheafOfModules.{w} R} {V W : C} (f : V ⟶ W)
    {L : Type w} [Finite L]
    (i : F.over W ⟶ _root_.SheafOfModules.free (R := R.over W) L)
    (r : _root_.SheafOfModules.free (R := R.over W) L ⟶ F.over W)
    (hir : i ≫ r = 𝟙 (F.over W)) :
    ∃ (i' : F.over V ⟶ _root_.SheafOfModules.free (R := R.over V) L)
      (r' : _root_.SheafOfModules.free (R := R.over V) L ⟶ F.over V),
        i' ≫ r' = 𝟙 (F.over V) := by
  let G := _root_.SheafOfModules.overMap R f
  let eM := (_root_.SheafOfModules.overFunctorMap R f).app F
  let eL := _root_.SheafOfModules.mapFreeIso G L
    (_root_.SheafOfModules.overMapUnitIso f).symm
  refine ⟨eM.inv ≫ G.map i ≫ eL.inv, eL.hom ≫ G.map r ≫ eM.hom, ?_⟩
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← G.map_comp_assoc, hir,
    G.map_id, Category.id_comp, Iso.inv_hom_id]

end Restrict

section Local

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [∀ T : C, HasWeakSheafify (J.over T) AddCommGrpCat.{w}]
  [∀ T : C, (J.over T).WEqualsLocallyBijective AddCommGrpCat.{w}]

omit [∀ T : C, HasWeakSheafify (J.over T) AddCommGrpCat.{w}]
  [∀ T : C, (J.over T).WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- If `s` restricts to `∑ k, B k • t k`, then the morphism of `s` restricts to the corresponding
sum of morphisms. -/
private lemma overMap_map_eq_sum_scalarHom_comp (O : Sheaf J CommRingCat.{w})
    {F : _root_.SheafOfModules.{w} (commRingSheafToRingSheaf O)} {V W : C} (f : V ⟶ W)
    (φ : _root_.SheafOfModules.unit ((commRingSheafToRingSheaf O).over W) ⟶ F.over W)
    {L : Type w} [Fintype L] (B : L → (commRingSheafToRingSheaf O).obj.obj (op V))
    (t : L → F.val.obj (op V))
    (h : F.val.map f.op (((F.over W).unitHomEquiv φ).val (op (Over.mk (𝟙 W)))) = ∑ k, B k • t k) :
    (_root_.SheafOfModules.overMapUnitIso (R := commRingSheafToRingSheaf O) f).inv ≫
        (_root_.SheafOfModules.overMap.{w} (commRingSheafToRingSheaf O) f).map φ =
      ∑ k, scalarHomOfSection (commRingSheafToRingSheaf O) V (B k) ≫ moduleHomOfSection V (t k) ≫
        ((_root_.SheafOfModules.overFunctorMap (commRingSheafToRingSheaf O) f).app F).inv := by
  apply unitHom_ext_isTerminal (Over.mk (𝟙 V)) Over.mkIdTerminal
  rw [moduleHom_restrict_val, unitHomEquiv_sum_val]
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  change _ = ((F.over V).unitHomEquiv
    (scalarHomOfSection (commRingSheafToRingSheaf O) V (B k) ≫
      moduleHomOfSection V (t k))).val (op (Over.mk (𝟙 V)))
  exact (scalarHomOfSection_comp_moduleHomOfSection_val V _ _).symm

/-- If `∑ i, B i * a i` vanishes for the restrictions `a i` of the entries of a row of the matrix of
a presentation, then so does the corresponding sum of morphisms. -/
private lemma sum_presentationMatrix_comp_scalarHom_eq_zero (O : Sheaf J CommRingCat.{w})
    {F : _root_.SheafOfModules.{w} (commRingSheafToRingSheaf O)} {V W : C} (f : V ⟶ W)
    (P : (F.over W).Presentation) [Fintype P.generators.I] [Fintype P.relations.I]
    (j : P.relations.I) (B : P.generators.I → (commRingSheafToRingSheaf O).obj.obj (op V))
    (h : ∑ i, B i * ((commRingSheafToRingSheaf O).obj.map f.op).hom
      (((_root_.SheafOfModules.unit ((commRingSheafToRingSheaf O).over W)).unitHomEquiv
        (presentationMatrix P j i)).val (op (Over.mk (𝟙 W)))) = 0) :
    ∑ i, ((_root_.SheafOfModules.overMapUnitIso (R := commRingSheafToRingSheaf O) f).inv ≫
        (_root_.SheafOfModules.overMap.{w} (commRingSheafToRingSheaf O) f).map
          (presentationMatrix P j i) ≫
        (_root_.SheafOfModules.overMapUnitIso (R := commRingSheafToRingSheaf O) f).hom) ≫
      scalarHomOfSection (commRingSheafToRingSheaf O) V (B i) = 0 := by
  apply unitHom_ext_isTerminal (Over.mk (𝟙 V)) Over.mkIdTerminal
  rw [unitHomEquiv_sum_val]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h
  rw [scalarHomOfSection_restrict, scalarHomOfSection_comp_val]
  exact ringSheaf_mul_comm O _ (B i)

private theorem exists_coveringSieve_retract_free_of_presentation_aux1 {C : Type u}
    [Category.{v, u} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
    [∀ (T : C), HasWeakSheafify (J.over T) AddCommGrpCat]
    [∀ (T : C), (J.over T).WEqualsLocallyBijective AddCommGrpCat] {O : Sheaf J CommRingCat}
    {F : _root_.SheafOfModules.{w} (commRingSheafToRingSheaf O)} {W : C}
    {P : (F.over W).Presentation} [Fintype P.generators.I] [Fintype P.relations.I]
    (eI : P.generators.I ≃ Fin (Fintype.card P.generators.I))
    (eJ : P.relations.I ≃ Fin (Fintype.card P.relations.I)) {V : C} {f : V ⟶ W} {l : ℕ}
    {t : Fin l → ↑(F.val.obj (op V))}
    {B : Fin l → Fin (Fintype.card P.generators.I) → ↑((commRingSheafToRingSheaf O).obj.obj (op V))}
    :
    let A : Fin (Fintype.card P.generators.I) → Fin (Fintype.card P.relations.I) →
        (commRingSheafToRingSheaf O).obj.obj (op W) := fun i j ↦
      ((_root_.SheafOfModules.unit ((commRingSheafToRingSheaf O).over W)).unitHomEquiv
        (presentationMatrix P (eJ.symm j) (eI.symm i))).val (op (Over.mk (𝟙 W)))
    let s : Fin (Fintype.card P.generators.I) → F.val.obj (op W) := fun i ↦
      ((F.over W).unitHomEquiv
        (_root_.SheafOfModules.ιFree (eI.symm i) ≫ P.generators.π)).val (op (Over.mk (𝟙 W)))
    (∀ (i : Fin (Fintype.card P.generators.I)),
      (ModuleCat.Hom.hom (F.val.map f.op)) (s i) = ∑ k : Fin l, B k i • t k) →
    (∀ (k : Fin l) (j : Fin (Fintype.card P.relations.I)),
      ∑ i : Fin (Fintype.card P.generators.I),
      B k i * (RingCat.Hom.hom ((commRingSheafToRingSheaf O).obj.map f.op)) (A i j) =
      0) →
    let G := _root_.SheafOfModules.overMap.{w} (commRingSheafToRingSheaf O) f
    ∀ [PreservesFiniteColimits G],
    ∃ (I : Type w),
      Finite I ∧
        ∃ (i : F.over V ⟶ SheafOfModules.free I) (r : SheafOfModules.free I ⟶ F.over V),
          i ≫ r = 𝟙 (F.over V) := by
  intro A s ht hB G _
  let L := ULift.{w} (Fin l)
  let η := (_root_.SheafOfModules.overMapUnitIso
    (R := commRingSheafToRingSheaf O) f).symm
  let ε := (_root_.SheafOfModules.overFunctorMap (commRingSheafToRingSheaf O) f).app F
  let b : L → P.generators.I →
      (_root_.SheafOfModules.unit ((commRingSheafToRingSheaf O).over V) ⟶
        _root_.SheafOfModules.unit ((commRingSheafToRingSheaf O).over V)) :=
    fun k i ↦ scalarHomOfSection (commRingSheafToRingSheaf O) V (B k.down (eI i))
  let t' : L → (_root_.SheafOfModules.unit ((commRingSheafToRingSheaf O).over V) ⟶
      G.obj (F.over W)) :=
    fun k ↦ moduleHomOfSection V (t k.down) ≫ ε.inv
  classical
  have hfac (i : P.generators.I) :
      η.hom ≫ G.map (_root_.SheafOfModules.ιFree i ≫ P.generators.π) =
        ∑ k, b k i ≫ t' k := by
    refine overMap_map_eq_sum_scalarHom_comp O f _ (fun k : L ↦ B k.down (eI i))
      (fun k ↦ t k.down) (Eq.trans ?_ ((ht (eI i)).trans (Equiv.sum_comp (Equiv.ulift : L ≃ Fin l)
        (fun k ↦ B k (eI i) • t k)).symm))
    simp only [s, Equiv.symm_apply_apply]
  have hmat (k : L) (j : P.relations.I) :
      ∑ i, (η.hom ≫ G.map (presentationMatrix P j i) ≫ η.inv) ≫ b k i = 0 := by
    refine sum_presentationMatrix_comp_scalarHom_eq_zero O f P j
      (fun i ↦ B k.down (eI i)) (Eq.trans ?_ ((Equiv.sum_comp eI (fun i ↦ B k.down i *
        ((commRingSheafToRingSheaf O).obj.map f.op).hom (A i (eJ j)))).trans (hB k.down (eJ j))))
    simp only [A, Equiv.symm_apply_apply]
  obtain ⟨i, r, hir⟩ := exists_retract_free_of_factorization G η P b t' hfac hmat
  exact ⟨L, inferInstance, ε.inv ≫ i, r ≫ ε.hom, by
    simp only [Category.assoc, ← Category.assoc i r, hir, Category.id_comp, Iso.inv_hom_id]⟩

private theorem exists_coveringSieve_retract_free_of_presentation_aux2 {C : Type u}
    [Category.{v, u} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
    [∀ (T : C), HasWeakSheafify (J.over T) AddCommGrpCat]
    [∀ (T : C), (J.over T).WEqualsLocallyBijective AddCommGrpCat] {O : Sheaf J CommRingCat}
    {F : _root_.SheafOfModules.{w} (commRingSheafToRingSheaf O)} {W : C}
    {P : (F.over W).Presentation} [Fintype P.generators.I] [Fintype P.relations.I]
    (eI : P.generators.I ≃ Fin (Fintype.card P.generators.I))
    (eJ : P.relations.I ≃ Fin (Fintype.card P.relations.I)) {V : C} {f : V ⟶ W} {l : ℕ}
    {t : Fin l → ↑(F.val.obj (op V))}
    {B : Fin l → Fin (Fintype.card P.generators.I) → ↑((commRingSheafToRingSheaf O).obj.obj (op V))}
    :
    let A : Fin (Fintype.card P.generators.I) → Fin (Fintype.card P.relations.I) →
        (commRingSheafToRingSheaf O).obj.obj (op W) := fun i j ↦
      ((_root_.SheafOfModules.unit ((commRingSheafToRingSheaf O).over W)).unitHomEquiv
        (presentationMatrix P (eJ.symm j) (eI.symm i))).val (op (Over.mk (𝟙 W)))
    let s : Fin (Fintype.card P.generators.I) → F.val.obj (op W) := fun i ↦
      ((F.over W).unitHomEquiv
        (_root_.SheafOfModules.ιFree (eI.symm i) ≫ P.generators.π)).val (op (Over.mk (𝟙 W)))
    (∀ (i : Fin (Fintype.card P.generators.I)),
      (ModuleCat.Hom.hom (F.val.map f.op)) (s i) = ∑ k : Fin l, B k i • t k) →
    (∀ (k : Fin l) (j : Fin (Fintype.card P.relations.I)),
      ∑ i : Fin (Fintype.card P.generators.I),
      B k i * (RingCat.Hom.hom ((commRingSheafToRingSheaf O).obj.map f.op)) (A i j) =
      0) →
    ∃ (I : Type w),
      Finite I ∧
        ∃ (i : F.over V ⟶ SheafOfModules.free I) (r : SheafOfModules.free I ⟶ F.over V),
          i ≫ r = 𝟙 (F.over V) := by
  intro A s ht hB
  let L := ULift.{w} (Fin l)
  let G := _root_.SheafOfModules.overMap.{w} (commRingSheafToRingSheaf O) f
  let η := (_root_.SheafOfModules.overMapUnitIso
    (R := commRingSheafToRingSheaf O) f).symm
  let ε := (_root_.SheafOfModules.overFunctorMap (commRingSheafToRingSheaf O) f).app F
  let b : L → P.generators.I →
      (_root_.SheafOfModules.unit ((commRingSheafToRingSheaf O).over V) ⟶
        _root_.SheafOfModules.unit ((commRingSheafToRingSheaf O).over V)) :=
    fun k i ↦ scalarHomOfSection (commRingSheafToRingSheaf O) V (B k.down (eI i))
  classical
  let t' : L → (_root_.SheafOfModules.unit ((commRingSheafToRingSheaf O).over V) ⟶
      G.obj (F.over W)) :=
    fun k ↦ moduleHomOfSection V (t k.down) ≫ ε.inv
  let : PreservesFiniteColimits G := overMap_preservesFiniteColimits f
  exact exists_coveringSieve_retract_free_of_presentation_aux1 eI eJ ht hB

/-- A finitely presented sheaf of modules whose relations factor locally through finite free ones is
locally a direct summand of a finite free sheaf. -/
theorem exists_coveringSieve_retract_free_of_presentation
    (O : Sheaf J CommRingCat.{w})
    (F : _root_.SheafOfModules.{w} (commRingSheafToRingSheaf O))
    (hF : HasLocalFiniteRelationFactorizations O F)
    (W : C) (P : (F.over W).Presentation) [P.IsFinite] :
    ∃ S : Sieve W, S ∈ J W ∧ ∀ {V : C} (f : V ⟶ W), S f →
      ∃ I : Type w, Finite I ∧
        ∃ (i : F.over V ⟶ _root_.SheafOfModules.free
            (R := (commRingSheafToRingSheaf O).over V) I)
          (r : _root_.SheafOfModules.free (R := (commRingSheafToRingSheaf O).over V) I ⟶
            F.over V), i ≫ r = 𝟙 _ := by
  classical
  let : Fintype P.generators.I := Fintype.ofFinite _
  let : Fintype P.relations.I := Fintype.ofFinite _
  let eI := Fintype.equivFin P.generators.I
  let eJ := Fintype.equivFin P.relations.I
  let A : Fin (Fintype.card P.generators.I) → Fin (Fintype.card P.relations.I) →
      (commRingSheafToRingSheaf O).obj.obj (op W) := fun i j ↦
    ((_root_.SheafOfModules.unit ((commRingSheafToRingSheaf O).over W)).unitHomEquiv
      (presentationMatrix P (eJ.symm j) (eI.symm i))).val (op (Over.mk (𝟙 W)))
  let s : Fin (Fintype.card P.generators.I) → F.val.obj (op W) := fun i ↦
    ((F.over W).unitHomEquiv
      (_root_.SheafOfModules.ιFree (eI.symm i) ≫ P.generators.π)).val (op (Over.mk (𝟙 W)))
  have hrel (j) : ∑ i, A i j • s i = 0 :=
    presentationMatrix_smul_sum_eq_zero_fin P j (op (Over.mk (𝟙 W)))
  obtain ⟨S, hS, hloc⟩ := hF W _ _ A s hrel
  refine ⟨S, hS, fun {V} f hf ↦ ?_⟩
  obtain ⟨l, t, B, ht, hB⟩ := hloc f hf
  let L := ULift.{w} (Fin l)
  let G := _root_.SheafOfModules.overMap.{w} (commRingSheafToRingSheaf O) f
  let η := (_root_.SheafOfModules.overMapUnitIso
    (R := commRingSheafToRingSheaf O) f).symm
  let ε := (_root_.SheafOfModules.overFunctorMap (commRingSheafToRingSheaf O) f).app F
  let b : L → P.generators.I →
      (_root_.SheafOfModules.unit ((commRingSheafToRingSheaf O).over V) ⟶
        _root_.SheafOfModules.unit ((commRingSheafToRingSheaf O).over V)) :=
    fun k i ↦ scalarHomOfSection (commRingSheafToRingSheaf O) V (B k.down (eI i))
  exact exists_coveringSieve_retract_free_of_presentation_aux2 eI eJ ht hB

end Local

section Main

/-- A flat sheaf of modules of finite presentation is locally a direct summand of a finite free one.
-/
@[stacks 08FD]
theorem exists_coveringSieve_retract_free
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{max v w} RingCat.{max v w})]
    [HasWeakSheafify J AddCommGrpCat.{max v w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max v w}]
    [∀ T : C, HasWeakSheafify (J.over T) AddCommGrpCat.{max v w}]
    [∀ T : C, (J.over T).WEqualsLocallyBijective AddCommGrpCat.{max v w}]
    (O : Sheaf J CommRingCat.{max v w})
    (F : _root_.SheafOfModules.{max v w} (commRingSheafToRingSheaf O))
    [F.IsFinitePresentation] (hF : AlgebraicGeometry.SheafOfModules.IsFlat F) (U : C) :
    ∃ S : Sieve U, S ∈ J U ∧ ∀ {V : C} (f : V ⟶ U), S f →
      ∃ I : Type (max v w), Finite I ∧
        ∃ (i : F.over V ⟶ _root_.SheafOfModules.free
            (R := (commRingSheafToRingSheaf O).over V) I)
          (r : _root_.SheafOfModules.free (R := (commRingSheafToRingSheaf O).over V) I ⟶
            F.over V), i ≫ r = 𝟙 (F.over V) := by
  classical
  have hrel : HasLocalFiniteRelationFactorizations O F := by
    let : HasSheafify J AddCommGrpCat.{max v w} :=
      AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
    exact (hasLocalSingleRelationFactorizations_iff_finite O F).mp
      (hasLocalSingleRelationFactorizations_of_isFlat hF)
  obtain ⟨q, hq⟩ := _root_.SheafOfModules.IsFinitePresentation.exists_quasicoherentData F
  let := hq
  let S : Sieve U :=
    { arrows := fun V _ ↦ ∃ I : Type (max v w), Finite I ∧
        ∃ (i : F.over V ⟶ _root_.SheafOfModules.free
            (R := (commRingSheafToRingSheaf O).over V) I)
          (r : _root_.SheafOfModules.free (R := (commRingSheafToRingSheaf O).over V) I ⟶
            F.over V), i ≫ r = 𝟙 (F.over V)
      downward_closed := by
        intro V Z _ hf g
        obtain ⟨I, hI, i, r, hir⟩ := hf
        let := hI
        obtain ⟨i', r', h⟩ := exists_retract_free_over g i r hir
        exact ⟨I, hI, i', r', h⟩ }
  refine ⟨S, ?_, fun f hf ↦ hf⟩
  apply J.transitive (q.coversTop U)
  intro V f hf
  obtain ⟨a, ⟨g⟩⟩ := (Sieve.mem_ofObjects_iff ..).mp hf
  obtain ⟨T, hT, ht⟩ := exists_coveringSieve_retract_free_of_presentation O F hrel
    (q.X a) (q.presentation a)
  exact J.superset_covering (fun Z h hh ↦ ht (h ≫ g) hh) (J.pullback_stable g hT)

end Main

end DCAG.SheafOfModules

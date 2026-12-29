/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/DerivedCompletionRinged/VanishingCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.AlgebraicAndFormalGeometry.DerivedCompletionRinged.Basic
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.RingTheory.Localization.Basic
public import Preliminaries.ModulesOnSites.RingedSite
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.Away.Basic
public import Preliminaries.SitesAndSheaves.GlobalSections
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.ModulesOnSites.Sheaf.FlatSheafification
public import Preliminaries.ModulesOnSites.Presheaf.ObjectwiseFlat
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.LocallyInjective
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplex
public import Preliminaries.CohomologyOnSites.Slice.RestrictionOfComplexes
public import Preliminaries.DerivedCategories.DerivedCategory.Basic
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedInternalHom
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomTriangulated
public import Preliminaries.CohomologyOnSites.InternalHom.FromTheStructureSheaf
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.InternalHomTermwiseSplit
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomQuasiIso
public import Preliminaries.ModulesOnSites.InternalHomCoherent.FirstVariable
public import Preliminaries.Injectives.DerivedCategory.KInjectiveProducts

/-!
# Derived internal Hom from a principal localization

Let `(𝒞, 𝒪)` be a ringed site, let `f` be a global section of `𝒪`, and let `K ∈ D(𝒪)`. By
[Stacks, Tag 0997] the conditions `R𝑆heafHom_𝒪(𝒪_f, K) = 0`, `R𝑆heafHom_𝒪(L, K) = 0` for every
`L ∈ D(𝒪_f)`, and `T(K, f) = 0` are equivalent. This file gives `𝒪_f` as a sheaf of `𝒪`-modules,
the implication from the second condition to the first, and the identification of derived
internal Hom out of a free sheaf of modules with a product.

## Main definitions

* `AlgebraicGeometry.RingedSite.freeComplex`: the free sheaf of `𝒪`-modules on a type, placed
  in degree zero.

## Main results

* `AlgebraicGeometry.RingedSite.isLimitFanInternalHomFree`: internal Hom out of a free sheaf of
  modules is the product of copies of internal Hom out of `𝒪`.
* `AlgebraicGeometry.RingedSite.isLimitFanHomFree`: the same for the internal Hom complex out of
  a free sheaf of modules in degree zero.

## References

* [Stacks Project, Tag 0996](https://stacks.math.columbia.edu/tag/0996)
* [Stacks Project, Tag 0997](https://stacks.math.columbia.edu/tag/0997)
* [Stacks Project, Tag 07D9](https://stacks.math.columbia.edu/tag/07D9)
* [Stacks Project, Tag 03EN](https://stacks.math.columbia.edu/tag/03EN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u}) [HasWeakSheafify X.J CommRingCat.{u}]
section FreeSource

omit [HasWeakSheafify X.J CommRingCat.{u}]

open DCAG.SheafOfModules.InternalHom

/-- In a limit fan all but one of whose objects is zero, the remaining projection is an
isomorphism. -/
theorem isIso_fan_proj_of_isZero {C : Type*} [Category C] [HasZeroMorphisms C]
    {α : Type*} {A : α → C} {t : Fan A} (ht : IsLimit t) (a₀ : α)
    (hA : ∀ a, a ≠ a₀ → IsZero (A a)) : IsIso (t.proj a₀) := by
  classical
  refine ⟨Fan.IsLimit.lift ht (fun a => if h : a = a₀ then eqToHom (by rw [h]) else 0),
    Fan.IsLimit.hom_ext ht _ _ fun a => ?_, ?_⟩
  · rw [Category.assoc, Fan.IsLimit.fac, Category.id_comp]
    by_cases ha : a = a₀
    · subst ha
      simp
    · rw [dite_eq_right_of_eq_false (eq_false ha), comp_zero]
      exact ((hA a ha).eq_of_tgt _ _).symm
  · rw [Fan.IsLimit.fac]
    simp

/-- Postcomposing the projections of a limit fan with isomorphisms gives a limit fan. -/
def isLimitFanCompIso {C : Type*} [Category C] {α : Type*} {A B : α → C} {P : C}
    {q : ∀ a, P ⟶ A a} (hq : IsLimit (Fan.mk P q)) (e : ∀ a, A a ≅ B a) :
    IsLimit (Fan.mk P fun a => q a ≫ (e a).hom) := by
  refine Fan.IsLimit.mk _ (fun s => Fan.IsLimit.lift hq fun a => s.proj a ≫ (e a).inv)
    (fun s a => ?_) (fun s m hm => ?_)
  · have h : (Fan.IsLimit.lift hq fun b => s.proj b ≫ (e b).inv) ≫ q a =
      s.proj a ≫ (e a).inv := Fan.IsLimit.fac hq _ a
    change (Fan.IsLimit.lift hq fun b => s.proj b ≫ (e b).inv) ≫ q a ≫ (e a).hom = s.proj a
    rw [← Category.assoc, h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · refine Fan.IsLimit.hom_ext hq _ _ fun a => ?_
    have ha : m ≫ q a ≫ (e a).hom = s.proj a := hm a
    have h : (Fan.IsLimit.lift hq fun b => s.proj b ≫ (e b).inv) ≫ q a =
      s.proj a ≫ (e a).inv := Fan.IsLimit.fac hq _ a
    change m ≫ q a = (Fan.IsLimit.lift hq fun b => s.proj b ≫ (e b).inv) ≫ q a
    rw [h, ← ha]
    simp

/-- Precomposing the projections of a limit fan with an isomorphism onto its point gives a
limit fan. -/
def isLimitFanIsoComp {C : Type*} [Category C] {α : Type*} {A : α → C} {P P' : C}
    {q : ∀ a, P ⟶ A a} (hq : IsLimit (Fan.mk P q)) (e : P' ≅ P) :
    IsLimit (Fan.mk P' fun a => e.hom ≫ q a) := by
  have h : ∀ s : Fan A, ∀ a, (Fan.IsLimit.lift hq fun b => s.proj b) ≫ q a = s.proj a :=
    fun s a => Fan.IsLimit.fac hq _ a
  refine Fan.IsLimit.mk _ (fun s => Fan.IsLimit.lift hq (fun a => s.proj a) ≫ e.inv)
    (fun s a => ?_) (fun s m hm => ?_)
  · change (Fan.IsLimit.lift hq (fun b => s.proj b) ≫ e.inv) ≫ e.hom ≫ q a = s.proj a
    rw [Category.assoc, ← Category.assoc e.inv, Iso.inv_hom_id, Category.id_comp, h s a]
  · rw [Iso.eq_comp_inv]
    refine Fan.IsLimit.hom_ext hq _ _ fun a => ?_
    have ha : m ≫ e.hom ≫ q a = s.proj a := hm a
    change (m ≫ e.hom) ≫ q a = (Fan.IsLimit.lift hq fun b => s.proj b) ≫ q a
    rw [h s a, Category.assoc, ha]

/-- A cofan in the opposite category is a colimit exactly when the corresponding fan is a
limit; this is the direction that produces the limit. -/
def isLimitFanOfIsColimitCofanOp {C : Type*} [Category C] {α : Type*} {W : α → C}
    {P : C} (p : ∀ a, P ⟶ W a)
    (hc : IsColimit (Cofan.mk (op P) fun a => (p a).op)) :
    IsLimit (Fan.mk P p) := by
  refine Fan.IsLimit.mk _
    (fun s => (Cofan.IsColimit.desc hc fun a => (s.proj a).op).unop)
    (fun s a => ?_) (fun s m hm => ?_)
  · exact Quiver.Hom.op_inj (by simpa using Cofan.IsColimit.fac hc _ a)
  · refine Quiver.Hom.op_inj (Cofan.IsColimit.hom_ext hc m.op _ fun a => ?_)
    have ha : m ≫ p a = s.proj a := hm a
    simp only [Quiver.Hom.op_unop]
    rw [Cofan.IsColimit.fac hc]
    simp [← op_comp, ha]

variable [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The internal Hom sheaf `SheafHom(𝒪^{⊕ ι}, G)` is the product of `ι` copies of
`SheafHom(𝒪, G)`, with the projections induced by the inclusions of the summands. -/
def isLimitFanInternalHomFree (G : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (ι : Type u) :
    IsLimit (Fan.mk (internalHomSheaf X (SheafOfModules.free ι) G)
      fun i : ι => internalHomPre X (C := G)
        (SheafOfModules.ιFree (R := (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) i)) :=
  isLimitFanOfIsColimitCofanOp _
    ((Cofan.isColimitMapCoconeEquiv (internalHomFirstFunctor X G) _
        (SheafOfModules.freeCofan (R := (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ι))
      (isColimitOfPreserves (internalHomFirstFunctor X G)
        (SheafOfModules.isColimitFreeCofan (R := (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ι)))

/-- Precomposition on internal Hom sheaves carries an isomorphism of sources to an isomorphism
of internal Hom sheaves. -/
def internalHomPreIso {A B C : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)}
    (e : A ≅ B) :
    internalHomSheaf X B C ≅ internalHomSheaf X A C where
  hom := internalHomPre X e.hom
  inv := internalHomPre X e.inv
  hom_inv_id := by rw [internalHomPre_comp, e.inv_hom_id, internalHomPre_id]
  inv_hom_id := by rw [internalHomPre_comp, e.hom_inv_id, internalHomPre_id]

/-- The free sheaf of `𝒪`-modules on `ι`, placed in degree zero. -/
abbrev freeComplex (ι : Type u) :
    CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ :=
  (HomologicalComplex.single (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (ComplexShape.up ℤ) 0).obj (SheafOfModules.free ι)

/-- The inclusion in degree zero of the `i`-th copy of the structure sheaf into `𝒪^{⊕ ι}`. -/
abbrev freeComplexι (ι : Type u) (i : ι) : structureSheafComplex X ⟶ freeComplex X ι :=
  (HomologicalComplex.single (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (ComplexShape.up ℤ) 0).map (SheafOfModules.ιFree i)

/-- The degree-`n` term of `SheafHom(𝒪^{⊕ ι}[0], F)` is the product of `ι` copies of the
degree-`n` term of `SheafHom(𝒪[0], F)`, the projections being induced by the inclusions of the
summands. -/
def isLimitFanHomFreeDegree (ι : Type u)
    (F : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (n : ℤ) :
    IsLimit (Fan.mk ((sheafHomComplex X (freeComplex X ι) F).obj.X n)
      fun i : ι => (homMap X (freeComplexι X ι i) (𝟙 F)).f n) := by
  have hE : IsIso (homDegreeProjection X (freeComplex X ι) F n 0) :=
    isIso_fan_proj_of_isZero (homDegreeIsLimit X (freeComplex X ι) F n) 0 fun q hq =>
      internalHomSheaf_isZero_of_isZero X
        (HomologicalComplex.isZero_single_obj_X _ 0 _ _ (neg_ne_zero.2 hq))
  have hS : IsIso (homDegreeProjection X (structureSheafComplex X) F n 0) :=
    isIso_fan_proj_of_isZero (homDegreeIsLimit X (structureSheafComplex X) F n) 0 fun q hq =>
      internalHomSheaf_isZero_of_isZero X
        (HomologicalComplex.isZero_single_obj_X _ 0 _ _ (neg_ne_zero.2 hq))
  set σS := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ)
    (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) with hσS
  set σE := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ)
    (SheafOfModules.free (R := (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ι) with hσE
  refine IsLimit.ofIsoLimit
    (isLimitFanCompIso
      (isLimitFanIsoComp
        (isLimitFanIsoComp
          (isLimitFanCompIso (isLimitFanInternalHomFree X (F.X (n - 0)) ι)
            fun _ : ι => internalHomPreIso X (C := F.X (n - 0)) σS)
          (internalHomPreIso X (C := F.X (n - 0)) σE.symm))
        (asIso (homDegreeProjection X (freeComplex X ι) F n 0)))
      fun _ : ι => (asIso (homDegreeProjection X (structureSheafComplex X) F n 0)).symm)
    (Cone.ext (Iso.refl _) fun j => ?_)
  obtain ⟨i⟩ := j
  have hf : (freeComplexι X ι i).f (-0) = σS.hom ≫ SheafOfModules.ιFree i ≫ σE.inv :=
    HomologicalComplex.single_map_f_self _ _ _
  change _ ≫ (asIso (homDegreeProjection X (structureSheafComplex X) F n 0)).symm.hom =
    (Iso.refl _).hom ≫ (homMap X (freeComplexι X ι i) (𝟙 F)).f n
  rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom, asIso_inv, IsIso.comp_inv_eq,
    homDegreeProjection_homMap, hf]
  dsimp only [internalHomPreIso, asIso_hom, Iso.symm_hom]
  rw [internalHomPre_comp, internalHomPre_comp, Category.assoc]

/-- The internal Hom complex `SheafHom(𝒪^{⊕ ι}[0], F)` is the product of `ι` copies of
`SheafHom(𝒪[0], F)`, the projections being induced by the inclusions of the summands. -/
def isLimitFanHomFree (ι : Type u)
    (F : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    IsLimit (Fan.mk (sheafHomComplex X (freeComplex X ι) F).obj
      fun i : ι => homMap X (freeComplexι X ι i) (𝟙 F)) :=
  HomologicalComplex.isLimitOfEval _ _ fun n =>
    (Fan.isLimitMapConeEquiv (HomologicalComplex.eval _ _ n) _ _).symm
      (isLimitFanHomFreeDegree X ι F n)

end FreeSource

end AlgebraicGeometry.RingedSite

end

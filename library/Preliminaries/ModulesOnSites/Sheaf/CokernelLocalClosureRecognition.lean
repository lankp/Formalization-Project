/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CokernelLocalClosureRecognition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.QuotientRingSheafEpi
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification

/-!
# Cokernels of morphisms with the same image sheaf
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.SheafOfModules

universe v u u₁ v₁

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasCokernels (_root_.SheafOfModules.{v} R)] {M₁ M₂ N : _root_.SheafOfModules.{v} R}

/-- The image sheaf of `f : M₁ ⟶ N` goes to zero in the cokernel of `f`. -/
theorem localClosure_ι_comp_cokernelπ_eq_zero (f : M₁ ⟶ N) :
    (localClosure N (presheafRangeSubmodule f.val)).ι ≫ cokernel.π f = 0 := by
  have : Epi (toLocalClosureRange f) := epi_toLocalClosureRange f
  rw [← cancel_epi (toLocalClosureRange f), comp_zero, ← Category.assoc,
    toLocalClosureRange_ι, cokernel.condition]

omit [HasCokernels (_root_.SheafOfModules.{v} R)] in
/-- Two image sheaves with the same sections are equal. -/
theorem localClosure_presheafRangeSubmodule_eq (f₁ : M₁ ⟶ N) (f₂ : M₂ ⟶ N)
    (h : ∀ (X : Cᵒᵖ) (s : N.val.obj X),
      s ∈ (localClosure N (presheafRangeSubmodule f₁.val)).obj X ↔
        s ∈ (localClosure N (presheafRangeSubmodule f₂.val)).obj X) :
    localClosure N (presheafRangeSubmodule f₁.val) =
      localClosure N (presheafRangeSubmodule f₂.val) :=
  _root_.SheafOfModules.Submodule.ext
    (PresheafOfModules.Submodule.ext fun X ↦ SetLike.ext (h X))

/-- If `f₁` and `f₂` have the same image sheaf, then `f₁` goes to zero in the cokernel of `f₂`. -/
theorem comp_cokernelπ_eq_zero_of_localClosure_eq (f₁ : M₁ ⟶ N) (f₂ : M₂ ⟶ N)
    (h : ∀ (X : Cᵒᵖ) (s : N.val.obj X),
      s ∈ (localClosure N (presheafRangeSubmodule f₁.val)).obj X ↔
        s ∈ (localClosure N (presheafRangeSubmodule f₂.val)).obj X) :
    f₁ ≫ cokernel.π f₂ = 0 := by
  have := localClosure_ι_comp_cokernelπ_eq_zero f₂
  rw [← localClosure_presheafRangeSubmodule_eq f₁ f₂ h] at this
  rw [← toLocalClosureRange_ι f₁, Category.assoc, this, comp_zero]

/-- Two morphisms to `N` with the same image sheaf have isomorphic cokernels. -/
def cokernelIsoOfLocalClosureRangeEq (f₁ : M₁ ⟶ N) (f₂ : M₂ ⟶ N)
    (h : ∀ (X : Cᵒᵖ) (s : N.val.obj X),
      s ∈ (localClosure N (presheafRangeSubmodule f₁.val)).obj X ↔
        s ∈ (localClosure N (presheafRangeSubmodule f₂.val)).obj X) :
    cokernel f₁ ≅ cokernel f₂ where
  hom := cokernel.desc f₁ (cokernel.π f₂) (comp_cokernelπ_eq_zero_of_localClosure_eq f₁ f₂ h)
  inv := cokernel.desc f₂ (cokernel.π f₁)
    (comp_cokernelπ_eq_zero_of_localClosure_eq f₂ f₁ fun X s ↦ (h X s).symm)
  hom_inv_id := by rw [← cancel_epi (cokernel.π f₁)]; simp
  inv_hom_id := by rw [← cancel_epi (cokernel.π f₂)]; simp

/-- `cokernelIsoOfLocalClosureRangeEq` respects the morphisms from `N`. -/
@[reassoc (attr := simp)]
theorem cokernelπ_comp_cokernelIsoOfLocalClosureRangeEq_hom (f₁ : M₁ ⟶ N) (f₂ : M₂ ⟶ N)
    (h : ∀ (X : Cᵒᵖ) (s : N.val.obj X),
      s ∈ (localClosure N (presheafRangeSubmodule f₁.val)).obj X ↔
        s ∈ (localClosure N (presheafRangeSubmodule f₂.val)).obj X) :
    cokernel.π f₁ ≫ (cokernelIsoOfLocalClosureRangeEq f₁ f₂ h).hom = cokernel.π f₂ :=
  cokernel.π_desc _ _ _

end DCAG.SheafOfModules

namespace DCAG.Sites

universe u

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] {O : Sheaf J CommRingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Two morphisms to the structure sheaf with the same ideal of sections have isomorphic cokernels.
-/
def cokernelIsoOfSectionIdealEq
    {F₁ F₂ : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O)}
    (φ₁ : F₁ ⟶ SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf O))
    (φ₂ : F₂ ⟶ SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf O))
    (h : ∀ X : Cᵒᵖ, sectionIdeal (idealOfHom φ₁) X = sectionIdeal (idealOfHom φ₂) X) :
    cokernel φ₁ ≅ cokernel φ₂ :=
  DCAG.SheafOfModules.cokernelIsoOfLocalClosureRangeEq φ₁ φ₂
    fun X s ↦ SetLike.ext_iff.1 (h X) s

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- `cokernelIsoOfSectionIdealEq` respects the morphisms from the structure sheaf. -/
@[reassoc (attr := simp)]
theorem cokernelπ_comp_cokernelIsoOfSectionIdealEq_hom
    {F₁ F₂ : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O)}
    (φ₁ : F₁ ⟶ SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf O))
    (φ₂ : F₂ ⟶ SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf O))
    (h : ∀ X : Cᵒᵖ, sectionIdeal (idealOfHom φ₁) X = sectionIdeal (idealOfHom φ₂) X) :
    cokernel.π φ₁ ≫ (cokernelIsoOfSectionIdealEq φ₁ φ₂ h).hom = cokernel.π φ₂ :=
  DCAG.SheafOfModules.cokernelπ_comp_cokernelIsoOfLocalClosureRangeEq_hom φ₁ φ₂ _

end DCAG.Sites

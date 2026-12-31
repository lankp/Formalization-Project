/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/AlternatingCechModuleComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingCochainGroups
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingComplex
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The Čech complexes of a module over an affine base

Let `f : X ⟶ Spec A` be a scheme over a ring, `F` a module on `X` and `U : I → X.Opens` a family of
opens. The Čech cochains of `F` are `A`-modules, the differential is linear, and the alternating
cochains are a submodule.

## Main definitions

* `DCAG.Cech.baseRingHom`: the structure map `A → Γ(X, W)`
* `DCAG.Cech.sectionsModule`, `DCAG.Cech.cochainModule`: the module structures on sections and
  cochains
* `DCAG.Cech.cechModuleComplex`: the Čech complex of `A`-modules
* `DCAG.Cech.alternatingCechModuleComplex`: the alternating Čech complex of `A`-modules
* `DCAG.Cech.alternatingCechModuleComplexInclusion`: the inclusion of the second into the first

## Main results

* `DCAG.Cech.subsingleton_alternatingSubmodule`: for a finite family, there are no alternating
  cochains in degrees at least the number of its members.

## Implementation notes

The module structures depend on `f`, so they are definitions and not instances.

## References

* [Stacks Project, Tag 01FH](https://stacks.math.columbia.edu/tag/01FH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.Cech

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-- The structure map `A → Γ(X, ⊤)`. Its type fixes `Γ(X, ⊤)` in place of `Γ(X, f ⁻¹ᵁ ⊤)`. -/
def globalRingHom : CommRingCat.of A ⟶ Γ(X, ⊤) :=
  toSpecΓ (CommRingCat.of A) ≫ f.appTop

/-- The structure map `A → Γ(X, W)`. -/
def baseRingHom (W : X.Opens) : CommRingCat.of A ⟶ Γ(X, W) :=
  globalRingHom f ≫ X.presheaf.map (homOfLE le_top).op

/-- The structure maps commute with restriction. -/
theorem baseRingHom_map {V W : X.Opens} (g : op V ⟶ op W) :
    baseRingHom f V ≫ X.presheaf.map g = baseRingHom f W :=
  (Category.assoc _ _ _).trans
    (congrArg (globalRingHom f ≫ ·) (X.presheaf.map_comp (homOfLE le_top).op g).symm)

/-- The structure maps commute with restriction, on elements. -/
theorem map_baseRingHom_apply {V W : X.Opens} (g : op V ⟶ op W) (a : A) :
    (X.presheaf.map g).hom ((baseRingHom f V).hom a) = (baseRingHom f W).hom a :=
  congrFun (congrArg (fun h : CommRingCat.of A ⟶ Γ(X, W) ↦ h.hom.toFun)
    (baseRingHom_map f g)) a

/-- The `A`-module structure on the sections of a module over an open. -/
@[instance_reducible]
def sectionsModule (F : X.Modules) (W : X.Opens) : Module A Γ(F, W) :=
  Module.compHom _ (baseRingHom f W).hom

variable {I : Type u} (U : I → X.Opens) (F : X.Modules)

/-- The `A`-module structure on the Čech cochains of degree `p`. -/
@[instance_reducible]
def cochainModule (p : ℕ) : Module A (CechCochains.Cochain U F.presheaf p) :=
  letI : ∀ i : Fin (p + 1) → I, Module A Γ(F, CechCochains.inter U i) :=
    fun _ ↦ sectionsModule f F _
  inferInstanceAs (Module A (∀ i : Fin (p + 1) → I, Γ(F, CechCochains.inter U i)))

/-- The value at `i` of `a • s` is the image of `a` times `s i`. -/
theorem cochain_smul_apply (p : ℕ) (a : A) (s : CechCochains.Cochain U F.presheaf p)
    (i : Fin (p + 1) → I) :
    letI := cochainModule f U F p
    (a • s) i = (baseRingHom f (CechCochains.inter U i)).hom a • s i :=
  rfl

/-- The isomorphism of sections for a permutation of a tuple is linear. -/
theorem permIso_smul (p : ℕ) (i : Fin (p + 1) → I) (σ : Equiv.Perm (Fin (p + 1))) (a : A)
    (x : Γ(F, CechCochains.inter U i)) :
    CechCochains.permIso U F.presheaf i σ ((baseRingHom f (CechCochains.inter U i)).hom a • x) =
      (baseRingHom f (CechCochains.inter U (i ∘ σ))).hom a •
        CechCochains.permIso U F.presheaf i σ x := by
  change (F.presheaf.map _).hom _ = _
  rw [Scheme.Modules.map_smul]
  exact congrArg (· • _) (map_baseRingHom_apply f _ a)

/-- The Čech differential is linear. -/
theorem cechD_smul (p : ℕ) (a : A) (s : CechCochains.Cochain U F.presheaf p) :
    letI := cochainModule f U F p
    letI := cochainModule f U F (p + 1)
    CechCochains.cechD U F.presheaf p (a • s) = a • CechCochains.cechD U F.presheaf p s := by
  let := cochainModule f U F p
  let := cochainModule f U F (p + 1)
  funext i
  rw [cochain_smul_apply]
  change (∑ j : Fin (p + 2), ((-1 : ℤ) ^ (j : ℕ)) •
        CechCochains.restr F.presheaf (CechCochains.inter_le_omit U i j)
          ((a • s) (i ∘ j.succAbove))) =
      _ • ∑ j : Fin (p + 2), ((-1 : ℤ) ^ (j : ℕ)) •
        CechCochains.restr F.presheaf (CechCochains.inter_le_omit U i j) (s (i ∘ j.succAbove))
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cochain_smul_apply]
  change ((-1 : ℤ) ^ (j : ℕ)) • F.presheaf.map _ (_ • s (i ∘ j.succAbove)) = _
  rw [Scheme.Modules.map_smul, map_baseRingHom_apply]
  exact (smul_comm _ _ _).symm

/-- The Čech differential as a linear map. -/
def cechModuleD (p : ℕ) :
    letI := cochainModule f U F p
    letI := cochainModule f U F (p + 1)
    CechCochains.Cochain U F.presheaf p →ₗ[A] CechCochains.Cochain U F.presheaf (p + 1) :=
  letI := cochainModule f U F p
  letI := cochainModule f U F (p + 1)
  { toFun := CechCochains.cechD U F.presheaf p
    map_add' := map_add _
    map_smul' := cechD_smul f U F p }

/-- The submodule of alternating Čech cochains. -/
def alternatingSubmodule (p : ℕ) :
    letI := cochainModule f U F p
    Submodule A (CechCochains.Cochain U F.presheaf p) :=
  letI := cochainModule f U F p
  { CechCochains.alternatingSubgroup U F.presheaf p with
    smul_mem' := fun a s hs ↦ by
      refine ⟨fun i hi ↦ by rw [cochain_smul_apply, hs.1 i hi, smul_zero], fun i b b' hbb' ↦ ?_⟩
      rw [cochain_smul_apply, cochain_smul_apply, hs.2 i b b' hbb', permIso_smul, smul_neg] }

/-- The differential of alternating Čech cochains as a linear map. -/
def alternatingCechModuleD (p : ℕ) :
    letI := cochainModule f U F p
    letI := cochainModule f U F (p + 1)
    alternatingSubmodule f U F p →ₗ[A] alternatingSubmodule f U F (p + 1) :=
  letI := cochainModule f U F p
  letI := cochainModule f U F (p + 1)
  (cechModuleD f U F p).restrict
    (fun s hs ↦ CechCochains.isAlternating_cechD U F.presheaf p s hs)

/-- The `A`-module of Čech cochains of degree `p`. -/
def cechModuleObj (p : ℕ) : ModuleCat.{u} A :=
  letI := cochainModule f U F p
  ModuleCat.of A (CechCochains.Cochain U F.presheaf p)

/-- The `A`-module of alternating Čech cochains of degree `p`. -/
def alternatingCechModuleObj (p : ℕ) : ModuleCat.{u} A :=
  letI := cochainModule f U F p
  ModuleCat.of A (alternatingSubmodule f U F p)

/-- The Čech differential as a morphism of `A`-modules. -/
def cechModuleDiff (p : ℕ) : cechModuleObj f U F p ⟶ cechModuleObj f U F (p + 1) :=
  letI := cochainModule f U F p
  letI := cochainModule f U F (p + 1)
  ModuleCat.ofHom (cechModuleD f U F p)

/-- The differential of alternating Čech cochains as a morphism of `A`-modules. -/
def alternatingCechModuleDiff (p : ℕ) :
    alternatingCechModuleObj f U F p ⟶ alternatingCechModuleObj f U F (p + 1) :=
  letI := cochainModule f U F p
  letI := cochainModule f U F (p + 1)
  ModuleCat.ofHom (alternatingCechModuleD f U F p)

/-- The inclusion of the alternating Čech cochains as a morphism of `A`-modules. -/
def alternatingCechModuleSubtype (p : ℕ) :
    alternatingCechModuleObj f U F p ⟶ cechModuleObj f U F p :=
  letI := cochainModule f U F p
  ModuleCat.ofHom (alternatingSubmodule f U F p).subtype

/-- The composite of two Čech differentials is zero. -/
theorem cechModuleDiff_comp (p : ℕ) :
    cechModuleDiff f U F p ≫ cechModuleDiff f U F (p + 1) = 0 := by
  ext s
  exact CechCochains.cechD_cechD U F.presheaf p s

/-- The composite of two differentials of alternating Čech cochains is zero. -/
theorem alternatingCechModuleDiff_comp (p : ℕ) :
    alternatingCechModuleDiff f U F p ≫ alternatingCechModuleDiff f U F (p + 1) = 0 := by
  ext s
  exact Subtype.ext (CechCochains.cechD_cechD U F.presheaf p s.1)

/-- The Čech complex of a module as a complex of `A`-modules. -/
def cechModuleComplex : CochainComplex (ModuleCat.{u} A) ℕ :=
  CochainComplex.of (cechModuleObj f U F) (cechModuleDiff f U F) (cechModuleDiff_comp f U F)

/-- The alternating Čech complex of a module as a complex of `A`-modules. -/
def alternatingCechModuleComplex : CochainComplex (ModuleCat.{u} A) ℕ :=
  CochainComplex.of (alternatingCechModuleObj f U F) (alternatingCechModuleDiff f U F)
    (alternatingCechModuleDiff_comp f U F)

/-- The terms of the Čech complex are the modules of Čech cochains. -/
@[simp]
theorem cechModuleComplex_X (p : ℕ) :
    (cechModuleComplex f U F).X p = cechModuleObj f U F p := rfl

/-- The terms of the alternating Čech complex are the modules of alternating cochains. -/
@[simp]
theorem alternatingCechModuleComplex_X (p : ℕ) :
    (alternatingCechModuleComplex f U F).X p = alternatingCechModuleObj f U F p := rfl

/-- The differentials of the Čech complex. -/
@[simp]
theorem cechModuleComplex_d (p : ℕ) :
    (cechModuleComplex f U F).d p (p + 1) = cechModuleDiff f U F p :=
  CochainComplex.of_d _ _ p

/-- The differentials of the alternating Čech complex. -/
@[simp]
theorem alternatingCechModuleComplex_d (p : ℕ) :
    (alternatingCechModuleComplex f U F).d p (p + 1) = alternatingCechModuleDiff f U F p :=
  CochainComplex.of_d _ _ p

/-- The inclusion of the alternating Čech complex into the Čech complex. -/
def alternatingCechModuleComplexInclusion :
    alternatingCechModuleComplex f U F ⟶ cechModuleComplex f U F :=
  CochainComplex.ofHom (fun p ↦ alternatingCechModuleSubtype f U F p) (fun p ↦ by
    rw [cechModuleComplex_d, alternatingCechModuleComplex_d]
    ext s
    rfl)

/-- The components of the inclusion of the alternating Čech complex. -/
@[simp]
theorem alternatingCechModuleComplexInclusion_f (p : ℕ) :
    (alternatingCechModuleComplexInclusion f U F).f p = alternatingCechModuleSubtype f U F p :=
  rfl

/-- For a finite family there are no nonzero alternating cochains in degrees at least the number of
its members. -/
theorem subsingleton_alternatingSubmodule [Fintype I] {m : ℕ} (hm : Fintype.card I ≤ m) :
    Subsingleton (alternatingCechModuleObj f U F m) := by
  have hzero : ∀ s : CechCochains.Cochain U F.presheaf m,
      CechCochains.IsAlternating U F.presheaf s → s = 0 := by
    intro s hs
    funext i
    refine hs.1 i fun hi ↦ ?_
    have := Fintype.card_le_of_injective i hi
    simp only [Fintype.card_fin] at this
    lia
  exact ⟨fun s t ↦ Subtype.ext ((hzero _ s.2).trans (hzero _ t.2).symm)⟩

end DCAG.Cech

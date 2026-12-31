/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/Completion/AdicQuotientMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.CohomologyOfSheaves.SectionsExact.LongExactSequence
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import SchemeTheory.AlgebraicAndFormalGeometry.AdicInverseSystem.IdealPowers
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientSystem
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.IdealPowerQuasicoherent
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.Quasicoherent.HigherDirectImage
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.Quasicoherent.IdealPowerMultiple
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.Quasicoherent.ReesGradedModule
public import SchemeTheory.AlgebraicAndFormalGeometry.IdealPowerQuotient
public import SchemeTheory.CohomologyOfSchemes.Coherent.IdealPowerAnnihilation
public import SchemeTheory.CohomologyOfSchemes.CoherentSubquotients.Basic
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImageQcqs.Qcqs
import SchemeTheory.CohomologyOfSchemes.SectionEpiAffine.Basic

/-!
# The quotients `M / I ^ n M`

## Main definitions

* `DCAG.Algebraization.idealPowerQuotientMap`: the morphism `M / J ^ n M ⟶ N / I ^ m N` of a
  morphism `M ⟶ N`, for `J ^ n ⊆ I ^ m`.

## Main results

* `DCAG.Algebraization.isCoherent_idealPowerQuotient`: `M / I ^ n M` is coherent if `M` is.
* `DCAG.Algebraization.idealPowerMultiple_idealPowerQuotient_eq_bot`: `I ^ n (M / I ^ n M) = 0`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.Algebraization

variable {X : Scheme.{u}}

/-- The projection to the quotient by a submodule is an epimorphism. -/
instance epi_cokernel_π_submodule_ι {M : X.Modules} (S : M.Submodule) :
    Epi (cokernel.π (C := X.Modules) S.ι) := by
  change Epi (Cofork.ofπ (cokernel.π (C := X.Modules) S.ι)
    ((cokernel.condition (C := X.Modules) S.ι).trans zero_comp.symm)).π
  exact Cofork.IsColimit.epi (cokernelIsCokernel _)

/-- If `J ^ n ⊆ I ^ m`, then `J ^ n M ⊆ I ^ m M`. -/
theorem idealPowerMultiple_le_of_pow_le {I J : X.IdealSheafData} {m n : ℕ}
    (h : J ^ n ≤ I ^ m) (M : X.Modules) :
    idealPowerMultiple J n M ≤ idealPowerMultiple I m M := by
  refine (idealPowerMultiple_le_iff J n M _).2 fun U ↦ ?_
  refine (Submodule.smul_mono_left ?_).trans ((idealPowerMultiple_le_iff I m M _).1 le_rfl U)
  simpa using h U

/-- If `J ^ n ⊆ I ^ m`, then a morphism `M ⟶ N` maps `J ^ n M` into `I ^ m N`. -/
theorem idealPowerMultiple_le_sheafSubmoduleComap_of_pow_le {I J : X.IdealSheafData}
    {m n : ℕ} (h : J ^ n ≤ I ^ m) {M N : X.Modules} (f : M ⟶ N) :
    idealPowerMultiple J n M ≤
      AlgebraicGeometry.sheafSubmoduleComap f (idealPowerMultiple I m N) := by
  refine (idealPowerMultiple_le_sheafSubmoduleComap J n f (idealPowerMultiple J n N)
    le_rfl).trans (SheafOfModules.Submodule.le_iff.mpr fun U ↦ ?_)
  exact Submodule.comap_mono
    (SheafOfModules.Submodule.le_iff.mp (idealPowerMultiple_le_of_pow_le h N) U)

/-- The morphism `S ⟶ T` of submodules that a morphism `f : M ⟶ N` with `f(S) ⊆ T` defines. -/
def submoduleMapOfComap {M N : X.Modules} (f : M ⟶ N) (S : M.Submodule) (T : N.Submodule)
    (h : S ≤ AlgebraicGeometry.sheafSubmoduleComap f T) :
    (S.toSheafOfModules : X.Modules) ⟶ (T.toSheafOfModules : X.Modules) :=
  AlgebraicGeometry.sheafSubmoduleMap f S T h

/-- `submoduleMapOfComap` respects the inclusions. -/
theorem submoduleMapOfComap_comp_ι {M N : X.Modules} (f : M ⟶ N) (S : M.Submodule)
    (T : N.Submodule) (h : S ≤ AlgebraicGeometry.sheafSubmoduleComap f T) :
    submoduleMapOfComap f S T h ≫ (T.ι : (T.toSheafOfModules : X.Modules) ⟶ N) =
      (S.ι : (S.toSheafOfModules : X.Modules) ⟶ M) ≫ f :=
  AlgebraicGeometry.sheafSubmoduleMap_comp_ι f S T h

/-- The morphism `M / S ⟶ N / T` that a morphism `f : M ⟶ N` with `f(S) ⊆ T` defines. -/
def quotientMapOfComap {M N : X.Modules} {S : M.Submodule} {T : N.Submodule}
    (f : M ⟶ N) (h : S ≤ AlgebraicGeometry.sheafSubmoduleComap f T) :
    cokernel (C := X.Modules) S.ι ⟶ cokernel (C := X.Modules) T.ι :=
  cokernel.desc (C := X.Modules) S.ι (f ≫ cokernel.π (C := X.Modules) T.ι)
    (((Category.assoc (obj := X.Modules) (S.ι : (S.toSheafOfModules : X.Modules) ⟶ M) f
          (cokernel.π (C := X.Modules) T.ι)).symm.trans
        (congrArg (fun k ↦ k ≫ cokernel.π (C := X.Modules) T.ι)
          (submoduleMapOfComap_comp_ι f S T h).symm)).trans
      (((Category.assoc (obj := X.Modules) (submoduleMapOfComap f S T h)
            (T.ι : (T.toSheafOfModules : X.Modules) ⟶ N)
            (cokernel.π (C := X.Modules) T.ι)).trans
          (congrArg (fun k ↦ submoduleMapOfComap f S T h ≫ k)
            (cokernel.condition (C := X.Modules) T.ι))).trans comp_zero))

/-- `quotientMapOfComap` respects the projections. -/
@[reassoc]
theorem quotientMapOfComap_π {M N : X.Modules} {S : M.Submodule} {T : N.Submodule}
    (f : M ⟶ N) (h : S ≤ AlgebraicGeometry.sheafSubmoduleComap f T) :
    cokernel.π (C := X.Modules) S.ι ≫ quotientMapOfComap f h =
      f ≫ cokernel.π (C := X.Modules) T.ι :=
  cokernel.π_desc _ _ _

/-- The morphism `M / J ^ n M ⟶ N / I ^ m N` of a morphism `M ⟶ N`, for `J ^ n ⊆ I ^ m`. -/
def idealPowerQuotientMap (J I : X.IdealSheafData) (n m : ℕ) (h : J ^ n ≤ I ^ m)
    {M N : X.Modules} (f : M ⟶ N) :
    idealPowerQuotient J n M ⟶ idealPowerQuotient I m N :=
  quotientMapOfComap f (idealPowerMultiple_le_sheafSubmoduleComap_of_pow_le h f)

/-- `idealPowerQuotientMap` respects the projections. -/
@[reassoc]
theorem idealPowerQuotientMap_π (J I : X.IdealSheafData) (n m : ℕ) (h : J ^ n ≤ I ^ m)
    {M N : X.Modules} (f : M ⟶ N) :
    cokernel.π (C := X.Modules) (idealPowerMultiple J n M).ι ≫
        idealPowerQuotientMap J I n m h f =
      f ≫ cokernel.π (C := X.Modules) (idealPowerMultiple I m N).ι :=
  quotientMapOfComap_π f _

/-- If `M ⟶ N` is an epimorphism, then so is `M / J ^ n M ⟶ N / I ^ m N`. -/
instance epi_idealPowerQuotientMap (J I : X.IdealSheafData) (n m : ℕ) (h : J ^ n ≤ I ^ m)
    {M N : X.Modules} (f : M ⟶ N) [Epi f] :
    Epi (idealPowerQuotientMap J I n m h f) := by
  have hcomp : Epi (cokernel.π (C := X.Modules) (idealPowerMultiple J n M).ι ≫
      idealPowerQuotientMap J I n m h f) := by
    rw [idealPowerQuotientMap_π]
    infer_instance
  exact epi_of_epi (cokernel.π (C := X.Modules) (idealPowerMultiple J n M).ι) _

/-- `idealPowerQuotientMap` of the identity. -/
@[simp]
theorem idealPowerQuotientMap_id (J : X.IdealSheafData) (n : ℕ) (M : X.Modules) :
    idealPowerQuotientMap J J n n le_rfl (𝟙 M) = 𝟙 _ := by
  refine (cancel_epi (cokernel.π (C := X.Modules) (idealPowerMultiple J n M).ι)).1 ?_
  rw [idealPowerQuotientMap_π]
  simp

/-- `idealPowerQuotientMap` of a composition. -/
theorem idealPowerQuotientMap_comp (J : X.IdealSheafData) (n : ℕ)
    {M N P : X.Modules} (f : M ⟶ N) (g : N ⟶ P) :
    idealPowerQuotientMap J J n n le_rfl (f ≫ g) =
      idealPowerQuotientMap J J n n le_rfl f ≫ idealPowerQuotientMap J J n n le_rfl g := by
  refine (cancel_epi (cokernel.π (C := X.Modules) (idealPowerMultiple J n M).ι)).1 ?_
  rw [idealPowerQuotientMap_π, idealPowerQuotientMap_π_assoc, idealPowerQuotientMap_π,
    Category.assoc]

/-- The projection `M / J ^ m M ⟶ M / J ^ n M`, for `n ≤ m`. -/
def idealPowerQuotientDrop (J : X.IdealSheafData) {m n : ℕ} (h : n ≤ m) (M : X.Modules) :
    idealPowerQuotient J m M ⟶ idealPowerQuotient J n M :=
  idealPowerQuotientMap J J m n (Scheme.IdealSheafData.pow_le_pow_of_le J h) (𝟙 M)

/-- `idealPowerQuotientDrop` respects the projections from `M`. -/
@[reassoc]
theorem idealPowerQuotientDrop_π (J : X.IdealSheafData) {m n : ℕ} (h : n ≤ m)
    (M : X.Modules) :
    cokernel.π (C := X.Modules) (idealPowerMultiple J m M).ι ≫ idealPowerQuotientDrop J h M =
      cokernel.π (C := X.Modules) (idealPowerMultiple J n M).ι := by
  rw [idealPowerQuotientDrop, idealPowerQuotientMap_π]
  simp

/-- If `M ⟶ N` is an isomorphism, then so is `M / J ^ n M ⟶ N / J ^ n N`. -/
instance isIso_idealPowerQuotientMap (J : X.IdealSheafData) (n : ℕ)
    {M N : X.Modules} (e : M ≅ N) :
    IsIso (idealPowerQuotientMap J J n n le_rfl e.hom) :=
  ⟨idealPowerQuotientMap J J n n le_rfl e.inv, by
    rw [← idealPowerQuotientMap_comp, e.hom_inv_id, idealPowerQuotientMap_id], by
    rw [← idealPowerQuotientMap_comp, e.inv_hom_id, idealPowerQuotientMap_id]⟩

/-- If `M` is quasi-coherent, then so is `M / I ^ n M`. -/
instance isQuasicoherent_idealPowerQuotient (I : X.IdealSheafData) (n : ℕ)
    (M : X.Modules) [M.IsQuasicoherent] : (idealPowerQuotient I n M).IsQuasicoherent :=
  DCAG.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_cokernel
    (idealPowerMultiple I n M).ι

/-- If `M` is coherent on a locally Noetherian scheme, then so is `M / I ^ n M`. -/
instance isCoherent_idealPowerQuotient [IsLocallyNoetherian X] (I : X.IdealSheafData)
    (n : ℕ) (M : X.Modules) [M.IsCoherent] : (idealPowerQuotient I n M).IsCoherent := by
  have : M.IsQuasicoherent :=
    (DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent M).1
  exact DCAG.AlgebraicGeometry.CoherentSubquotients.isCoherent_of_epi
    (cokernel.π (C := X.Modules) (idealPowerMultiple I n M).ι)

/-- A submodule lies in the kernel of the projection to the quotient by it. -/
theorem submodule_le_kernelSubmodule_cokernel_π {M : X.Modules} (S : M.Submodule) :
    S ≤ kernelSubmodule (cokernel.π (C := X.Modules) S.ι) := by
  refine SheafOfModules.Submodule.le_iff.mpr fun U x hx ↦ ?_
  have key : ((cokernel.π (C := X.Modules) S.ι).val.app U).hom
      (((S.ι : (S.toSheafOfModules : X.Modules) ⟶ M).val.app U).hom ⟨x, hx⟩) = 0 :=
    congrArg (fun t : (S.toSheafOfModules : X.Modules) ⟶ cokernel (C := X.Modules) S.ι ↦
      (t.val.app U).hom ⟨x, hx⟩) (cokernel.condition (C := X.Modules) S.ι)
  have hz : ((cokernel.π (C := X.Modules) S.ι).val.app U).hom x = 0 := key
  change ((cokernel.π (C := X.Modules) S.ι).val.app U).hom x ∈
    (⊥ : (cokernel (C := X.Modules) S.ι).Submodule).toSubmodule.obj U
  rw [hz]
  exact Submodule.zero_mem _

/-- On an affine open `U`, `I(U) ^ n` annihilates the sections of `M / I ^ n M`. -/
theorem pow_smul_top_idealPowerQuotient_eq_bot (I : X.IdealSheafData) (n : ℕ)
    (M : X.Modules) [M.IsQuasicoherent] (U : X.affineOpens) :
    I.ideal U ^ n • (⊤ : Submodule Γ(X, U.1) Γ(idealPowerQuotient I n M, U.1)) = ⊥ := by
  refine le_antisymm (Submodule.smul_le.2 fun a ha x _ ↦ ?_) bot_le
  obtain ⟨y, hy⟩ : ∃ y, (cokernel.π (C := X.Modules)
      (idealPowerMultiple I n M).ι).app U.1 y = x :=
    DCAG.SectionEpiAffine.surjective_app_of_isAffineOpen X
      (cokernel.π (C := X.Modules) (idealPowerMultiple I n M).ι) U.1 U.2 x
  have hmem : a • y ∈ (idealPowerMultiple I n M).toSubmodule.obj (op U.1) :=
    (idealPowerMultiple_le_iff I n M _).1 le_rfl U
      (Submodule.smul_mem_smul ha (Submodule.mem_top (x := y)))
  have hker := SheafOfModules.Submodule.le_iff.mp
    (submodule_le_kernelSubmodule_cokernel_π (idealPowerMultiple I n M)) (op U.1) hmem
  rw [kernelSubmodule_toSubmodule_obj] at hker
  refine (Submodule.mem_bot _).2 ?_
  calc a • x
      = a • (cokernel.π (C := X.Modules) (idealPowerMultiple I n M).ι).app U.1 y := by rw [hy]
    _ = (cokernel.π (C := X.Modules) (idealPowerMultiple I n M).ι).app U.1 (a • y) :=
        (Scheme.Modules.Hom.app_smul _ a y).symm
    _ = 0 := hker

/-- `I ^ n (M / I ^ n M) = 0`. -/
theorem idealPowerMultiple_idealPowerQuotient_eq_bot (I : X.IdealSheafData) (n : ℕ)
    (M : X.Modules) [M.IsQuasicoherent] :
    idealPowerMultiple I n (idealPowerQuotient I n M) = ⊥ := by
  refine le_antisymm ((idealPowerMultiple_le_iff I n _ ⊥).2 fun U ↦ ?_) bot_le
  rw [pow_smul_top_idealPowerQuotient_eq_bot I n M U]
  exact bot_le

/-- The projection to the quotient by zero is an isomorphism. -/
theorem isIso_cokernel_π_of_eq_bot {M : X.Modules} (S : M.Submodule) (h : S = ⊥) :
    IsIso (cokernel.π (C := X.Modules) S.ι) := by
  subst h
  exact cokernel.π_of_zero ((Category.id_comp _).symm.trans (comp_sheafBot_ι_eq_zero (𝟙 _)))

/-- If `I ^ n M = 0`, then `M ⟶ M / I ^ n M` is an isomorphism. -/
theorem isIso_cokernel_π_of_idealPowerMultiple_eq_bot (I : X.IdealSheafData) (n : ℕ)
    (M : X.Modules) (hbot : idealPowerMultiple I n M = ⊥) :
    IsIso (cokernel.π (C := X.Modules) (idealPowerMultiple I n M).ι) :=
  isIso_cokernel_π_of_eq_bot _ hbot

/-- The quotient of `M / I ^ n M` by its multiple by `I ^ n` is `M / I ^ n M`. -/
instance isIso_cokernel_π_idealPowerQuotient (I : X.IdealSheafData) (n : ℕ)
    (M : X.Modules) [M.IsQuasicoherent] :
    IsIso (cokernel.π (C := X.Modules)
      (idealPowerMultiple I n (idealPowerQuotient I n M)).ι) :=
  isIso_cokernel_π_of_idealPowerMultiple_eq_bot I n _
    (idealPowerMultiple_idealPowerQuotient_eq_bot I n M)

end DCAG.Algebraization

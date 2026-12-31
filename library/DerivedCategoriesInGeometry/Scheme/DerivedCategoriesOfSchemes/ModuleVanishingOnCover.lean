/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/QuasicoherentComplexDevissage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Preliminaries.DerivedCategories.DerivedCategory.RightAcyclicComposition
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import Preliminaries.SheavesOfModules.Flat.TensorPreservesMono
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyComparison.Basic
public import SchemeTheory.Divisors.AssociatedPoints.MinimalSupport
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.Divisors.GenericPointSheaf.Sections
public import SchemeTheory.LimitsOfSchemes.BaseChangeVanishing
public import SchemeTheory.LimitsOfSchemes.CohomologyLinear
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Openness
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.Normalization.Affine

/-!
# Vanishing of modules on the opens of a cover

A module on a scheme is zero if its restrictions to the members of an open cover are zero. An exact
functor that maps a morphism to an isomorphism maps its kernel and its cokernel to zero.

## Main results

* `DCAG.DerivedQCoh.isZero_schemeModules_of_cover`: a module that vanishes on every member of an
  open cover is zero.
* `DCAG.DerivedQCoh.isZero_map_kernel_cokernel_of_isIso`: the kernel and the cokernel of a morphism
  that an exact functor inverts are mapped to zero.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.DerivedQCoh

/-! ### Vanishing of a module on the opens of a cover -/

section Vanishing

/-- A module on a scheme vanishes exactly when all of its modules of sections do. -/
theorem isZero_schemeModules_iff (X : Scheme.{u}) (M : X.Modules) :
    IsZero M ↔ ∀ V : X.Opens, IsZero Γ(M, V) := by
  constructor
  · intro h V
    let : ((Scheme.Modules.toPresheaf X) ⋙
        (evaluation _ _).obj (.op V)).PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
    exact ((Scheme.Modules.toPresheaf X) ⋙ (evaluation _ _).obj (.op V)).map_isZero h
  · intro h
    apply (IsZero.iff_id_eq_zero M).2
    apply Scheme.Modules.hom_ext
    intro V
    exact (h V).eq_of_src _ _

/-- The restriction of a module to an open `U` vanishes exactly when its sections over every open
contained in `U` do. -/
theorem isZero_restrict_iff {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) :
    IsZero (M.restrict U.ι) ↔ ∀ V : X.Opens, V ≤ U → IsZero Γ(M, V) := by
  rw [isZero_schemeModules_iff]
  constructor
  · intro h V hV
    have := (h (U.ι ⁻¹ᵁ V)).of_iso (M.restrictAppIso U.ι (U.ι ⁻¹ᵁ V)).symm
    simpa [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_of_le_right hV] using this
  · intro h V
    refine (h _ ?_).of_iso (M.restrictAppIso U.ι V)
    simpa using U.ι.image_le_opensRange V

/-- A module vanishing on every open of a cover vanishes. -/
theorem isZero_schemeModules_of_cover {X : Scheme.{u}} (M : X.Modules)
    {ι : Type*} (U : ι → X.Opens) (hU : iSup U = ⊤)
    (h : ∀ i, IsZero (M.restrict (U i).ι)) : IsZero M := by
  apply (isZero_schemeModules_iff X M).2
  intro V
  apply (IsZero.iff_id_eq_zero _).2
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro s
  apply M.isSheaf.section_ext
  intro x hx
  have hxU : x ∈ iSup U := by
    rw [hU]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hxU
  refine ⟨V ⊓ U i, inf_le_left, ⟨hx, hi⟩, ?_⟩
  simpa using ConcreteCategory.congr_hom
    (((isZero_restrict_iff M (U i)).1 (h i) (V ⊓ U i) inf_le_right).eq_of_src (𝟙 _) 0)
    (M.presheaf.map (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op s)

end Vanishing

/-! ### Kernels and cokernels under an exact functor -/

/-- An exact functor carrying a morphism to an isomorphism kills its kernel and its cokernel. -/
lemma isZero_map_kernel_cokernel_of_isIso
    {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {K L : A} (c : K ⟶ L) [IsIso (F.map c)] :
    IsZero (F.obj (kernel c)) ∧ IsZero (F.obj (cokernel c)) :=
  ⟨(isZero_kernel_of_mono (F.map c)).of_iso (PreservesKernel.iso F c),
    (isZero_cokernel_of_epi (F.map c)).of_iso (PreservesCokernel.iso F c)⟩

end DCAG.DerivedQCoh

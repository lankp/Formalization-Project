/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleMapSurjectivityLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.OpenSubspaceFactorization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ModulePullbackSupportEquality
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleFiniteTypeQuotient
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsUnconditional

/-!
# The open subspace where a map of quasi-coherent modules is surjective

Let `u : 𝓖 ⟶ 𝓕` be a map of quasi-coherent modules on an algebraic space `X`, with `𝓕` of finite
type.  The complement of the support of the cokernel of `u` is an open subspace of `X`.  A morphism
from a scheme to `X` factors through it if and only if the pullback of `u` is surjective.

## Main definitions

* `AlgebraicGeometry.Space.surjectivityLocus`: the subfunctor of `X` on the complement of the
  support of the cokernel of `u`.

## Main results

* `AlgebraicGeometry.Space.isOpenSubspace_surjectivityLocus`: it is an open subspace.
* `AlgebraicGeometry.Space.exists_factor_surjectivityLocus_iff`: the morphisms from schemes that
  factor through it.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 09TP, 03BZ, 07TZ
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local instance] pointTopology

variable {X : AlgebraicSpaces B S hS} {𝓖 𝓕 : Modules.{u, u} B S hS X.1 X.2} (u : 𝓖 ⟶ 𝓕)

/-- The cokernel of `u`, as a module on `X`. -/
abbrev surjectivityCokernel : Modules.{u, u} B S hS X.1 X.2 := cokernel u

/-- The locus where `u` is surjective: the subfunctor of the sections of `X` whose points lie
outside the support of the cokernel of `u`.  It is an open subspace if `𝓕` is of finite type. -/
def surjectivityLocus : Subfunctor X.1 :=
  openSubspaceOfPoints B S hS X.1
    (supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj (surjectivityCokernel u)))ᶜ

/-- The locus where a map of modules to a module of finite type is surjective is an open
subspace. -/
theorem isOpenSubspace_surjectivityLocus (h𝓕 : SheafOfModules.IsFiniteTypeOnSite 𝓕) :
    IsOpenSubspace B S hS (surjectivityLocus u) := by
  have := isFiniteTypeOnSite_cokernel_of_isFiniteTypeOnSite B S hS X.1 X.2 u h𝓕
  exact isOpenSubspace_openSubspaceOfPoints B S hS X.2 _
    (isClosed_supportOfSheaf_of_isFiniteTypeOnSite B S hS X.1 X.2
      (surjectivityCokernel u)).isOpen_compl

/-- Let `u : 𝓖 ⟶ 𝓕` be a map of quasi-coherent modules on `X`, with `𝓕` of finite type.  A morphism
`t : A ⟶ X` from a scheme of the site factors through the locus where `u` is surjective if and only
if the pullback of `u` along `t` is an epimorphism. -/
theorem exists_factor_surjectivityLocus_iff [𝓖.IsQuasicoherentOnSite]
    [𝓕.IsQuasicoherentOnSite] (h𝓕 : SheafOfModules.IsFiniteTypeOnSite 𝓕)
    {A : BigFppfOver B S hS} (t : yoneda.obj A ⟶ X.1) :
    (∃ k : yoneda.obj A ⟶ (surjectivityLocus u).toFunctor, k ≫ (surjectivityLocus u).ι = t) ↔
      Epi ((modulePullback B S hS (ObjectProperty.homMk t :
        (⟨yoneda.obj A, isAlgebraicSpace_yoneda B S hS A⟩ : AlgebraicSpaces B S hS) ⟶ X)).map
          u) := by
  set g : (⟨yoneda.obj A, isAlgebraicSpace_yoneda B S hS A⟩ : AlgebraicSpaces B S hS) ⟶ X :=
    ObjectProperty.homMk t with hg
  have hft := isFiniteTypeOnSite_cokernel_of_isFiniteTypeOnSite B S hS X.1 X.2 u h𝓕
  have hqc : (surjectivityCokernel u).IsQuasicoherentOnSite :=
    isQuasicoherentOnSite_cokernel B S hS X.1 X.2 u
  rw [surjectivityLocus, exists_factor_openSubspaceOfPoints_iff,
    Set.subset_compl_iff_disjoint_left, ← Set.preimage_eq_empty_iff]
  have hsupp := supportOfSheaf_modulePullback_eq B S hS g (surjectivityCokernel u) hqc hft
  have hpts : pointsMap B S hS (yoneda.obj A) t = pointsMap B S hS
      (⟨yoneda.obj A, isAlgebraicSpace_yoneda B S hS A⟩ : AlgebraicSpaces B S hS).1 g.hom := rfl
  rw [hpts, ← hsupp, supportOfSheaf_eq_empty_iff_isZero]
  have hadj := modulePullbackAdjunction B S hS g
  have := hadj.isLeftAdjoint
  have : PreservesColimitsOfSize.{0, 0} (modulePullback B S hS g) :=
    hadj.leftAdjoint_preservesColimits
  rw [Preadditive.epi_iff_isZero_cokernel]
  exact (PreservesCokernel.iso (modulePullback B S hS g) u).isZero_iff

end AlgebraicGeometry.Space

end

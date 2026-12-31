/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/CoherentQuotientOfTwists.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.MorphismsOfSchemes.ProjectiveSpace.AmpleTwistingSheaf
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.PropertiesOfSchemes.AmpleLocalGeneration.FromExtension
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction

/-!
# Quotients of sums of twists

A quasi-coherent module of finite type on projective space over an affine scheme is a quotient of a
finite direct sum of twists `𝒪(d₁) ⊕ ⋯ ⊕ 𝒪(d_r)`.

## Main results

* `exists_epi_biproduct_tensorPowModule`: this statement.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01YS
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Ample DCAG.AmpleProjectiveImmersion

universe u

namespace DCAG.ProjectiveSpace

/-- A quasi-coherent module of finite type on projective space over an affine scheme is a quotient
of a finite direct sum of twists `𝒪(d₁) ⊕ ⋯ ⊕ 𝒪(d_r)`, with all `dⱼ` below a given bound. -/
@[stacks 01YS "assertion (1)"]
theorem exists_epi_biproduct_tensorPowModule (n : ℕ) (S : Scheme.{u}) [IsAffine S] (k : ℤ)
    (F : (projectiveSpaceOver n S).Modules) (hFqc : F.IsQuasicoherent)
    (hFft : SheafOfModules.IsFiniteType.{u, u, u} F) :
    ∃ (r : ℕ) (d : Fin r → ℤ)
      (b : Bicone fun j : Fin r ↦ tensorPowModule (projectiveSpaceOver n S)
        (projectiveSpaceTwistingSheaf n S) (d j))
      (_ : b.IsBilimit) (p : b.pt ⟶ F), Epi p ∧ ∀ j, d j ≤ k := by
  obtain ⟨T, r, d, b, hb, he, hexact, hX3, hqc, hd⟩ :=
    DCAG.AmpleLocalGeneration.isQuotientOfNegativeTwists_of_isAmple
      (projectiveSpaceTwistingSheaf n S)
      (DCAG.ProjectiveSpace.isAmple_projectiveSpaceTwistingSheaf n S) (-k) F hFqc hFft
  subst hX3
  refine ⟨r, fun j ↦ -(d j), b, hb, he.inv ≫ T.g, ?_, fun j ↦ by linarith [hd j]⟩
  have : Epi T.g := hexact.epi_g
  infer_instance

end DCAG.ProjectiveSpace

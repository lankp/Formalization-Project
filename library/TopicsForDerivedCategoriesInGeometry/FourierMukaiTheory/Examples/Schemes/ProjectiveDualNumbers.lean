/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Dimension.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Kernels.ProjectiveBundle
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Dimension.Charts
import Preliminaries.CommutativeAlgebra.TrivSqZeroExt
import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.LocallyFree
import SchemeTheory.MoreOnMorphisms.SmoothAscent
import SchemeTheory.Schemes.ResidueField
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.NonSmoothCubic
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.ProjectiveBundleZeroKernel
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Schemes.CuspidalCubic

/-!
# Projective space over the dual numbers

A projective bundle over a Noetherian scheme with Cohen–Macaulay local rings is Cohen–Macaulay.  So
`ℙ^r` over `k[ε]`, for a field `k`, is a proper Cohen–Macaulay scheme over `k`; it is
equidimensional of dimension `r`, and not regular.

## Main results

* `DCAG.Examples.isCohenMacaulay_projectiveBundleObject`: projective bundles.
* `DCAG.Examples.isProperHom_projectiveSpaceObject_and_not_isRegularSpace`,
  `DCAG.Examples.isCohenMacaulay_projectiveSpaceObject` and
  `DCAG.Examples.topologicalKrullDim_projectiveSpaceObject_and_isEquidimensional`: the
  projective space `ℙ^r` over `k[ε]`.

### Hypotheses shown to hold together

* [Lan26k, Theorem 1.2, Proposition 6.15]: a proper algebraic space over a field that is
  Cohen–Macaulay and equidimensional, of positive dimension, and not regular.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Theorem 1.2 and
  Proposition 6.15.
* [Stacks Project, Tag 045J](https://stacks.math.columbia.edu/tag/045J)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry (yonedaSpace)
open DCAG.AlgebraicSpace
open DCAG.RelativeProj
open scoped DualNumber

namespace DCAG.Examples

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Bundle

variable (T : BigFppfOver B S hS) (ℰ : ((BigFppfOver.toScheme B S hS).obj T).Modules)
  [SheafOfModules.IsFiniteLocallyFree.{u, u, u} ℰ]
  [_root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T)]

/-- The projective bundle of a vector bundle of positive rank over a Noetherian scheme with
Cohen–Macaulay local rings is Cohen–Macaulay. -/
theorem isCohenMacaulay_projectiveBundleObject (hℰ : ∀ y, ℰ.fiberRank y ≠ 0)
    (h : ∀ t : (BigFppfOver.toScheme B S hS).obj T,
      IsCohenMacaulayLocalRing (((BigFppfOver.toScheme B S hS).obj T).presheaf.stalk t)) :
    AlgebraicSpace.IsCohenMacaulay (yonedaSpace B S hS (projectiveBundleObject T ℰ)) := by
  have := isProper_projectiveBundleToBase _ ℰ
  have := smooth_projectiveBundleToBase ℰ hℰ
  have hP : _root_.AlgebraicGeometry.IsNoetherian (projectiveBundle _ ℰ) :=
    { toIsLocallyNoetherian :=
        LocallyOfFiniteType.isLocallyNoetherian (projectiveBundleToBase _ ℰ)
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (projectiveBundleToBase _ ℰ) }
  have : _root_.AlgebraicGeometry.IsNoetherian
      ((BigFppfOver.toScheme B S hS).obj (projectiveBundleObject T ℰ)) := hP
  exact isCohenMacaulay_yonedaSpace _ fun p ↦
    isCohenMacaulayLocalRing_stalk_of_smooth (projectiveBundleToBase _ ℰ) p (h _)

end Bundle

section DualNumbers

variable {k : Type u} [Field k] (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S)

/-- The projective space `ℙ^r` over `k[ε]` is proper over `k`, and not regular. -/
theorem isProperHom_projectiveSpaceObject_and_not_isRegularSpace (r : ℕ) :
    IsProperHom (projectiveSpaceHom hS hk σ r ≫ overFieldHom hS hk σ (dualNumberHom k)) ∧
      ¬ IsRegularSpace (yonedaSpace B S hS
        (projectiveBundleObject (dualNumberObject hS hk σ) (freeBundle hS hk σ r))) :=
  ⟨isProper_comp' B S hS _ _ (yonedaSpace B S hS _).2 (AlgebraicSpace.fieldSpace hS hk σ).2
      (isProperHom_projectiveBundleHom _ (freeBundle hS hk σ r))
      (isProperHom_overFieldHom hk σ (dualNumberHom k)),
    not_isRegularSpace_projectiveBundleObject _ (freeBundle hS hk σ r)
      (fiberRank_freeBundle_ne_zero hk σ r)
      (isQuasiExcellentSpace_and_not_isRegular_dualNumberObject hk σ).2⟩

/-- The projective space `ℙ^r` over `k[ε]` is Cohen–Macaulay. -/
theorem isCohenMacaulay_projectiveSpaceObject (r : ℕ) :
    AlgebraicSpace.IsCohenMacaulay (yonedaSpace B S hS
      (projectiveBundleObject (dualNumberObject hS hk σ) (freeBundle hS hk σ r))) :=
  isCohenMacaulay_projectiveBundleObject _ (freeBundle hS hk σ r)
    (fiberRank_freeBundle_ne_zero hk σ r) fun t ↦ by
    have : IsArtinianRing k[ε] := IsArtinianRing.of_finite k k[ε]
    let x : PrimeSpectrum k[ε] := t
    let : Algebra k[ε] ((Spec (.of k[ε])).presheaf.stalk t) :=
      StructureSheaf.stalkAlgebra (R := k[ε]) t
    have : IsLocalization.AtPrime ((Spec (.of k[ε])).presheaf.stalk t) x.asIdeal :=
      StructureSheaf.IsLocalization.to_stalk (R := k[ε]) x
    have : IsArtinianRing ((Spec (.of k[ε])).presheaf.stalk t) :=
      (IsArtinianRing.localization_surjective x.asIdeal.primeCompl _).isArtinianRing
    exact (isCohenMacaulayLocalRing_iff_isMaximalCohenMacaulay _).2
      (Module.isMaximalCohenMacaulay_self_of_ringKrullDim_eq_zero
        (le_antisymm ((Order.krullDimLE_iff _ _).1 (isArtinianRing_iff_krullDimLE_zero.1 this))
          ringKrullDim_nonneg_of_nontrivial))

/-- The projective space `ℙ^r` over `k[ε]` is homeomorphic to its fibre over the point of
`Spec k[ε]`, the projective space over the residue field. -/
theorem nonempty_homeomorph_projectiveSpaceObject (r : ℕ)
    (t : (BigFppfOver.toScheme B S hS).obj (dualNumberObject hS hk σ)) :
    Nonempty (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1))
        (((BigFppfOver.toScheme B S hS).obj (dualNumberObject hS hk σ)).residueField t)) ≃ₜ
      (BigFppfOver.toScheme B S hS).obj
        (projectiveBundleObject (dualNumberObject hS hk σ) (freeBundle hS hk σ r))) := by
  let T := dualNumberObject hS hk σ
  have : Subsingleton ((BigFppfOver.toScheme B S hS).obj T) :=
    have : IsArtinianRing k[ε] := IsArtinianRing.of_finite k k[ε]
    have : Ring.KrullDimLE 0 k[ε] := isArtinianRing_iff_krullDimLE_zero.1 this
    inferInstanceAs (Subsingleton (PrimeSpectrum k[ε]))
  obtain ⟨φ, sq, -⟩ := DCAG.ProjectiveBundleFibre.exists_isPullback_projectiveBundle
    (freeBundle hS hk σ r) r t
  have h₁ : IsClosedImmersion (((BigFppfOver.toScheme B S hS).obj T).fromSpecResidueField t) :=
    AlgebraicGeometry.Scheme.isClosedImmersion_fromSpecResidueField (isClosed_discrete _)
  have h₂ : Surjective (((BigFppfOver.toScheme B S hS).obj T).fromSpecResidueField t) :=
    ⟨fun y ↦ ⟨default, Subsingleton.elim _ _⟩⟩
  have h₃ : IsClosedImmersion φ := MorphismProperty.of_isPullback sq.flip h₁
  have h₄ : Surjective φ := MorphismProperty.of_isPullback sq.flip h₂
  exact ⟨φ.isClosedEmbedding.isEmbedding.toHomeomorphOfSurjective φ.surjective⟩

/-- The projective space `ℙ^r` over `k[ε]` has dimension `r` and is equidimensional. -/
theorem topologicalKrullDim_projectiveSpaceObject_and_isEquidimensional (r : ℕ) :
    topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj
        (projectiveBundleObject (dualNumberObject hS hk σ) (freeBundle hS hk σ r))) = r ∧
      AlgebraicSpace.IsEquidimensional (yonedaSpace B S hS
        (projectiveBundleObject (dualNumberObject hS hk σ) (freeBundle hS hk σ r))) := by
  let T := dualNumberObject hS hk σ
  let ℰ := freeBundle hS hk σ r
  have hP := DCAG.ProjectiveBundleFibre.isProper_projectiveBundleToBase_of_rank ℰ r
  have : Nonempty ((BigFppfOver.toScheme B S hS).obj T) :=
    inferInstanceAs (Nonempty (PrimeSpectrum k[ε]))
  obtain ⟨t⟩ := this
  obtain ⟨e⟩ := nonempty_homeomorph_projectiveSpaceObject hk σ r t
  let P := projectiveBundleObject T ℰ
  have hk' : LocallyOfFiniteType (dualNumberHom k) :=
    (inferInstance : IsProper (dualNumberHom k)).toLocallyOfFiniteType
  let g : (BigFppfOver.toScheme B S hS).obj P ⟶ Spec (.of k) :=
    projectiveBundleToBase _ ℰ ≫ dualNumberHom k
  have : LocallyOfFiniteType g :=
    MorphismProperty.comp_mem _ (projectiveBundleToBase _ ℰ) (dualNumberHom k)
      hP.toLocallyOfFiniteType hk'
  have hd := DCAG.ProjectiveSpace.equidimensional_and_topologicalKrullDim_proj_fin
    (((BigFppfOver.toScheme B S hS).obj T).residueField t) r.succ_pos
  refine ⟨?_, (AlgebraicSpace.isEquidimensional_yonedaSpace_iff g).2
    (.of_homeomorph e.symm hd.1)⟩
  exact (IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph).symm.trans
    (hd.2.trans (by simp))

end DualNumbers

end DCAG.Examples

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/LocallyFreeFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.Sheaf
public import SchemeTheory.ChowHomologyAndChernClasses.ProjectiveBundle.Flat
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceSurjective
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpace.StandardAffineChart
public import SchemeTheory.ConstructionsOfSchemes.SymGenDegreeOne.ProjectiveBundleTwists
public import SchemeTheory.Descent.FiniteLocallyFree.FpqcDescent
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.ProjectiveBundle.Proper
public import SchemeTheory.MorphismsOfSchemes.AmpleImmersionReduction.Charts
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.ProjectiveSpaceImmersion
public import SchemeTheory.MorphismsOfSchemes.Projective.BaseChange

/-!
# The projective bundle of a finite locally free sheaf is locally a projective space

Let `ℰ` be a finite locally free sheaf of rank `n + 1` on a scheme `X` and `π : ℙ(ℰ) ⟶ X` its
projective bundle.

## Main definitions

* `DCAG.ProjectiveBundle.IsLocallyProjectiveSpace`: a morphism that is, locally on its target, a
  projective space `ℙᵐ`.

## Main results

* `DCAG.ProjectiveBundle.exists_iso_morphismRestrict_free`: every point of `X` has an open
  neighbourhood over which `π` is the projective bundle of the free sheaf of rank `n + 1`.
* `DCAG.ProjectiveBundle.IsLocallyProjectiveSpace.surjective`: such a morphism is surjective.

## References

* [Stacks Project, Tag 02TX](https://stacks.math.columbia.edu/tag/02TX)
* [Stacks Project, Tag 01O3](https://stacks.math.columbia.edu/tag/01O3)
* [Stacks Project, Tag 01OE](https://stacks.math.columbia.edu/tag/01OE)
* [Stacks Project, Tag 0FH9](https://stacks.math.columbia.edu/tag/0FH9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.SymGraded

universe u

namespace DCAG.ProjectiveBundle

variable {X : Scheme.{u}} (E : X.Modules) (hqc : IsQuasicoherentPieces E)

/-- If `ℰ` is free of rank `n + 1` over the open `U`, then the part of `ℙ(ℰ)` over `U` is isomorphic
over `U` to the projective bundle of the free sheaf of rank `n + 1`. -/
theorem exists_iso_morphismRestrict_of_restrict_free [E.IsQuasicoherent] (n : ℕ) (U : X.Opens)
    (hfree : Nonempty (E.restrict U.ι ≅
      SheafOfModules.free.{u} (R := U.toScheme.ringCatSheaf) (ULift.{u} (Fin (n + 1))))) :
    ∃ Φ : (relativeProj (schemeSheafGradedAlgebra (freeModule (X := U.toScheme)
        (coordIndex.{u} n)) (isQuasicoherentPieces_free (X := U.toScheme)
          (coordIndex.{u} n)))).scheme ≅
        ((relativeProj (schemeSheafGradedAlgebra E hqc)).toBase ⁻¹ᵁ U).toScheme,
      Φ.hom ≫ ((relativeProj (schemeSheafGradedAlgebra E hqc)).toBase ∣_ U) =
        (relativeProj (schemeSheafGradedAlgebra (freeModule (X := U.toScheme)
          (coordIndex.{u} n)) (isQuasicoherentPieces_free (X := U.toScheme)
            (coordIndex.{u} n)))).toBase := by
  have hE : freeModule (X := U.toScheme) (coordIndex.{u} n) ≅
      (Scheme.Modules.pullback U.ι).obj E :=
    hfree.some.symm ≪≫ (Scheme.Modules.restrictFunctorIsoPullback U.ι).app E
  obtain ⟨e, he⟩ := AlgebraicGeometry.projectiveBundleBaseChangeComparison U.ι E hqc
    (freeModule (X := U.toScheme) (coordIndex.{u} n)) (isQuasicoherentPieces_free _) hE
  have hsq := isPullback_morphismRestrict (relativeProj (schemeSheafGradedAlgebra E hqc)).toBase U
  let e' : (relativeProj (schemeSheafGradedAlgebra (freeModule (X := U.toScheme)
      (coordIndex.{u} n)) (isQuasicoherentPieces_free (X := U.toScheme)
        (coordIndex.{u} n)))).scheme ≅
      pullback U.ι (relativeProj (schemeSheafGradedAlgebra E hqc)).toBase := e
  have he' : e'.hom ≫ pullback.fst U.ι (relativeProj (schemeSheafGradedAlgebra E hqc)).toBase =
      (relativeProj (schemeSheafGradedAlgebra (freeModule (X := U.toScheme)
        (coordIndex.{u} n)) (isQuasicoherentPieces_free (X := U.toScheme)
          (coordIndex.{u} n)))).toBase := he
  refine ⟨e' ≪≫ hsq.isoPullback.symm, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, IsPullback.isoPullback_inv_fst]
  exact he'

/-- A finite locally free sheaf of rank `r` is free of rank `r` on a neighbourhood of each point. -/
theorem exists_restrict_free (r : ℕ)
    [hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E r] (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U), Nonempty (E.restrict U.ι ≅
      SheafOfModules.free.{u} (R := U.toScheme.ringCatSheaf) (ULift.{u} (Fin r))) :=
  (AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_iff E r).mpr hE x

/-- Let `ℰ` be finite locally free of rank `n + 1`. Every point has an open neighbourhood `U` such
that the part of `ℙ(ℰ)` over `U` is isomorphic over `U` to the projective bundle of the free sheaf
of rank `n + 1`. -/
theorem exists_iso_morphismRestrict_free (n : ℕ)
    [hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E (n + 1)]
    (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U)
      (Φ : (relativeProj (schemeSheafGradedAlgebra (freeModule (X := U.toScheme)
        (coordIndex.{u} n)) (isQuasicoherentPieces_free (X := U.toScheme)
          (coordIndex.{u} n)))).scheme ≅
        ((relativeProj (schemeSheafGradedAlgebra E hqc)).toBase ⁻¹ᵁ U).toScheme),
      Φ.hom ≫ ((relativeProj (schemeSheafGradedAlgebra E hqc)).toBase ∣_ U) =
        (relativeProj (schemeSheafGradedAlgebra (freeModule (X := U.toScheme)
          (coordIndex.{u} n)) (isQuasicoherentPieces_free (X := U.toScheme)
            (coordIndex.{u} n)))).toBase := by
  have := AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree E (n + 1)
  have : E.IsQuasicoherent :=
    DCAG.AlgebraicGeometry.CoherenceCriteria.isQuasicoherent_of_isFiniteLocallyFree E
  obtain ⟨U, hxU, hfree⟩ := exists_restrict_free E (n + 1) x
  obtain ⟨Φ, hΦ⟩ := exists_iso_morphismRestrict_of_restrict_free E hqc n U hfree
  exact ⟨U, hxU, Φ, hΦ⟩

section LocallyProjectiveSpace

variable {H P : Scheme.{u}} (f : H ⟶ P) (m : ℕ)

/-- **`f : H ⟶ P` is Zariski-locally on `P` the projective space `ℙᵐ`**: every point of `P` has
an open neighbourhood `V` with an isomorphism `f⁻¹V ≅ ℙᵐ_V` over `V`. -/
def IsLocallyProjectiveSpace : Prop :=
  ∀ y : P, ∃ (V : P.Opens) (_ : y ∈ V) (e : (f ⁻¹ᵁ V).toScheme ≅ projectiveSpaceOver m V.toScheme),
    e.hom ≫ (projectiveSpaceOver m V.toScheme ↘ V.toScheme) = f ∣_ V

variable {f m}

/-- **A morphism which is Zariski-locally on the target a projective space is surjective**: the
fibre over a point of a chart `V` is the fibre of `ℙᵐ_V ⟶ V`, which is nonempty. -/
theorem IsLocallyProjectiveSpace.surjective (hbundle : IsLocallyProjectiveSpace f m) :
    Surjective f := by
  refine ⟨fun y => ?_⟩
  obtain ⟨V, hyV, e, he⟩ := hbundle y
  obtain ⟨z, hz⟩ := (projectiveSpaceOver.surjective m V.toScheme).surj ⟨y, hyV⟩
  refine ⟨(f ⁻¹ᵁ V).ι (e.inv z), ?_⟩
  rw [← Scheme.Hom.comp_apply, ← morphismRestrict_ι, ← he, Scheme.Hom.comp_apply,
    ← Scheme.Hom.comp_apply e.inv, Iso.inv_hom_id_assoc, hz]
  rfl

end LocallyProjectiveSpace

end DCAG.ProjectiveBundle

end

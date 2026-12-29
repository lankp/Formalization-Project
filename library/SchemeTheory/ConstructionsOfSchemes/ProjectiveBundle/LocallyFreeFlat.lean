/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/LocallyFreeFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.FiniteLocallyFree.FpqcDescent
public import SchemeTheory.ChowHomologyAndChernClasses.ProjectiveBundle.FlatAndRelativeDimension
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.MorphismsOfSchemes.Projective.BaseChange
public import SchemeTheory.Divisors.ProjectiveBundle.Proper
public import SchemeTheory.ConstructionsOfSchemes.SymAlgebraQcohPieces.Basic
public import SchemeTheory.ConstructionsOfSchemes.SymGenDegreeOne.ProjectiveBundleTwists
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.Sheaf
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpace.StandardAffineChart
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.ProjectiveSpaceMorphism
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# The projection of the projective bundle of a finite locally free module

Let `ℰ` be a module on a scheme `X`, finite locally free of constant rank `n + 1`, and
`π : 𝐏(ℰ) ⟶ X` the projection of its projective bundle, the relative `Proj` of `Sym(ℰ)`. This
file proves that `π` is flat, locally of finite type, and of relative dimension `n`: three of
the four assertions of Tag 02TX, now for an arbitrary finite locally free `ℰ` of constant rank
rather than a free one.

All three are local on the base. Over an open `V` on which `ℰ` is free of rank `n + 1`, the
part `π ⁻¹ V` of the bundle lying over `V` is the bundle `𝐏(𝒪_V^{n+1})`, by an isomorphism over
`V`: Tag 01O3's base-change comparison at the open immersion `V ⟶ X`, followed by the cartesian
square of the restriction of `π` to `V`. The free bundle is flat, locally of finite type and of
relative dimension `n` (Stacks 01OE), and these transport.

## Main results

* `DCAG.ProjectiveBundle.exists_iso_morphismRestrict_free`: over a neighbourhood of every
  point, `π` is the projection of the projective bundle of a free module.

## References

* [Stacks Project, Tag 02TX](https://stacks.math.columbia.edu/tag/02TX)
* [Stacks Project, Tag 01O3](https://stacks.math.columbia.edu/tag/01O3)
* [Stacks Project, Tag 01OE](https://stacks.math.columbia.edu/tag/01OE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.SymGraded

universe u

namespace DCAG.ProjectiveBundle

variable {X : Scheme.{u}} (E : X.Modules) (hqc : IsQuasicoherentPieces E)

/-- **Over an open on which `ℰ` is free of rank `n + 1`, the bundle is the bundle of the free
module.** The part `π ⁻¹ U` of `𝐏(ℰ)` lying over `U` is `𝐏(𝒪_U^{n+1})`, by an isomorphism
carrying the projection of the latter to the restriction of `π`: Tag 01O3's base-change
comparison at the open immersion `U ⟶ X`, followed by the cartesian square of `π ∣_ U`. -/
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

/-- Every point of the base has an open neighbourhood on which a module finite locally free of
rank `r` is free of rank `r`: the pointwise form of Tag 01C6's rank predicate. -/
theorem exists_restrict_free (r : ℕ)
    [hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E r] (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U), Nonempty (E.restrict U.ι ≅
      SheafOfModules.free.{u} (R := U.toScheme.ringCatSheaf) (ULift.{u} (Fin r))) :=
  (AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_iff E r).mpr hE x

/-- **Over a neighbourhood of every point, the projective bundle of a module finite locally free
of rank `n + 1` is the projective bundle of the free module of that rank**, by an isomorphism
over the neighbourhood. -/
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

end DCAG.ProjectiveBundle

end

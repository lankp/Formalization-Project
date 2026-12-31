/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoherentImageBaseIso/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.MayerVietorisHgroup.Basic
public import Preliminaries.DerivedCategories.ShortComplex.MapHomologyPi
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImageQcqs.Qcqs
public import SchemeTheory.LocalCohomology.CoherentPushforwardCriteria.ClosedImmersionCoherence
public import SchemeTheory.MorphismsOfSchemes.PushforwardColimits.Affine

/-!
# Higher direct images and isomorphisms of the base

Let `h : Y ⟶ T` be a morphism and `e : T ≅ T'` an isomorphism of schemes.  Then
`R^q (h ≫ e)_* ≅ e_* R^q h_*`.  Hence, for locally Noetherian `T` and quasi-coherent `ℳ`, the module
`R^q (h ≫ e)_* ℳ` is coherent if and only if `R^q h_* ℳ` is.

## Main definitions

* `rightDerivedPushforwardCompIsoHom`: the isomorphism of functors.

## Main results

* `isCoherent_rightDerived_comp_isIso_iff`: the statement on coherence.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 02O5
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.ModuleComparison

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.AlgebraicGeometry.CoherentImageBaseIso

variable {Y T T' : Scheme.{u}}

/-- The isomorphism `e_* ∘ R^q h_* ≅ R^q (h ≫ e)_*`, for an isomorphism `e` of schemes. -/
def rightDerivedPushforwardCompIsoHom (h : Y ⟶ T) (e : T ≅ T') (q : ℕ) :
    (Scheme.Modules.pushforward h).rightDerived q ⋙ Scheme.Modules.pushforward e.hom ≅
      (Scheme.Modules.pushforward (h ≫ e.hom)).rightDerived q :=
  rightDerivedCompIso (Scheme.Modules.pushforward h) (Scheme.Modules.pushforward e.hom)
    (Scheme.Modules.pushforward (h ≫ e.hom)) (Scheme.Modules.pushforwardComp h e.hom) q

/-- Let `h : Y ⟶ T` be quasi-compact and quasi-separated, `e : T ≅ T'` an isomorphism of locally
Noetherian schemes, and `ℳ` quasi-coherent.  Then `R^q (h ≫ e)_* ℳ` is coherent if and only if
`R^q h_* ℳ` is. -/
theorem isCoherent_rightDerived_comp_isIso_iff [IsLocallyNoetherian T] [IsLocallyNoetherian T']
    (h : Y ⟶ T) (e : T ≅ T') [AlgebraicGeometry.QuasiCompact h]
    [AlgebraicGeometry.QuasiSeparated h] (M : Y.Modules) [M.IsQuasicoherent] (q : ℕ) :
    (((Scheme.Modules.pushforward (h ≫ e.hom)).rightDerived q).obj M).IsCoherent ↔
      (((Scheme.Modules.pushforward h).rightDerived q).obj M).IsCoherent := by
  refine Iff.trans ?_ (DCAG.AlgebraicGeometry.ClosedImmersionCoherence.isCoherent_pushforward_iff
    e.hom (((Scheme.Modules.pushforward h).rightDerived q).obj M))
  constructor
  · intro _
    exact DCAG.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso
      ((rightDerivedPushforwardCompIsoHom h e q).app M)
  · intro (_ : (((Scheme.Modules.pushforward h).rightDerived q ⋙
        Scheme.Modules.pushforward e.hom).obj M).IsCoherent)
    exact DCAG.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso
      ((rightDerivedPushforwardCompIsoHom h e q).app M).symm

end DCAG.AlgebraicGeometry.CoherentImageBaseIso

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/PseudoCoherent/SiteEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; general lemmas went to other files;
docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.CohomologyOnSites.PseudoCoherent.StrictlyPerfectApproximations
public import Preliminaries.ModulesOnSites.Spaces.FiniteLocallyFreeSiteComparison
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentSiteEquivalence

/-!
# Pseudo-coherence and equivalences of sites

Let `X` be a ringed site and `e : C' ≌ X.C` an equivalence of sites.  A complex of modules on `X` is
`m`-pseudo-coherent if and only if the corresponding complex on the reindexed ringed site is.

## Main results

* `SheafOfModules.hasStrictlyPerfectApproximation_reindex_iff`: the same for strictly perfect
  approximations.
* `AlgebraicGeometry.RingedSite.isPseudoCoherentComplexFrom_reindex_iff`

## References

* [Stacks Project, Tag 08FT](https://stacks.math.columbia.edu/tag/08FT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.SheafOfModules
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe w u v u₁ v₁ u₂ v₂

/-- A complex of `R`-modules has a strictly perfect approximation in the degrees `≥ m` if and only
if the corresponding complex on the equivalent site has one. -/
theorem SheafOfModules.hasStrictlyPerfectApproximation_reindex_iff
    {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
    {C' : Type u₂} [Category.{v₂} C'] {J' : GrothendieckTopology C'}
    (e : C' ≌ C) [e.functor.IsContinuous J' J] [e.inverse.IsContinuous J J']
      (R : Sheaf J RingCat.{w})
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (L : CochainComplex (SheafOfModules.{w} R) ℤ) (m : ℤ) :
    HasStrictlyPerfectApproximation (reindexRing J' e R)
        (((reindexEquivalence.{w, w} (J' := J') e R).functor.mapHomologicalComplex
          (ComplexShape.up ℤ)).obj L) m ↔
      HasStrictlyPerfectApproximation R L m := by
  let Φ := reindexEquivalence.{w, w} (J' := J') e R
  have : Φ.functor.Additive := Functor.additive_of_preserves_binary_products _
  have : Φ.inverse.Additive := Functor.additive_of_preserves_binary_products _
  let i : Φ.functor.obj (unit R) ≅ unit (reindexRing J' e R) := Iso.refl _
  exact ⟨fun h ↦ h.map Φ.inverse (Φ.inverse.mapIso i.symm ≪≫ (Φ.unitIso.app _).symm)
    ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).unitIso.app L).symm,
    fun h ↦ h.map Φ.functor i (Iso.refl _)⟩

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, v, w}) {C' : Type u} [Category.{v} C'] (J' : GrothendieckTopology C')
  (e : C' ≌ X.C) [e.functor.IsContinuous J' X.J] [e.inverse.IsContinuous X.J J']
  [e.inverse.IsDenseSubsite X.J J']
  [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{w}]
  [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ V : C', HasSheafify (J'.over V) AddCommGrpCat.{w}]
  [∀ V : C', (J'.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
  (K : CochainComplex (SheafOfModules.{w} (ringSheaf X.O)) ℤ) (m : ℤ)

/-- The reindexed complex has a strictly perfect approximation over `V` if and only if `K` has one
over the image of `V`. -/
theorem hasStrictlyPerfectApproximation_reindex_iff (V : C') :
    (X.reindex J' e).HasStrictlyPerfectApproximation
        (((reindexEquivalence.{w, w} (J' := J') e (ringSheaf X.O)).functor.mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) m V ↔
      X.HasStrictlyPerfectApproximation K m (e.functor.obj V) :=
  SheafOfModules.hasStrictlyPerfectApproximation_reindex_iff (J' := J'.over V)
      (overSiteEquivalence e V)
    ((ringSheaf X.O).over (e.functor.obj V)) (X.restrictComplex K (e.functor.obj V)) m

/-- A complex on `X` is `m`-pseudo-coherent if and only if the reindexed complex is. -/
theorem isPseudoCoherentComplexFrom_reindex_iff :
    (X.reindex J' e).IsPseudoCoherentComplexFrom
        (((reindexEquivalence.{w, w} (J' := J') e (ringSheaf X.O)).functor.mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) m ↔
      X.IsPseudoCoherentComplexFrom K m := by
  have h (V : C') := X.hasStrictlyPerfectApproximation_reindex_iff J' e K m V
  refine ((X.reindex J' e).isPseudoCoherentComplexFrom_iff_approximationSieve_mem _ m).trans <|
    .trans ⟨fun H U ↦ ?_, fun H V ↦ ?_⟩ (X.isPseudoCoherentComplexFrom_iff_approximationSieve_mem K
        m).symm
  · exact X.J.superset_covering (fun W g hg ↦ ((h _).1 hg).of_hom X (e.counitIso.app W).inv)
      (e.inverse.cover_lift X.J J' (H (e.inverse.obj U)))
  · exact J'.superset_covering (fun W g hg ↦ (h W).2 hg)
      (e.functor.cover_lift J' X.J (H (e.functor.obj V)))

end AlgebraicGeometry.RingedSite

end

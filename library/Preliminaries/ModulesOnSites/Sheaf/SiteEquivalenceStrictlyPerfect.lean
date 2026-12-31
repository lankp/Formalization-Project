/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SiteEquivalenceStrictlyPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.PseudoCoherent.LocalNature
public import Preliminaries.ModulesOnSites.Sheaf.SiteEquivalenceTransport

/-!
# Strictly perfect complexes along an equivalence of sites

## References

* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v v' u u'

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
  (e : C' ≌ C) [e.functor.IsContinuous J' J] [e.inverse.IsContinuous J J']
  (R : Sheaf J RingCat.{w})
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Let `M` be a complex of modules and `e` an equivalence of sites. If the direct image of `M`
along `e` has a quasi-isomorphism from a strictly perfect complex, then so has `M`. -/
theorem exists_quasiIso_of_reindex
    (M : CochainComplex (SheafOfModules.{w} R) ℤ)
    {P : CochainComplex (SheafOfModules.{w} (reindexRing J' e R)) ℤ}
    (hP : IsStrictlyPerfect (reindexRing J' e R) P)
    (q : P ⟶ ((reindexEquivalence.{w, w} (J' := J') e R).functor.mapHomologicalComplex
      (ComplexShape.up ℤ)).obj M) (hq : QuasiIso q) :
    ∃ P' : CochainComplex (SheafOfModules.{w} R) ℤ, IsStrictlyPerfect R P' ∧
      ∃ q' : P' ⟶ M, QuasiIso q' := by
  have : (reindexEquivalence.{w, w} (J' := J') e R).functor.Additive :=
    Functor.additive_of_preserves_binary_products _
  have : (reindexEquivalence.{w, w} (J' := J') e R).inverse.Additive :=
    Functor.additive_of_preserves_binary_products _
  have : (reindexEquivalence.{w, w} (J' := J') e R).inverse.PreservesHomology :=
    Functor.preservesHomologyOfExact _
  have : QuasiIso (((reindexEquivalence.{w, w} (J' := J') e R).inverse.mapHomologicalComplex
      (ComplexShape.up ℤ)).map q) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology q _
  let c : (((reindexEquivalence.{w, w} (J' := J') e R).inverse.mapHomologicalComplex
      (ComplexShape.up ℤ))).obj
      (((reindexEquivalence.{w, w} (J' := J') e R).functor.mapHomologicalComplex
        (ComplexShape.up ℤ)).obj M) ≅ M :=
    (Functor.mapHomologicalComplexCompIso
      (Iso.refl ((reindexEquivalence.{w, w} (J' := J') e R).functor ⋙
        (reindexEquivalence.{w, w} (J' := J') e R).inverse))
      (ComplexShape.up ℤ)).symm.app M ≪≫
      (NatIso.mapHomologicalComplex (reindexEquivalence.{w, w} (J' := J') e R).unitIso.symm
        (ComplexShape.up ℤ)).app M ≪≫
      (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ)).app M
  refine ⟨(((reindexEquivalence.{w, w} (J' := J') e R).inverse.mapHomologicalComplex
      (ComplexShape.up ℤ))).obj P,
    _root_.SheafOfModules.isStrictlyPerfect_map (reindexEquivalence.{w, w} (J' := J') e R).inverse
      ((reindexEquivalence.{w, w} (J' := J') e R).unitIso.app (SheafOfModules.unit R)).symm hP,
    (((reindexEquivalence.{w, w} (J' := J') e R).inverse.mapHomologicalComplex
      (ComplexShape.up ℤ))).map q ≫ c.hom, ?_⟩
  have : IsIso c.hom := c.isIso_hom
  infer_instance

end DCAG.SheafOfModules

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/AdjunctionAcyclicityInput.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackOfRingedTopoi
public import Preliminaries.CohomologyOnSites.DerivedPullback.PullbackOfComplexes
public import Preliminaries.CohomologyOnSites.KFlat.TwoOutOfThreeShortExact
public import Preliminaries.DifferentialGradedAlgebra.Cohomology
import Preliminaries.DerivedCategories.QuasiIsoOfAcyclicKernel

/-!
# Additive functors and quasi-isomorphisms with an acyclic mapping cone

An additive functor `F` carries a quasi-isomorphism `φ` to an isomorphism of the derived category if
`F` of the mapping cone of `φ` is acyclic. For the inverse image of modules along a morphism of
ringed topoi and K-flat complexes with flat terms, this reduces a statement on quasi-isomorphisms to
one on acyclic complexes.

## Main results

* `CategoryTheory.Functor.isIso_mapHomotopyCategory_comp_Qh_map`: the statement on `F`.
* `pullbackInvertsQuasiIso_isKFlat_of_acyclic_pullbackComplex`: the statement on inverse images.

## References

* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
* [Stacks Project, Tag 07A6](https://stacks.math.columbia.edu/tag/07A6)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- Let `F` be an additive functor and `s : K ⟶ L` a quasi-isomorphism in the homotopy category. If
`F` of the mapping cone of every quasi-isomorphism of complexes `K ⟶ L` is acyclic, then `F(s)` is
an isomorphism in the derived category. -/
theorem CategoryTheory.Functor.isIso_mapHomotopyCategory_comp_Qh_map {A B : Type*} [Category* A]
    [Abelian A] [Category* B] [Abelian B] [HasDerivedCategory B] (F : A ⥤ B) [F.Additive]
    {K L : HomotopyCategory A (ComplexShape.up ℤ)} (s : K ⟶ L)
    (hs : HomotopyCategory.quasiIso A (ComplexShape.up ℤ) s)
    (hF : ∀ φ : K.as ⟶ L.as, (CochainComplex.mappingCone φ).Acyclic →
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (CochainComplex.mappingCone φ)).Acyclic) :
    IsIso ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).map s) := by
  obtain ⟨φ, rfl⟩ : ∃ φ : K.as ⟶ L.as,
      (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map φ = s :=
    ⟨Quot.out s, HomotopyCategory.quotient_map_out s⟩
  have h := hF φ ((CochainComplex.quasiIso_iff_acyclic_mappingCone φ).1
    ((HomotopyCategory.quotient_map_mem_quasiIso_iff φ).1 hs))
  have : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) :=
    (CochainComplex.quasiIso_iff_acyclic_mappingCone _).2
      fun n ↦ (h n).of_iso (CochainComplex.mappingCone.mapHomologicalComplexIso φ F)
  exact Localization.inverts DerivedCategory.Qh (HomotopyCategory.quasiIso B (ComplexShape.up ℤ)) _
    ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 this)

namespace DCAG.Cohomology.DerivedPullbackPushforwardAdjunction

universe w

attribute [local instance] HasDerivedCategory.standard

variable {X Y : RingedTopos.{w, w, w}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify Y.J AddCommGrpCat.{w}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (f : RingedToposSiteHom X Y)

omit [X.J.HasSheafCompose (forget₂ CommRingCat RingCat)]
  [Y.J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- If the inverse image along `f` of every acyclic K-flat complex with flat terms is acyclic, then
the inverse image of every quasi-isomorphism between K-flat complexes with flat terms is an
isomorphism in the derived category. -/
theorem pullbackInvertsQuasiIso_isKFlat_of_acyclic_pullbackComplex
    (hac : ∀ K : CochainComplex
        (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) ℤ,
      CochainComplex.KFlatBifunctor.KFlat
        (DCAG.SheafOfModules.Tensor.sheafTensor.{w, w, w, w, w} Y.O) K →
      (∀ i : ℤ, SheafOfModules.IsFlat.{w, w, w, w} (O := Y.O) (K.X i)) →
      K.Acyclic → ((DCAG.Sheaves.DerivedPullback.KFlatPullback.pullbackComplex f).obj K).Acyclic) :
    PullbackInvertsQuasiIso f (IsKFlat (Y := Y)) := fun s hs hK hL ↦
  f.pullbackTopos.isIso_mapHomotopyCategory_comp_Qh_map s hs fun φ hφ ↦
    have h := DCAG.Sheaves.RingedToposDerivedPullback.isKFlat_mappingCone φ hK hL
    hac _ h.1 h.2 hφ

end DCAG.Cohomology.DerivedPullbackPushforwardAdjunction

end

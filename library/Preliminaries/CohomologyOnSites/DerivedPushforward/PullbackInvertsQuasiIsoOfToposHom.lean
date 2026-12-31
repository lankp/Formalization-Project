/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/
PullbackInvertsQuasiIsoOfToposHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPullback.KFlatPullbackOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackOfRingedTopoi
import Preliminaries.CohomologyOnSites.DerivedPushforward.QuasiIsoOfAcyclicCone
public import Preliminaries.MoreOnAlgebra.CyclesShortComplex

/-!
# Existence of the derived inverse image along a morphism of ringed topoi

Let `f : (Sh(C'), O') ⟶ (Sh(C), O)` be a morphism of ringed topoi. The degreewise inverse image
along `f` carries quasi-isomorphisms between K-flat complexes of `O`-modules with flat terms to
isomorphisms of `D(O')`. Such complexes resolve every complex, so the derived inverse image `Lf^*`
exists.

## Main results

* `DCAG.Cohomology.DerivedPullbackOfToposHom.acyclic_pullbackComplex_of_kFlat_of_acyclic`: the
  inverse image of an acyclic K-flat complex with flat terms is acyclic.
* `DCAG.Cohomology.DerivedPullbackOfToposHom.pullbackInvertsQuasiIso_isKFlat`: the statement on
  quasi-isomorphisms.
* `DCAG.Cohomology.DerivedPullbackOfToposHom.hasLeftDerivedFunctor_pullbackOnHomotopy`: the
  existence of `Lf^*`.

## References

* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
* [Stacks Project, Tag 0G6R](https://stacks.math.columbia.edu/tag/0G6R)
* [Stacks Project, Tag 0G7C](https://stacks.math.columbia.edu/tag/0G7C)
* [Stacks Project, Tag 0G7E](https://stacks.math.columbia.edu/tag/0G7E)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction (IsKFlat)
open DCAG.Sheaves.DerivedPullback.KFlatPullbackOfToposHom

noncomputable section

universe v u w v' u' w'

namespace DCAG.Cohomology.DerivedPullbackOfToposHom

open AlgebraicGeometry.RingedToposHom

attribute [local instance 10000] HasDerivedCategory.standard

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  [HasSheafify X.J (Type w)] [HasSheafify Y.J (Type w')]

/-- The degreewise inverse image of an acyclic complex with flat cycles is acyclic. -/
theorem acyclic_pullbackComplex_of_isFlat_cycles (f : RingedToposHom X Y)
    (K : CochainComplex (SheafOfModules.{w'} (SheafOfModules.Tensor.ringSheaf Y.O)) ℤ)
    (hKac : K.Acyclic)
    (hcyc : ∀ n : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{v', u', w', w'} (O := Y.O)
      (K.cycles n)) :
    ((pullbackComplex f).obj K).Acyclic :=
  CochainComplex.acyclic_mapHomologicalComplex_of_cyclesShortExact
    f.toModulesHom.pullbackModules K
    fun _ j hij ↦ DCAG.Sheaves.RingedToposModules.shortExact_map_pullbackModules f.toModulesHom _
      (HomologicalComplex.cyclesShortComplex_shortExact K hij (hKac j)) (hcyc j)

/-- The degreewise inverse image of an acyclic K-flat complex with flat terms is acyclic. -/
theorem acyclic_pullbackComplex_of_kFlat_of_acyclic (f : RingedToposHom X Y)
    (K : CochainComplex (SheafOfModules.{w'} (SheafOfModules.Tensor.ringSheaf Y.O)) ℤ)
    (hK : CochainComplex.KFlatBifunctor.KFlat (DCAG.SheafOfModules.Tensor.sheafTensor Y.O) K)
    (hflat : ∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{v', u', w', w'} (O := Y.O) (K.X i))
    (hKac : K.Acyclic) :
    ((pullbackComplex f).obj K).Acyclic :=
  acyclic_pullbackComplex_of_isFlat_cycles f K hKac
    (DCAG.SheafOfModules.KFlatCycles.isFlat_cycles_of_kFlat_of_acyclic
      ((DCAG.SheafOfModules.KFlat.kFlat_iff_kFlatBifunctor Y.O K).2 hK) hKac hflat)

/-- The degreewise inverse image along a morphism of ringed topoi carries quasi-isomorphisms between
K-flat complexes with flat terms to isomorphisms in the derived category. Source:
[Stacks Project, Tag 06YY]. -/
@[stacks 06YY "exactness on K-flat complexes with flat terms, for an arbitrary morphism of
ringed topoi"]
theorem pullbackInvertsQuasiIso_isKFlat (f : RingedToposHom X Y) :
    PullbackInvertsQuasiIso f (IsKFlat (Y := Y)) := fun s hs hK hL ↦
  f.toModulesHom.pullbackModules.isIso_mapHomotopyCategory_comp_Qh_map s hs fun φ hφ ↦
    have h := DCAG.Sheaves.RingedToposDerivedPullback.isKFlat_mappingCone φ hK hL
    acyclic_pullbackComplex_of_kFlat_of_acyclic f _ h.1 h.2 hφ

/-- The derived inverse image along a morphism of ringed topoi exists. Source:
[Stacks Project, Tag 06YY]. -/
theorem hasLeftDerivedFunctor_pullbackOnHomotopy (f : RingedToposHom X Y) :
    (pullbackOnHomotopy f).HasLeftDerivedFunctor (quasiIsoTarget (Y := Y)) :=
  pullbackOnHomotopy_hasLeftDerivedFunctor f (IsKFlat (Y := Y))
    (DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.hasResolutions_isKFlat (Y := Y))
    (pullbackInvertsQuasiIso_isKFlat f)

section Triangulated

attribute [local instance] hasLeftDerivedFunctor_pullbackOnHomotopy

/-- The comparison `Lf^* ⟶ f^*` commutes with the shift. -/
instance commShift_derivedPullbackComparison (f : RingedToposHom X Y) :
    NatTrans.CommShift (derivedPullbackComparison f) ℤ :=
  Functor.IsLeftDerivedFunctor.natTrans_commShift (derivedPullback f)
    (derivedPullbackComparison f) (quasiIsoTarget (Y := Y)) ℤ

end Triangulated

end DCAG.Cohomology.DerivedPullbackOfToposHom

end

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/KFlatAndDerivedPullback/ResolvingDatumUnconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CohomologyOfSheaves.KFlat.OnARingedSpace
public import Preliminaries.MoreOnAlgebra.KFlat.Pullback
import Preliminaries.CohomologyOfSheaves.DerivedPushforward.AdjunctionUnconditional

/-!
# Pullback of quasi-isomorphisms between K-flat complexes

For a morphism of ringed spaces `f : X ⟶ Y`, degreewise pullback along `f` carries a
quasi-isomorphism between K-flat complexes of `𝒪_Y`-modules to a quasi-isomorphism
([Stacks, Tag 06YJ]).

## Main results

* `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.quasiIso_modulePullback_of_kFlat`

## References

* [Stacks Project, Tag 06YJ](https://stacks.math.columbia.edu/tag/06YJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open RingedSpaceModuleAdjunction

namespace AlgebraicGeometry.RingedSpace.KFlatDerivedPullback

universe u

/-- Degreewise pullback carries a quasi-isomorphism between K-flat complexes to a
quasi-isomorphism. -/
theorem quasiIso_modulePullback_of_kFlat {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    {K L : CochainComplex (Modules Y) ℤ} (s : K ⟶ L) (hs : QuasiIso s)
    (hK : KFlat Y K) (hL : KFlat Y L) :
    QuasiIso (((DCAG.KFlat.modulePullback f).mapHomologicalComplex
      (ComplexShape.up ℤ)).map s) := by
  have hC := DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.acyclic_pullback_of_kFlat_of_acyclic f
    (CochainComplex.mappingCone s) (kFlat_mappingCone Y s hK hL)
    ((CochainComplex.KFlatBifunctor.quasiIso_iff_acyclic_mappingCone s).1 hs)
  exact (CochainComplex.KFlatBifunctor.quasiIso_iff_acyclic_mappingCone _).2 fun i ↦
    HomologicalComplex.ExactAt.of_iso (hC i)
      (CochainComplex.mappingCone.mapHomologicalComplexIso s (DCAG.KFlat.modulePullback f))

end AlgebraicGeometry.RingedSpace.KFlatDerivedPullback

end

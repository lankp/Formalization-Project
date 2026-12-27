/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Tags.Attribute
public import StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizing.DerivedStalkModel
public import StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizing.DualizingComplexScheme
import StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizing.DerivedStalkModelAnyModel
import StacksFrontier.RingTheory.Dualizing.LocalizationTransport
import StacksFrontier.RingTheory.Dualizing.QuotientExtConcentration

/-!
# The stalks of a dualizing complex

The stalk of a dualizing complex of a locally Noetherian scheme at a point is a dualizing complex of
the local ring.

## Main results

* `Stacks.Duality.IsDualizingComplex.stalk`: the statement above.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Reminder 9.7 (1).
* [Stacks Project](https://stacks.math.columbia.edu), Tags 0A87, 0A7G.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.DerivedCategoryComparisons

attribute [local instance] HasDerivedCategory.standard

universe w u

namespace Stacks.Duality

/-- **Reminder 9.7 (1)** (`remind:vanishing-dualizing`), stalks: the stalk of a dualizing complex at
a point is a dualizing complex of the local ring.

Source statement: "The stalk of a dualizing complex at a point is a dualizing complex of the local
ring."

Over an affine open neighbourhood the complex comes from a dualizing
complex of the ring of sections, its stalk is the localization of the latter (AxiomMath's
`Stacks.Duality.nonempty_derivedStalkOfComplex_iso_extendScalars_anyModel`), and a localization of a
dualizing complex is dualizing ([Stacks, Tag 0A7G]). -/
@[paper Lan26m "remind:vanishing-dualizing" "(1, stalks)"]
theorem IsDualizingComplex.stalk {X : Scheme.{u}} [IsLocallyNoetherian X]
    [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules} (hK : IsDualizingComplex K)
    (x : X) : Dualizing.IsDualizingComplex ((modulesStalkFunctor x).mapDerivedCategory.obj K) := by
  obtain ⟨-, ⟨U, hU, rfl⟩, hx, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  obtain ⟨ω, hω, e⟩ := hK U hU
  let g := affineGermRingHom hU x hx
  let : Algebra Γ(X, U) (X.presheaf.stalk x) := g.toAlgebra
  have := isLocalization_affineGermRingHom hU x hx
  have : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} g) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat
      (RingHom.flat_algebraMap_iff.mpr
        (IsLocalization.flat (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl))
  let e₀ := DerivedCategory.Q.objObjPreimageIso K
  obtain ⟨d⟩ := nonempty_derivedStalkOfComplex_iso_extendScalars_anyModel _ ⟨e₀⟩ hU x hx ω e
  exact (Dualizing.isDualizingComplex_iff_of_iso
    (d.symm ≪≫ ((modulesStalkFunctor x).mapDerivedCategoryFactors.app _).symm ≪≫
      (modulesStalkFunctor x).mapDerivedCategory.mapIso e₀)).1
    (Dualizing.isDualizingComplex_extendScalars_of_isLocalization
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl ω hω)

end Stacks.Duality

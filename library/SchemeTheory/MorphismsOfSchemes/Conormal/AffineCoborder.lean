/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Conormal/ConormalSequenceMiddle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.ConormalAlgebra.ReesPullback
public import SchemeTheory.Divisors.NormalCone.Functoriality.AffineChartMap
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import SchemeTheory.ConstructionsOfSchemes.Conormal.Charts
public import SchemeTheory.MorphismsOfSchemes.ConormalAlgebra.AffineIdentification
public import SchemeTheory.Schemes.IdealSheafAffine

/-!
# Affine opens over which an immersion is closed

## Main results

* `DCAG.Immersion.exists_affineModel_of_le_coborderRange`: over an affine open `U` contained in
  `f.coborderRange` an immersion `f` is `Spec (Γ(X, U) ⧸ I) ⟶ Spec Γ(X, U)` for an ideal `I`.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.ClosedImmersion.IdealSheafAffine

universe u

namespace DCAG.Immersion

variable {Z X : Scheme.{u}}

/-- For an immersion `f` and an affine open `U ≤ f.coborderRange` of `X`, there is an ideal `I` with
`pullback f U.ι ≅ Spec (Γ(X, U) ⧸ I)` over `U ≅ Spec Γ(X, U)`. -/
theorem exists_affineModel_of_le_coborderRange (f : Z ⟶ X) [IsImmersion f] (U : X.Opens)
    (hU : IsAffineOpen U) (hUc : U ≤ f.coborderRange) :
    ∃ (I : Ideal Γ(X, U)) (e : pullback f U.ι ≅ Spec (quotRing I)),
      pullback.snd f U.ι ≫ hU.isoSpec.hom = e.hom ≫ Spec.map (quotHom I) :=
  DCAG.Conormal.exists_affineModel_of_resLE f U hU
    (isClosedImmersion_resLE_of_le_coborderRange f U hUc)

end DCAG.Immersion

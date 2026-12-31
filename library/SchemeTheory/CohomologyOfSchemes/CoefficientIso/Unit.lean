/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoefficientIso/Unit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.DividedPowers.SubDPIdeal
public import Mathlib.RingTheory.Ideal.NatInt
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.DividedPowerAlgebra.Crystalline.BigSite.TrivialDividedPowers
public import Preliminaries.DividedPowerAlgebra.Extend.Existence
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.IdealSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.SitesAndSheaves.CechComplex
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImage.Basic
public import SchemeTheory.CohomologyOfSchemes.RelativeCech.Basic
public import SchemeTheory.CohomologyOfSchemes.RelativeCechComplex.Affine
public import SchemeTheory.ConstructionsOfSchemes.SheafComplexLocality.Basic
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange

/-!
# The unit `M ⟶ f_* f^* M` for an open immersion

For an open immersion `f` the inverse image `f^*` is the restriction.  The unit of `f^* ⊣ f_*` over
an open `U` is the restriction map `Γ(U, M) ⟶ Γ(U ∩ im f, M)`, followed by this identification.

## Main results

* `unit_pullbackPushforwardAdjunction_app`, `unit_pullbackPushforwardAdjunction_app_app`: these
  statements, for modules and on sections. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace DCAG.CoefficientUnit

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]

/-- For an open immersion `f`, the unit of `f^* ⊣ f_*` is the unit of the restriction, followed by
the direct image of the isomorphism of the restriction with `f^*`. -/
theorem unit_pullbackPushforwardAdjunction_app (M : X.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M =
      (Scheme.Modules.restrictAdjunction f).unit.app M ≫
        (Scheme.Modules.pushforward f).map
          ((Scheme.Modules.restrictFunctorIsoPullback f).hom.app M) :=
  (Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction f)
    (Scheme.Modules.pullbackPushforwardAdjunction f) M).symm

/-- On sections over `U`, the unit of `f^* ⊣ f_*` is the restriction map to the intersection of `U`
with the image of `f`, followed by the isomorphism of the restriction with `f^*`. -/
theorem unit_pullbackPushforwardAdjunction_app_app (M : X.Modules) (U : X.Opens) :
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U =
      M.presheaf.map (homOfLE (f.image_preimage_le U)).op ≫
        ((Scheme.Modules.restrictFunctorIsoPullback f).hom.app M).app (f ⁻¹ᵁ U) :=
  congr(($(unit_pullbackPushforwardAdjunction_app f M)).app U)

end DCAG.CoefficientUnit

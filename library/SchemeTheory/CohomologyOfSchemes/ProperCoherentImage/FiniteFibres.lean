/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperCoherentImage/FiniteFibres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.CohomologyOfSchemes.FiniteDirectImageCoherent.Basic
public import SchemeTheory.CohomologyOfSchemes.ProperCoherentImage.Basic

/-!
# Coherence of direct images along finite and proper affine morphisms

Let `f : X ⟶ S` be finite, or proper and affine, with `S` locally Noetherian.  Then the higher
direct images of a coherent module are coherent.

## Main results

* `isCoherent_higherDirectImage_of_isFinite`,
  `isCoherent_higherDirectImage_of_isProper_of_isAffineHom`,
  `isCoherent_pushforward_of_isProper_of_isAffineHom`: these statements.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01WG, 01WM, 02O5
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.ProperCoherentImage

attribute [local instance] HasDerivedCategory.standard

variable {X S : Scheme.{u}}

/-- A coherent module on a scheme proper over a locally Noetherian one is quasi-coherent. -/
theorem isQuasicoherent_of_isCoherent_of_isProper (f : X ⟶ S) [IsLocallyNoetherian S]
    [IsProper f] (F : X.Modules) (hF : F.IsCoherent) : F.IsQuasicoherent :=
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  ((DCAG.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_iff_isQuasicoherent_and_isFiniteType
    F).mp hF).1

/-- The higher direct images of a coherent module along a finite morphism to a locally Noetherian
scheme are coherent. -/
theorem isCoherent_higherDirectImage_of_isFinite (f : X ⟶ S) [IsLocallyNoetherian S] [IsFinite f]
    (F : X.Modules) (hF : F.IsCoherent) (i : ℤ) :
    (((Scheme.Modules.pushforward f).rightDerivedPlus i).obj F).IsCoherent :=
  have : IsProper f := inferInstance
  have : F.IsQuasicoherent := isQuasicoherent_of_isCoherent_of_isProper f F hF
  DCAG.AlgebraicGeometry.FiniteDirectImageCoherent.isCoherent_higherDirectImage_of_isFinite f F i

/-- The higher direct images of a coherent module along a proper affine morphism to a locally
Noetherian scheme are coherent. -/
theorem isCoherent_higherDirectImage_of_isProper_of_isAffineHom (f : X ⟶ S)
    [IsLocallyNoetherian S] [IsProper f] [IsAffineHom f] (F : X.Modules) (hF : F.IsCoherent)
    (i : ℤ) : (((Scheme.Modules.pushforward f).rightDerivedPlus i).obj F).IsCoherent :=
  have : IsIntegralHom f := IsIntegralHom.iff_universallyClosed_and_isAffineHom.mpr
    ⟨inferInstance, inferInstance⟩
  have : IsFinite f := (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType f).mpr
    ⟨inferInstance, inferInstance⟩
  isCoherent_higherDirectImage_of_isFinite f F hF i

/-- The direct image of a coherent module along a proper affine morphism to a locally Noetherian
scheme is coherent. -/
theorem isCoherent_pushforward_of_isProper_of_isAffineHom (f : X ⟶ S) [IsLocallyNoetherian S]
    [IsProper f] [IsAffineHom f] (F : X.Modules) (hF : F.IsCoherent) :
    ((Scheme.Modules.pushforward f).obj F).IsCoherent :=
  (CoherentAbelian.isCoherent_higherDirectImage_zero_iff f F).mp
    (isCoherent_higherDirectImage_of_isProper_of_isAffineHom f F hF 0)

end AlgebraicGeometry.ProperCoherentImage

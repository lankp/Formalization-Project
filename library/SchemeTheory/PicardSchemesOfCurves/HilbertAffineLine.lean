/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertAffineLine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.AffineTarget
public import Preliminaries.MoreOnAlgebra.FiniteLocallyFreeRank.Module
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Category.Grp.Biproducts
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingCochainGroups
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctorRepresentableLocal
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.LocalProperties.Exactness
public import Mathlib.RingTheory.Localization.Module
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.Field

/-!
# Families of points on the affine line

Let `S` be a scheme and `T` an `S`-scheme. The affine line `𝔸¹_S ×_S T` over `T` carries the
coordinate function `x`, and a polynomial `P` with coefficients in `Γ(T, 𝒪_T)` defines the closed
subscheme `V(P) ⊆ 𝔸¹_S ×_S T` cut out by the function `P(x)`. This file shows that the degree-`d`
Hilbert families in `𝔸¹_S` over `T` are, locally on `T`, exactly the zero schemes of monic
polynomials of degree `d`:

* the zero scheme of a monic polynomial of degree `d` is finite locally free of rank `d` over `T`;
* over an affine `T`, every closed subscheme which is finite locally free of rank `d` over `T` is
  the zero scheme of exactly one monic polynomial of degree `d`.

## Implementation notes

The algebra is `Polynomial.existsUnique_eq_span_monicOfCoeffs`. Over an affine base `T` the
ambient scheme is affine, an ideal sheaf on it is determined by its ideal of global sections, and
the global sections of the closed subscheme are the quotient of the global sections of the
ambient scheme (`AlgebraicGeometry.Scheme.IdealSheafData.subschemeι_app_surjective`). The
identification of the global sections of `𝔸¹_S ×_S T` with `Γ(T, 𝒪_T)[X]` is transported from
Mathlib's `AlgebraicGeometry.AffineSpace.isoOfIsAffine` along the canonical isomorphism of
`𝔸¹_S ×_S T` with `𝔸¹_T` (`AlgebraicGeometry.AffineSpace.isPullback_map`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

universe u

namespace DCAG.Hilbert.AffineLine

variable {S : Scheme.{u}}

/-! ### Over an affine base -/

/-- The ring map induced by an isomorphism of schemes on global sections is bijective. -/
theorem bijective_appTop_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    Function.Bijective f.appTop := by
  have : IsIso f.appTop := inferInstanceAs (IsIso (Scheme.Γ.map f.op))
  exact ConcreteCategory.bijective_of_isIso f.appTop

end DCAG.Hilbert.AffineLine

end

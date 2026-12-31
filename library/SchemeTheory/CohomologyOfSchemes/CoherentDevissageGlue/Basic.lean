/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoherentDevissageGlue/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Ideal.Annihilator.FlatBaseChange
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import SchemeTheory.CohomologyOfSchemes.CoherentSubquotients.Basic
public import SchemeTheory.Descent.Finiteness.PushforwardFinite
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.AssociatedPoints.Basic
public import SchemeTheory.Divisors.MorphismWeaklyAssociated.Pushforward
public import SchemeTheory.Divisors.RegularSectionExistence
public import SchemeTheory.Divisors.SchemeTheoreticSupport.Basic
public import SchemeTheory.Divisors.TwistedSheaf.PushforwardTwist
public import SchemeTheory.LimitsOfSchemes.AffineClosedUnion.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleTransport.Basic
public import SchemeTheory.PropertiesOfSchemes.PrincipalOpens.Sections

/-!
# Integral closed subschemes

Let `i : Z ⟶ X` be a closed immersion with `Z` integral.  The closed subscheme of the kernel of `i`
is integral.  The image of the generic point of an integral closed subscheme is a generic point of
its support.

## Main results

* `isIntegral_subscheme_ker`, `isGenericPoint_subschemeι_genericPoint`: these statements.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01YE
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.CoherentDevissageGlue

/-- The closed subscheme of the kernel of a closed immersion with integral source is integral. -/
instance isIntegral_subscheme_ker {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    [IsIntegral Z] : IsIntegral i.ker.subscheme :=
  have : Nonempty i.ker.subscheme :=
    ⟨i.toImage (Classical.choice (inferInstance : Nonempty Z))⟩
  isIntegral_of_isOpenImmersion (asIso i.toImage).inv

/-- The image of the generic point of an integral closed subscheme is a generic point of its
support. -/
theorem isGenericPoint_subschemeι_genericPoint {X : Scheme.{u}} (I : X.IdealSheafData)
    [IsIntegral I.subscheme] :
    IsGenericPoint (I.subschemeι (genericPoint I.subscheme)) (I.support : Set X) := by
  have hgen : IsGenericPoint (genericPoint I.subscheme) (Set.univ : Set I.subscheme) :=
    (IrreducibleSpace.isIrreducible_univ I.subscheme).isGenericPoint_genericPoint isClosed_univ
  simpa [Set.image_univ, I.range_subschemeι, I.support.isClosed.closure_eq] using
    hgen.image I.subschemeι.continuous

end DCAG.AlgebraicGeometry.CoherentDevissageGlue

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoherentPushforwardCriteria/ClosureSubscheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Defs
public import SchemeTheory.ConstructionsOfSchemes.Nagata
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Preliminaries.CommutativeAlgebra.Nagata.Finiteness
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.Localization
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.N1Criterion
import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme

/-!
# The closure of a point as a closed subscheme

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.isLocallyNoetherian_subscheme`: a closed subscheme of a
  locally Noetherian scheme is locally Noetherian.
* `AlgebraicGeometry.Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure`: the reduced
  closed subscheme with support the closure of a point is integral.

## References

* [Stacks Project, Tag 01J3](https://stacks.math.columbia.edu/tag/01J3)
* [Stacks Project, Tag 01OX](https://stacks.math.columbia.edu/tag/01OX)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A closed subscheme of a locally Noetherian scheme is locally Noetherian. -/
theorem Scheme.IdealSheafData.isLocallyNoetherian_subscheme {X : Scheme.{u}}
    [IsLocallyNoetherian X]
    (I : X.IdealSheafData) : IsLocallyNoetherian I.subscheme := by
  let C := I.subschemeCover.openCover
  have : ∀ i, IsAffine (C.X i) := fun i ↦
    inferInstanceAs (IsAffine (Spec (I.subschemeCover.X i)))
  rw [isLocallyNoetherian_iff_of_affine_openCover C]
  intro i
  have : IsNoetherianRing Γ(X, (i : X.affineOpens).1) :=
    IsLocallyNoetherian.component_noetherian ⟨_, (i : X.affineOpens).2⟩
  have : IsNoetherianRing (I.subschemeCover.X i) :=
    Ideal.Quotient.isNoetherianRing (I.ideal (i : X.affineOpens))
  exact isNoetherianRing_of_ringEquiv (I.subschemeCover.X i)
    (Scheme.ΓSpecIso (I.subschemeCover.X i)).commRingCatIsoToRingEquiv.symm

/-- The reduced closed subscheme with support the closure of a point is integral. -/
@[sga "6 X 1.1.2" "integrality of Z(x)"]
theorem Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure {X : Scheme.{u}} (x : X) :
    IsIntegral (vanishingIdeal (Closeds.closure ({x} : Set X))).subscheme := by
  have := irreducibleSpace_subscheme X (vanishingIdeal (Closeds.closure ({x} : Set X))) (by
    rw [range_subschemeι, coe_support_vanishingIdeal]
    exact isIrreducible_singleton.closure)
  have := isReduced_subscheme_vanishingIdeal (Closeds.closure ({x} : Set X))
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- The closed immersion of the reduced closed subscheme supported on `closure {x}` carries the
generic point of that subscheme to `x`. -/
theorem Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure
    {X : Scheme.{u}} (x : X) :
    let _ : IsIntegral (Scheme.IdealSheafData.vanishingIdeal
        (Closeds.closure ({x} : Set X))).subscheme :=
      Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure x
    (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({x} : Set X))).subschemeι
        (genericPoint
          (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({x} : Set X))).subscheme) =
      x := by
  have := Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure x
  set I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({x} : Set X)) with hI
  have hclosure :
      closure ({I.subschemeι (genericPoint I.subscheme)} : Set X) = closure ({x} : Set X) := by
    rw [← Set.image_singleton, I.subschemeι.isClosedEmbedding.closure_image_eq,
      genericPoint_closure, Set.image_univ, I.range_subschemeι, hI,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  exact isGenericPoint_closure.eq (hclosure ▸ isGenericPoint_closure)

end AlgebraicGeometry

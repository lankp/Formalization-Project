/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/NormalStalkDvr.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.PropertiesOfSchemes.Normal

/-!
# The local rings of a normal scheme in codimension one

## Main results

* `AlgebraicGeometry.isDiscreteValuationRing_stalk_of_coheight_eq_one`: on a locally Noetherian
  normal scheme they are discrete valuation rings.  The scheme need not be irreducible.
-/

public noncomputable section

universe u

namespace AlgebraicGeometry

/-- The local ring of a locally Noetherian normal scheme at a point of codimension one is a discrete
valuation ring. -/
theorem isDiscreteValuationRing_stalk_of_coheight_eq_one {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] {x : X} (hx : Order.coheight x = 1) :
    IsDiscreteValuationRing (X.presheaf.stalk x) := by
  have hdim : ringKrullDim (X.presheaf.stalk x) = 1 := by
    simp [ringKrullDim_stalk_eq_coheight, hx]
  have h5 : IsNoetherianRing (X.presheaf.stalk x) ∧ IsLocalRing (X.presheaf.stalk x) ∧
      IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x) ∧
      ringKrullDim (X.presheaf.stalk x) = 1 :=
    ⟨inferInstance, inferInstance, inferInstance, IsNormal.stalk_normal x, hdim⟩
  have h1 : ∃ _ : IsDomain (X.presheaf.stalk x), IsDiscreteValuationRing (X.presheaf.stalk x) :=
    ((isDiscreteValuationRing_tfae (X.presheaf.stalk x)).out 5 1).mp h5
  exact h1.choose_spec

end AlgebraicGeometry

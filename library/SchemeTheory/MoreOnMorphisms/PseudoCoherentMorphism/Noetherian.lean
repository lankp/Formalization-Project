/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/PseudoCoherentMorphism/Noetherian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.MoreOnAlgebra.Noetherian
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.MoreOnMorphisms.Morphisms.PseudoCoherent

/-!
# Pseudo-coherence over a locally Noetherian base

## Main results

* `RingHom.PseudoCoherent.of_finiteType`: a ring map of finite type with Noetherian source is
  pseudo-coherent.
* `AlgebraicGeometry.pseudoCoherent_iff_locallyOfFiniteType`: a morphism to a locally Noetherian
  scheme is pseudo-coherent if and only if it is locally of finite type.

## References

* [Stacks Project, Tag 0684](https://stacks.math.columbia.edu/tag/0684)
* [Stacks Project, Tag 067I](https://stacks.math.columbia.edu/tag/067I)
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace RingHom

/-- A ring map of finite type with Noetherian source is pseudo-coherent.  See also [Stacks, Tag
067I]. -/
theorem PseudoCoherent.of_finiteType {A B : Type u} [CommRing A] [CommRing B]
    [IsNoetherianRing A] {f : A →+* B} (h : f.FiniteType) : PseudoCoherent f := by
  algebraize [f]
  exact Algebra.PseudoCoherent.of_finiteType A B

end RingHom

namespace AlgebraicGeometry

/-- A morphism to a locally Noetherian scheme is pseudo-coherent if and only if it is locally of
finite type. See also [SGA 6, III 1.3]. -/
@[stacks 0684]
theorem pseudoCoherent_iff_locallyOfFiniteType {X S : Scheme.{u}} [IsLocallyNoetherian S]
    (f : X ⟶ S) : PseudoCoherent f ↔ LocallyOfFiniteType f := by
  refine ⟨fun _ ↦ inferInstance, fun hf ↦ ?_⟩
  rw [HasRingHomProperty.iff_appLE (P := @PseudoCoherent)]
  intro V U e
  have : IsNoetherianRing Γ(S, V.1) := IsLocallyNoetherian.component_noetherian V
  exact RingHom.PseudoCoherent.of_finiteType
    (HasRingHomProperty.appLE @LocallyOfFiniteType f hf V U e)

end AlgebraicGeometry

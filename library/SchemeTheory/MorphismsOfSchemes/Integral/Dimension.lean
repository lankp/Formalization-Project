/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Integral/Dimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Preliminaries.CommutativeAlgebra.KrullDimension.GoingUpGoingDown
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.Topology.Dimension.LocalKrullDim
public import Preliminaries.Tags.StacksAttribute

/-!
# Dimension and integral morphisms

## Main results

* `AlgebraicGeometry.topologicalKrullDim_le_of_isIntegralHom`: if `X ⟶ Y` is integral, then `dim X ≤
  dim Y`.
* `AlgebraicGeometry.topologicalKrullDim_eq_of_isIntegralHom_of_surjective`: if it is also
  surjective, then `dim X = dim Y`.

## References

* [Stacks Project, Tag 0ECG](https://stacks.math.columbia.edu/tag/0ECG)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The dimension of an affine open is that of its ring of functions. -/
private lemma topologicalKrullDim_affineOpen_eq_ringKrullDim {X : Scheme.{u}}
    (U : X.Opens) (hU : IsAffineOpen U) :
    topologicalKrullDim (↥U) = ringKrullDim Γ(X, U) := by
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact IsHomeomorph.topologicalKrullDim_eq _ hU.isoSpec.hom.homeomorph.isHomeomorph

/-- If `f : X ⟶ Y` is integral, then `dim X ≤ dim Y` ([Stacks, Tag 0ECG]). -/
@[stacks 0ECG "dimension inequality", ega "0 16.1.5" "dim(B) ≤ dim(A)"]
lemma topologicalKrullDim_le_of_isIntegralHom {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIntegralHom f] :
    topologicalKrullDim X ≤ topologicalKrullDim Y := by
  rw [TopologicalSpace.topologicalKrullDim_eq_iSup_topologicalKrullDimAt]
  refine iSup_le fun x ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  let V : X.Opens := f ⁻¹ᵁ U
  calc
    topologicalKrullDimAt X x ≤ topologicalKrullDim (↥V) :=
      topologicalKrullDimAt_le_of_isOpen V.2 hxU
    _ ≤ topologicalKrullDim (↥U) := by
      rw [topologicalKrullDim_affineOpen_eq_ringKrullDim V (hU.preimage f),
        topologicalKrullDim_affineOpen_eq_ringKrullDim U hU]
      exact (RingHom.IsIntegral.ringKrullDim_le_and_isClosed_comap (f.app U).hom
        (f.isIntegral_app U hU)).1
    _ ≤ topologicalKrullDim Y := topologicalKrullDim_subspace_le Y U

/-- If `f : X ⟶ Y` is integral and surjective, then `dim X = dim Y` ([Stacks, Tag 0ECG]). -/
@[stacks 0ECG "surjective case", ega "0 16.1.5" "equality case"]
lemma topologicalKrullDim_eq_of_isIntegralHom_of_surjective {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIntegralHom f] [Surjective f] :
    topologicalKrullDim X = topologicalKrullDim Y :=
  le_antisymm (topologicalKrullDim_le_of_isIntegralHom f)
    (Topology.topologicalKrullDim_le_of_surjective_of_specializingMap_or_generalizingMap
      (f : X → Y) f.continuous ((surjective_iff f).mp inferInstance)
      (Or.inl f.isClosedMap.specializingMap))

end AlgebraicGeometry

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Henselian/Henselization/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.QuasiFinite

/-!
# Basic properties of henselizations

## Main results

* `IsLocalRing.IsHenselization.exists_residueFieldAlgebra`: a henselization of `R` with residue
  field `L` is one with respect to its own residue field.
* `IsLocalRing.exists_isHenselization_residueField`: every local ring has a henselization.

## Implementation notes

The extension `L` does not occur in some conclusions and is given by name there, as `(L := L)`.

## References

* [StacksProject 04GN](https://stacks.math.columbia.edu/tag/04GN)
* [StacksProject 04GP](https://stacks.math.columbia.edu/tag/04GP)
-/

@[expose] public section

open IsLocalRing

universe u v w

namespace IsLocalRing.IsHenselization

variable {R : Type u} [CommRing R] [IsLocalRing R] {L : Type v} [Field L]
  [Algebra (ResidueField R) L] {Rh : Type w} [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]

/-- If `Rh` is a henselization of `R` with residue field `L`, then it is also one with residue field
its own residue field, for the `κ`-algebra structure on `ResidueField Rh` given by the residue map
of `R → Rh`; and if `L` is a separable algebraic closure of `κ`, so is `ResidueField Rh`. -/
theorem exists_residueFieldAlgebra [IsHenselization R L Rh] :
    ∃ _ : Algebra (ResidueField R) (ResidueField Rh),
      IsHenselization R (ResidueField Rh) Rh ∧
        (IsSepClosure (ResidueField R) L → IsSepClosure (ResidueField R) (ResidueField Rh)) ∧
        ∀ x : R, algebraMap (ResidueField R) (ResidueField Rh) (residue R x) =
          residue Rh (algebraMap R Rh x) := by
  obtain ⟨e, he⟩ := exists_residueFieldEquiv (R := R) (L := L) (Rh := Rh)
  let : Algebra (ResidueField R) (ResidueField Rh) :=
    (e.toRingHom.comp (algebraMap (ResidueField R) L)).toAlgebra
  refine ⟨this, ⟨henselian (R := R) (L := L), ind_etale (L := L), RingEquiv.refl _, he⟩,
    fun hsep ↦ ?_, he⟩
  have := IsSepClosure.sep_closed (ResidueField R) (K := L)
  let e' : L ≃ₐ[ResidueField R] ResidueField Rh := { e with commutes' := fun _ ↦ rfl }
  exact ⟨IsSepClosed.of_ringEquiv e'.symm.toRingEquiv, AlgEquiv.Algebra.isSeparable e'⟩

end IsLocalRing.IsHenselization

namespace IsLocalRing

/-- Every local ring `R` admits a henselization in the universe of `R`, with its residue field as
the prescribed residue extension. -/
theorem exists_isHenselization_residueField (R : Type u) [CommRing R] [IsLocalRing R] :
    ∃ (Rh : Type u) (_ : CommRing Rh) (_ : IsLocalRing Rh) (_ : Algebra R Rh),
      IsHenselization R (ResidueField R) Rh := by
  obtain ⟨Rh, _, _, _, _, hh, hi, -, hr⟩ := exists_henselization R
  refine ⟨Rh, inferInstance, inferInstance, inferInstance, IsHenselization.of_ind_etale hh hi
    ⟨RingEquiv.ofBijective (ResidueField.map (algebraMap R Rh)) hr, fun a ↦ ?_⟩⟩
  exact ResidueField.map_residue (algebraMap R Rh) a

end IsLocalRing

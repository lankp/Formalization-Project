/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Germs/EtaleStalkDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Order.CompletePartialOrder
public import Preliminaries.MoreOnAlgebra.Etale.Height
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs

/-!
# Étale morphisms preserve the dimension of local rings

`AlgebraicGeometry.ringKrullDim_stalk_eq_of_etale`: for an étale morphism of schemes `f : U ⟶ V`,
the local rings at `u` and at `f u` have the same Krull dimension.

## References

* [Stacks Project, Tag 04N8](https://stacks.math.columbia.edu/tag/04N8)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- An étale morphism preserves the Krull dimension of the local ring at a point. -/
@[stacks 04N8, ega "IV 17.6.4"]
theorem ringKrullDim_stalk_eq_of_etale {U V : Scheme.{u}} (f : U ⟶ V) [Etale f] (u : U) :
    ringKrullDim (U.presheaf.stalk u) = ringKrullDim (V.presheaf.stalk (f u)) := by
  obtain ⟨W, hW, huW, Z, hZ, hWZ, hf⟩ :=
    (etale_iff_forall_etaleAt f).mp ‹Etale f› u
  let q := (hW.primeIdealOf ⟨u, huW⟩).asIdeal
  let p := (hZ.primeIdealOf ⟨f u, hWZ huW⟩).asIdeal
  let _ := U.presheaf.algebra_section_stalk ⟨u, huW⟩
  let _ := V.presheaf.algebra_section_stalk ⟨f u, hWZ huW⟩
  let _ := hW.isLocalization_stalk ⟨u, huW⟩
  let _ := hZ.isLocalization_stalk ⟨f u, hWZ huW⟩
  have hpq : p = q.comap (f.appLE Z W hWZ).hom := congrArg PrimeSpectrum.asIdeal
    (IsAffineOpen.comap_primeIdealOf_appLE Z hZ W hW hWZ huW).symm
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height q _,
    IsLocalization.AtPrime.ringKrullDim_eq_height p _]
  exact_mod_cast (RingHom.Etale.height_eq_height hf p q hpq).symm

end AlgebraicGeometry

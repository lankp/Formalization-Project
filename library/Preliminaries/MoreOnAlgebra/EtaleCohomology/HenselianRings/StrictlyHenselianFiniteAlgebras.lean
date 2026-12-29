/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/HenselianRings/StrictlyHenselianFiniteAlgebras.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.Henselian
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Henselian.QuasiFinite
public import Preliminaries.MoreOnAlgebra.Variety.CompleteLocal.StrictlyHenselian
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.QuasiFinite
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Finite algebras over a strictly henselian local ring

A module-finite algebra over a strictly henselian local ring splits as a finite product of
strictly henselian local rings: the henselian decomposition of such an algebra already has
local factors, and each factor is again strictly henselian because its residue field is
algebraic over the separably closed residue field of the base.

The homomorphisms from such an algebra to an algebraically closed field over a fixed local
homomorphism from the base are in bijection with the index set of the decomposition: each local
factor admits exactly one.

## Main results

* `DCAG.Henselian.henselianLocalRing_of_ringEquiv`: henselianness of a local ring transfers
  along a ring isomorphism.
-/

@[expose] public noncomputable section

open IsLocalRing

universe u

namespace DCAG.Henselian

/-- A ring isomorphic to a henselian local ring is henselian local. -/
theorem henselianLocalRing_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [HenselianLocalRing R] (e : R ≃+* S) : HenselianLocalRing S := by
  let : IsLocalRing S := e.isLocalRing
  refine { is_henselian := ?_ }
  intro p hp a ha hunit
  have evalMap (q : Polynomial S) (x : S) :
      (q.map (e.symm : S →+* R)).eval (e.symm x) = e.symm (q.eval x) := by
    rw [Polynomial.eval_map]
    exact Polynomial.eval₂_at_apply (e.symm : S →+* R) x
  have hmem : (p.map (e.symm : S →+* R)).eval (e.symm a) ∈ maximalIdeal R := by
    rw [mem_maximalIdeal, mem_nonunits_iff, evalMap, isUnit_map_iff]
    exact (mem_maximalIdeal _).mp ha
  have hunit' : IsUnit ((p.map (e.symm : S →+* R)).derivative.eval (e.symm a)) := by
    rw [Polynomial.derivative_map, evalMap]
    exact hunit.map (e.symm : S →+* R)
  obtain ⟨b, hb, hba⟩ := HenselianLocalRing.is_henselian
    (p.map (e.symm : S →+* R)) (hp.map _) (e.symm a) hmem hunit'
  refine ⟨e b, ?_, ?_⟩
  · apply e.symm.injective
    simpa only [Polynomial.IsRoot, ← evalMap, RingEquiv.symm_apply_apply, map_zero] using hb
  · rw [mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff e.symm, map_sub,
      e.symm_apply_apply]
    exact (mem_maximalIdeal _).mp hba

end DCAG.Henselian

/-- A ring isomorphic to a strictly henselian local ring is strictly henselian local. -/
theorem strictlyHenselianLocalRing_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [StrictlyHenselianLocalRing R] (e : R ≃+* S) : StrictlyHenselianLocalRing S := by
  let : IsLocalRing S := e.isLocalRing
  let : HenselianLocalRing S := DCAG.Henselian.henselianLocalRing_of_ringEquiv e
  let : IsSepClosed (ResidueField S) :=
    IsSepClosed.of_ringEquiv (ResidueField.mapEquiv e.symm)
  exact ⟨⟩

end

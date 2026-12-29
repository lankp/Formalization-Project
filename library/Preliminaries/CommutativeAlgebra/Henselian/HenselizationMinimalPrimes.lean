/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Henselian/HenselizationMinimalPrimes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Pi
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotEquivMapPow
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.FlatnessAndReducedness
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NormalityAndDimension
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NoetherianCompletions
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.DepthRegularityAndFibres
public import Preliminaries.CommutativeAlgebra.Etale.IndEtaleUniverse
public import Preliminaries.CommutativeAlgebra.AdicCompletion.SmulTopPow
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Generic fields after henselization

Let `A` be a Noetherian local ring and let `B` be a henselization or a strict henselization
of `A`. Then `B` is Noetherian, and its minimal primes are exactly the primes lying over
minimal primes of `A`. Base changing the product of the generic residue fields of `A` to `B`
gives the product of the generic residue fields of `B`.

## Main definitions

* `DCAG.adicCompletionLinearEquivMap` compares the `I`-adic completion of an
  `R`-algebra `U` as an `R`-module with its `I·U`-adic completion as a `U`-module.

## Main results

* `IsLocalRing.isNoetherianRing_of_isHenselization` says that a henselization of a
  Noetherian local ring is Noetherian.

Supporting results of independent interest:

* `DCAG.isNoetherianRing_of_indEtale`: an ind-étale local algebra over a Noetherian
  local ring, with local structure map, is Noetherian.

## Implementation notes

Both henselizations and strict henselizations are expressed by
`IsLocalRing.IsHenselization A L B`: in the first case `L` is the residue field of `A`, and
in the second it is a chosen separable closure. The statements hold uniformly for every
residue-field extension admitted by this predicate, so `L` is a genuine parameter and lives
in its own universe `v`, independent of the universes `u` of `A` and `w` of `B`.

The three main results are in the `IsLocalRing` namespace because the root name
`isNoetherianRing_of_isHenselization` is already taken, by the weaker `L = ResidueField A`
form in `StacksFrontier.RingTheory.Branches.Completion`; the present form subsumes it. The
supporting layer is in `DCAG` for the same reason, matching the `DCAG.IndEtale`
API it is built on.

Noetherianness of `B` is proved through `DCAG.isNoetherianRing_of_indEtale`, which is
stated for a single universe. The three universes are reconciled by `ULift`ing `A` and `B`
into `Type (max u w)` rather than by narrowing the statement;
`DCAG.indEtale_of_equiv` transports the ind-étale hypothesis across those lifts.

`Ideal.nonempty_fiber_residue_algEquiv` already provides the comparison
`p.Fiber B ⧸ P ≃ₐ[κ(p)] κ(q)` over the residue field of `p`. The last result needs it over
`B` instead, so `DCAG.nonempty_fiber_residue_algEquiv_right` reproves it with the
`B`-algebra structure coming from `Algebra.TensorProduct.rightAlgebra`; the `κ(p)`-linear
form does not imply the `B`-linear one.

The finite families of minimal primes in the source are represented intrinsically by the
subtypes `minimalPrimes A` and `minimalPrimes B` rather than by an indexing of a list. The
last result is an equivalence of `B`-algebras, so it is the canonical equivalence: its maps
out of `B` are the residue maps, and their kernels distinguish the factors.

## References

* [Stacks Project, Tag 06LJ](https://stacks.math.columbia.edu/tag/06LJ)
* [Stacks Project, Tag 0AH1](https://stacks.math.columbia.edu/tag/0AH1)
-/

@[expose] public section

open scoped TensorProduct

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace DCAG

/-- An ind-étale local algebra `S` over a Noetherian local ring `R`, whose structure map is
local, is Noetherian.

The completion `S^∧` at the maximal ideal of `S` is a complete local ring whose maximal ideal
is finitely generated, hence Noetherian; it is faithfully flat over `S` because it is flat and
the structure map is local; and Noetherianness descends along a faithfully flat map. -/
theorem isNoetherianRing_of_indEtale
    {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)] [IsNoetherianRing R]
    (hi : (CommAlgCat.etale.{u} R).ind.{u} (CommAlgCat.of R S)) :
    IsNoetherianRing S := by
  have : Module.Flat R S := CommAlgCat.flat_of_ind_etale hi
  have hm := CommAlgCat.map_maximalIdeal_of_ind_etale hi
  have hfg : (IsLocalRing.maximalIdeal S).FG :=
    hm ▸ (IsLocalRing.maximalIdeal R).fg_of_isNoetherianRing.map _
  have : Module.Flat R (AdicCompletion (IsLocalRing.maximalIdeal R) S) :=
    _root_.adicCompletion_flat_of_flat _ _
  have : Module.Flat R (AdicCompletion (IsLocalRing.maximalIdeal S) S) := by
    rw [← hm]
    exact Module.Flat.of_linearEquiv (adicCompletionLinearEquivMap _ _).symm
  have : Module.Flat S (AdicCompletion (IsLocalRing.maximalIdeal S) S) :=
    CommAlgCat.flat_of_ind_etale_restrictScalars hi
  have := AdicCompletion.isLocalRing_of_fg hfg
  have := AdicCompletion.algebraMap_isLocalHom_of_fg hfg
  have : IsNoetherianRing (AdicCompletion (IsLocalRing.maximalIdeal S) S) :=
    complete_local_ring_noetherian _ (AdicCompletion.isAdicComplete_of_fg hfg)
      (AdicCompletion.maximalIdeal_eq_map_of_fg hfg ▸ hfg.map _)
  have : Module.FaithfullyFlat S (AdicCompletion (IsLocalRing.maximalIdeal S) S) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact descent_noetherian (algebraMap S (AdicCompletion (IsLocalRing.maximalIdeal S) S))
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance) inferInstance

end DCAG

namespace IsLocalRing

variable {A : Type u} {B : Type w} [CommRing A] [CommRing B] [IsLocalRing A]
  [IsLocalRing B] [Algebra A B] (L : Type v) [Field L]
  [Algebra (IsLocalRing.ResidueField A) L]
  [IsLocalRing.IsHenselization A L B]

include L in
/-- A henselization or strict henselization of a Noetherian local ring is Noetherian. -/
@[ega "IV 18.6.6" "(v)",
  ega "IV 18.8.8" "(iv)",
  sga "4 VIII 4.1" "more general",
  sga "4 VIII 4.4" "more general"]
theorem isNoetherianRing_of_isHenselization [IsNoetherianRing A] :
    IsNoetherianRing B := by
  let A' := ULift.{w} A
  let B' := ULift.{u} B
  let : Algebra A' B' := ULift.algebra' A B'
  have : IsLocalRing A' := ULift.ringEquiv.symm.isLocalRing
  have : IsLocalRing B' := ULift.ringEquiv.symm.isLocalRing
  have : IsNoetherianRing A' := isNoetherianRing_of_ringEquiv A ULift.ringEquiv.symm
  have : IsLocalHom (algebraMap A B) := IsLocalRing.IsHenselization.isLocalHom (L := L)
  have : IsLocalHom (algebraMap A' B') := ⟨fun a ha =>
    (isUnit_of_map_unit (algebraMap A B) a.down (ha.map (ULift.ringEquiv : B' ≃+* B).toRingHom)).map
      (ULift.ringEquiv : A' ≃+* A).symm.toRingHom⟩
  have hi : DCAG.IndEtale A' B' := DCAG.indEtale_of_equiv
    ULift.ringEquiv.symm ULift.ringEquiv.symm (fun _ => rfl)
    (IsLocalRing.IsHenselization.ind_etale (R := A) (L := L) (Rh := B))
  have : IsNoetherianRing B' :=
    DCAG.isNoetherianRing_of_indEtale (DCAG.indEtale_iff.mp hi)
  exact isNoetherianRing_of_ringEquiv B' ULift.ringEquiv

end IsLocalRing

end

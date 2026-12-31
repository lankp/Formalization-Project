/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Henselian/HenselizationMinimalPrimes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.DepthRegularityAndFibres
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotEquivMapPow
public import Preliminaries.CommutativeAlgebra.Etale.IndEtaleUniverse
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion

/-!
# Minimal primes of a henselization

Let `A` be a Noetherian local ring and `B` a henselization of `A` with any residue field.

## Main definitions

* `DCAG.adicCompletionLinearEquivMap`: for an `R`-algebra `U` the `I`-adic completion as a module is
  the `IU`-adic completion.

## Main results

* `IsLocalRing.isNoetherianRing_of_isHenselization`: `B` is Noetherian.
* `DCAG.isNoetherianRing_of_indEtale`: the same for ind-étale local algebras.

The minimal primes of `B` are the primes over minimal primes of `A`, and the base change to `B` of
the product of their residue fields is the product of the residue fields of the minimal primes of
`B`.

## References

* [Stacks Project, Tag 06LJ](https://stacks.math.columbia.edu/tag/06LJ)
* [Stacks Project, Tag 0AH1](https://stacks.math.columbia.edu/tag/0AH1)
-/

@[expose] public section

open scoped TensorProduct

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace DCAG

/-- An ind-étale local algebra over a Noetherian local ring with local structure map is
Noetherian. -/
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
    _root_.AdicCompletion.flat_of_flat _ _
  have : Module.Flat R (AdicCompletion (IsLocalRing.maximalIdeal S) S) := by
    rw [← hm]
    exact Module.Flat.of_linearEquiv (adicCompletionLinearEquivMap _ _).symm
  have : Module.Flat S (AdicCompletion (IsLocalRing.maximalIdeal S) S) :=
    CommAlgCat.flat_of_ind_etale_restrictScalars hi
  have := AdicCompletion.isLocalRing_of_fg hfg
  have := AdicCompletion.algebraMap_isLocalHom_of_fg hfg
  have : IsNoetherianRing (AdicCompletion (IsLocalRing.maximalIdeal S) S) :=
    isNoetherianRing_of_isAdicComplete_maximalIdeal _ (AdicCompletion.isAdicComplete_of_fg hfg)
      (AdicCompletion.maximalIdeal_eq_map_of_fg hfg ▸ hfg.map _)
  have : Module.FaithfullyFlat S (AdicCompletion (IsLocalRing.maximalIdeal S) S) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact RingHom.FaithfullyFlat.isNoetherianRing
    (algebraMap S (AdicCompletion (IsLocalRing.maximalIdeal S) S))
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance) inferInstance

end DCAG

namespace IsLocalRing

variable {A : Type u} {B : Type w} [CommRing A] [CommRing B] [IsLocalRing A]
  [IsLocalRing B] [Algebra A B] (L : Type v) [Field L]
  [Algebra (IsLocalRing.ResidueField A) L]
  [IsLocalRing.IsHenselization A L B]

include L in
/-- A henselization or strict henselization of a Noetherian local ring is Noetherian. See also
[SGA, 4 VIII 4.1], [SGA, 4 VIII 4.4], [EGA, IV 18.6.6], [EGA, IV 18.8.8]. -/
theorem isNoetherianRing_of_isHenselization [IsNoetherianRing A] :
    IsNoetherianRing B := by
  let A' := ULift.{w} A
  let B' := ULift.{u} B
  let : Algebra A' B' := ULift.algebra' A B'
  have : IsLocalRing A' := ULift.ringEquiv.symm.isLocalRing
  have : IsLocalRing B' := ULift.ringEquiv.symm.isLocalRing
  have : IsNoetherianRing A' := isNoetherianRing_of_ringEquiv A ULift.ringEquiv.symm
  have : IsLocalHom (algebraMap A B) := IsLocalRing.IsHenselization.isLocalHom (L := L)
  have : IsLocalHom (algebraMap A' B') := ⟨fun a ha ↦
    (isUnit_of_map_unit (algebraMap A B) a.down (ha.map (ULift.ringEquiv : B' ≃+* B).toRingHom)).map
      (ULift.ringEquiv : A' ≃+* A).symm.toRingHom⟩
  have hi : DCAG.IndEtale A' B' := DCAG.indEtale_of_equiv
    ULift.ringEquiv.symm ULift.ringEquiv.symm (fun _ ↦ rfl)
    (IsLocalRing.IsHenselization.ind_etale (R := A) (L := L) (Rh := B))
  have : IsNoetherianRing B' :=
    DCAG.isNoetherianRing_of_indEtale (DCAG.indEtale_iff.mp hi)
  exact isNoetherianRing_of_ringEquiv B' ULift.ringEquiv

end IsLocalRing

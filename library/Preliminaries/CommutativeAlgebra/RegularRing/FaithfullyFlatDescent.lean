/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/RegularRing/FaithfullyFlatDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Support
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.FlatLocalHom

/-!
# Faithfully flat descent of regularity

## Main results

* `IsRegularRing.of_faithfullyFlat`: for `R → S` faithfully flat with `S` regular, `R` is regular.

## References

* [Stacks Project, Tag 07NG](https://stacks.math.columbia.edu/tag/07NG)
-/

@[expose] public section

universe u v

namespace DCAG.RegularRing.FlatDescent

open TensorProduct in
/-- If `R → S` is faithfully flat and `S` is Noetherian, then `R` is Noetherian. See also
[EGA, 0 6.5.2]. -/
private theorem IsNoetherianRing.of_faithfullyFlat {R : Type u} (S : Type v) [CommRing R]
    [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S] [IsNoetherianRing S] :
    IsNoetherianRing R :=
  Submodule.IsNoetherian.of_isNoetherian_tensorProduct_of_faithfullyFlat (A := S)
    (isNoetherian_of_linearEquiv (Algebra.TensorProduct.rid R S S).symm.toLinearEquiv)

/-- If `R → S` is faithfully flat and `S` is regular, then `R` is regular. -/
@[stacks 07NG]
theorem _root_.IsRegularRing.of_faithfullyFlat {R : Type u} (S : Type v) [CommRing R]
    [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] [IsRegularRing S] : IsRegularRing R := by
  have hR : IsNoetherianRing R := IsNoetherianRing.of_faithfullyFlat S
  rw [isRegularRing_iff]
  intro p hp
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (A := R) (B := S) p
  have hcomap : p = q.comap (algebraMap R S) := hqp.over
  let _ : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
    (Localization.localRingHom p q (algebraMap R S) hcomap).toAlgebra
  have : Module.Flat (Localization.AtPrime p) (Localization.AtPrime q) :=
    RingHom.Flat.localRingHom (RingHom.flat_algebraMap_iff.mpr inferInstance) q p hcomap
  have : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) :=
    Localization.isLocalHom_localRingHom p q (algebraMap R S) hcomap
  have : IsNoetherianRing (Localization.AtPrime p) :=
    IsLocalization.isNoetherianRing p.primeCompl _ hR
  exact IsRegularLocalRing.of_flat_of_isLocalHom (Localization.AtPrime q)

end DCAG.RegularRing.FlatDescent

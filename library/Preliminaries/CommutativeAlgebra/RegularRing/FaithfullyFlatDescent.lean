/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/RegularRing/FaithfullyFlatDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.RegularLocalRing.FlatLocalHom
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Faithfully flat descent of regularity

## Main results

* `IsRegularRing.of_faithfullyFlat`: for `R → S` faithfully flat with `S` regular, `R` is regular.

## References

* [Stacks Project, Tag 07NG](https://stacks.math.columbia.edu/tag/07NG)
-/

@[expose] public section

universe u v

@[expose] public section

namespace DCAG.RegularRing.FlatDescent

open TensorProduct in
/-- **Noetherianness descends along a faithfully flat ring map** (Stacks 033E). This is the
ring-level shadow of Mathlib's module-level
`Submodule.IsNoetherian.of_isNoetherian_tensorProduct_of_faithfullyFlat`, applied to `M = R`
after identifying `S ⊗[R] R` with `S`. -/
@[ega "0 6.5.2" "special case"]
private theorem IsNoetherianRing.of_faithfullyFlat {R : Type u} (S : Type v) [CommRing R]
    [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S] [IsNoetherianRing S] :
    IsNoetherianRing R :=
  Submodule.IsNoetherian.of_isNoetherian_tensorProduct_of_faithfullyFlat (A := S)
    (isNoetherian_of_linearEquiv (Algebra.TensorProduct.rid R S S).symm.toLinearEquiv)

/-- **Regularity descends along a faithfully flat ring map** (Stacks 07NG). Let `R → S` be a ring
map. If it is faithfully flat and `S` is a regular ring, then `R` is a regular ring. -/
@[stacks 07NG "The source's \"regular ring\" is Mathlib's class `IsRegularRing` \
  (Definition 00OD), which already includes Noetherianness, so the Noetherianness of `R` that the \
  source derives from Lemma 033E is part of the conclusion; the ring map `R → S` is an \
  `Algebra R S` instance and its faithful flatness is `Module.FaithfullyFlat R S`, equal to \
  `(algebraMap R S).FaithfullyFlat` by `RingHom.faithfullyFlat_algebraMap_iff`."]
public theorem _root_.IsRegularRing.of_faithfullyFlat {R : Type u} (S : Type v) [CommRing R]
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

end

@[expose] public section

end

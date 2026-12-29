/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/TorAmplitude/CompositionCanonical.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Composition
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FlatResolution

/-!
# Tor amplitude and derived tensor products, at the canonical derived tensor product

At the canonical derived tensor product of Stacks 0BYI, Tor amplitudes add under derived tensor
product (Stacks 0B66), and restriction of scalars along a ring map `A → B` of Tor dimension at
most `d` sends a complex of Tor amplitude in `[a, b]` to one of Tor amplitude in `[a - d, b]`
(Stacks 066K), with the two rings and the carriers of the complex in independent universes.

## Main definitions

* `DCAG.TorAmplitude.moduleLift`: the embedding `ModuleCat.{v} R ⥤
  ModuleCat.{max u v w} (ULift.{max v w} R)` of the modules of a ring `R : Type u` into a common
  ambient universe, changing neither the ring nor the module structure.
* `DCAG.TorAmplitude.HasTorAmplitudeCanonicalLift`: Tor amplitude of an object of
  `D(ModuleCat.{v} R)` measured, after `moduleLift`, at the canonical derived tensor product of
  the lifted ring.

## Main results

* `DCAG.TorAmplitude.hasTorAmplitudeCanonical_derivedTensorProduct`: Stacks 0B66 at the
  canonical derived tensor product.

## References

* [Stacks Project, Tag 066K](https://stacks.math.columbia.edu/tag/066K)
* [Stacks Project, Tag 0B66](https://stacks.math.columbia.edu/tag/0B66)
* [Stacks Project, Tag 0BYI](https://stacks.math.columbia.edu/tag/0BYI)
-/

open CategoryTheory CategoryTheory.Limits CochainComplex.DerivedTensor

namespace DCAG.TorAmplitude

universe u v w

attribute [local instance] HasDerivedCategory.standard

@[expose] public section

/-! ### Stacks 0B66 at the canonical derived tensor product -/

/-- Let `A → B` be a map of commutative rings and let `K` and `L` be complexes of `B`-modules. If
`K` has Tor amplitude in `[a, b]` as a complex of `B`-modules and `L`, after restriction of
scalars, has Tor amplitude in `[c, d]` as a complex of `A`-modules, then `K ⊗_B^L L`, after
restriction of scalars, has Tor amplitude in `[a + c, b + d]` as a complex of `A`-modules.

All three Tor amplitudes are those of Stacks 0652 at the canonical derived tensor product of
Stacks 0BYI, and `K ⊗_B^L L` is that canonical derived tensor product over `B`. -/
@[stacks 0B66]
public theorem hasTorAmplitudeCanonical_derivedTensorProduct
    (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    (K L : CochainComplex (ModuleCat.{u} B) ℤ) (a b c d : ℤ)
    (hK : HasTorAmplitudeCanonical B (DerivedCategory.Q.obj K) a b)
    (hL : HasTorAmplitudeCanonical A
      ((ModuleCat.restrictScalars (algebraMap A B)).mapDerivedCategory.obj
        (DerivedCategory.Q.obj L)) c d) :
    HasTorAmplitudeCanonical A
      ((ModuleCat.restrictScalars (algebraMap A B)).mapDerivedCategory.obj
        (((canonicalDerivedTensorProduct B).tensor.obj (DerivedCategory.Q.obj K)).obj
          (DerivedCategory.Q.obj L))) (a + c) (b + d) :=
  (hasTorAmplitudeIn_canonical_iff A _ (a + c) (b + d)).mp
    (hasTorAmplitudeIn_derivedTensor A B (canonicalDerivedTensorProduct A)
      (canonicalDerivedTensorProduct B) (canonicalTensorComparison B)
      (canonicalTensorIsLeftDerived B) K L a b c d
      ((hasTorAmplitudeIn_canonical_iff B _ a b).mpr hK)
      ((hasTorAmplitudeIn_canonical_iff A _ c d).mpr hL))

/-! ### Stacks 066K at independent universes -/

/-- Lift a ring `R : Type u` and the carriers of its modules into the single universe
`max u v w`, changing neither the ring nor the module structure. -/
public noncomputable abbrev moduleLift (R : Type u) [CommRing R] :
    ModuleCat.{v} R ⥤ ModuleCat.{max u v w} (ULift.{max v w} R) :=
  ModuleCat.uliftFunctor.{max u w, v} R ⋙
    ModuleCat.restrictScalars ULift.ringEquiv.toRingHom

/-- `DCAG.TorAmplitude.moduleLift` preserves finite limits. -/
public instance moduleLift_preservesFiniteLimits (R : Type u) [CommRing R] :
    PreservesFiniteLimits (moduleLift.{u, v, w} R) :=
  comp_preservesFiniteLimits _ _

/-- `DCAG.TorAmplitude.moduleLift` preserves finite colimits. -/
public instance moduleLift_preservesFiniteColimits (R : Type u) [CommRing R] :
    PreservesFiniteColimits (moduleLift.{u, v, w} R) :=
  comp_preservesFiniteColimits _ _

/-- Tor amplitude in `[a, b]` for an object of `D(ModuleCat.{v} R)`, where `R : Type u`, measured
at the canonical derived tensor product of the lifted ring `ULift.{max v w} R` after transporting
along `moduleLift`. Here `u` is the universe of the ring, `v` that of the module carriers and `w`
an auxiliary ambient universe. -/
public def HasTorAmplitudeCanonicalLift {R : Type u} [CommRing R]
    (K : DerivedCategory (ModuleCat.{v} R)) (a b : ℤ) : Prop :=
  HasTorAmplitudeCanonical (ULift.{max v w} R)
    ((moduleLift.{u, v, w} R).mapDerivedCategory.obj K) a b

end

end DCAG.TorAmplitude

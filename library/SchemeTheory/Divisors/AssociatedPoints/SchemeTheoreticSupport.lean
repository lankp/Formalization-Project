/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/AssociatedPoints/SchemeTheoreticSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.ClosedPushforward.Basic
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherentKernel.Basic
public import SchemeTheory.Divisors.CoherentPullback.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic
public import SchemeTheory.Descent.Finiteness.PushforwardFinite
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.Basic
public import SchemeTheory.Divisors.AssociatedPoints.Embedded
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.MorphismWeaklyAssociated.Pushforward
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import SchemeTheory.MorphismsOfSchemes.Support.AffineOpen
public import SchemeTheory.PropertiesOfSchemes.PrincipalOpens.Sections
public import Preliminaries.SheavesOfModules.Support
public import Preliminaries.CommutativeAlgebra.Ideal.Annihilator.FlatBaseChange
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Defs
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Embedded
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentWeakSerre
public import Preliminaries.ModulesOnSites.Sheaf.FiniteTypeKernel
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorExactnessSheafify
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomSlice
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomStalk
public import Preliminaries.ModulesOnSites.Presheaf.InternalHom
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.RingTheory.Ideal.Maps
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomLeftExact
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Mathlib.Geometry.RingedSpace.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Sites.Spaces
import SchemeTheory.MoreOnFlatness.RelativelyPure.BaseChange

/-!
# The scheme-theoretic support of a coherent module with no embedded associated points

The annihilator ideal sheaf of a coherent module `F` on a locally Noetherian scheme `X` cuts
out the scheme-theoretic support of `F`.  If `F` has no embedded associated points, then that
closed subscheme has no embedded points, and `F` descends along it to a coherent module with
full support which again has no embedded associated points.

## Main results

* `AlgebraicGeometry.isAssociatedPrime_map_of_ringEquiv` and
  `AlgebraicGeometry.hasNoEmbeddedAssociatedPrimes_of_ringEquiv`: associated primes of a
  Noetherian ring over itself, and the absence of embedded ones, transport along a ring
  isomorphism.

## Implementation notes

The ideal sheaf itself and the identification of its support with the support of the module are
`AlgebraicGeometry.annihilatorIdeal'` and
`AlgebraicGeometry.supp_eq_annihilatorIdeal_support`, which this file imports rather than
reproves; coherence of the annihilator as a subsheaf of the structure sheaf is
`DCAG.SheafOfModules.isCoherent_annihilatorSheaf`.

The descent is *constructed*, not merely shown to exist: it is the pullback `i^*F` along the
closed immersion `i`, which is coherent by [Stacks, Tag 0EBF] because the subscheme is locally
Noetherian, and whose pushforward is identified with `F` by the essential-image half of
[Stacks, Tag 08KS] (`DCAG.ClosedImmersion.isIso_unit_app_of_smul_eq_zero`), the hypothesis of
which is exactly that the annihilator kills the sections of `F`.  No separate quasi-coherent
descent statement is needed.

The absence of embedded points on the subscheme is the affine-local statement
[Stacks, Tag 02M8] about `R ⧸ Ann_R(M)`, transported to `Γ(Z, i⁻¹U)` along the ring isomorphism
`Scheme.IdealSheafData.subschemeObjIso`.  The transport of associated primes along a ring
isomorphism is `AlgebraicGeometry.isAssociatedPrime_map_of_ringEquiv`, stated for Mathlib's
`IsAssociatedPrime` so that the colon ideals involved never have to be rewritten between their
`Ideal` and `Submodule` spellings; it routes through `Ideal.map_comap_of_equiv`, so that the
underlying ring map appears at a single spelling and no lemma has to be key-matched against a
goal mixing `e` with `(e : R →+* S)`.

## References

* [Stacks Project, Tag 02OM](https://stacks.math.columbia.edu/tag/02OM)
* [Stacks Project, Tag 02M8](https://stacks.math.columbia.edu/tag/02M8)
* [Stacks Project, Tag 02OK](https://stacks.math.columbia.edu/tag/02OK)
* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
* [Stacks Project, Tag 0EBF](https://stacks.math.columbia.edu/tag/0EBF)
* [Stacks Project, Tag 0H2H](https://stacks.math.columbia.edu/tag/0H2H)
* [Stacks Project, Tag 0H2L](https://stacks.math.columbia.edu/tag/0H2L)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### Transport of associated primes along a ring isomorphism -/

/-- The associated primes of a Noetherian commutative ring, viewed as a module over itself, are
carried to one another by a ring isomorphism. -/
theorem isAssociatedPrime_map_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsNoetherianRing R] [IsNoetherianRing S] (e : R ≃+* S) {p : Ideal R}
    (hp : IsAssociatedPrime p R) : IsAssociatedPrime (p.map (e : R →+* S)) S := by
  obtain ⟨hprime, a, hpa⟩ := isAssociatedPrime_iff.mp hp
  have hmemR (r : R) : r ∈ p ↔ r * a = 0 := by
    rw [hpa, Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul]
  rw [Ideal.map_comap_of_equiv e]
  refine isAssociatedPrime_iff.mpr
    ⟨Ideal.comap_isPrime (H := hprime) (e.symm : S →+* R) p, e a, ?_⟩
  ext s
  rw [Ideal.mem_comap, Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul]
  refine (hmemR _).trans ⟨fun h => ?_, fun h => e.injective ?_⟩
  · simpa only [map_mul, map_zero, RingEquiv.coe_toRingHom, e.apply_symm_apply] using
      congrArg e h
  · simpa only [map_mul, map_zero, RingEquiv.coe_toRingHom, e.apply_symm_apply] using h

/-- Absence of embedded associated primes of a Noetherian commutative ring over itself is
invariant under ring isomorphism. -/
theorem hasNoEmbeddedAssociatedPrimes_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsNoetherianRing R] [IsNoetherianRing S] (e : R ≃+* S)
    (hS : HasNoEmbeddedAssociatedPrimes S S) : HasNoEmbeddedAssociatedPrimes R R := by
  intro p hp q hq hqp
  have hmap : p.map (e : R →+* S) = q.map (e : R →+* S) :=
    (hS (isAssociatedPrime_map_of_ringEquiv e hp) (isAssociatedPrime_map_of_ringEquiv e hq)
      (Ideal.map_mono hqp)).symm
  have hback (I : Ideal R) : (I.map (e : R →+* S)).map (e.symm : S →+* R) = I := by
    rw [Ideal.map_map, show (e.symm : S →+* R).comp (e : R →+* S) = RingHom.id R from
      RingHom.ext e.symm_apply_apply, Ideal.map_id]
  simpa only [hback] using (congrArg (Ideal.map (e.symm : S →+* R)) hmap).symm

end AlgebraicGeometry

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Regular/AscentAlongRegularRingHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.LocalProperties.Reduced
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.Depth.Dimension
public import Preliminaries.CommutativeAlgebra.Flat.NormalFibres
public import Preliminaries.CommutativeAlgebra.Flat.ReducedFibres
public import Preliminaries.CommutativeAlgebra.GeometricallyRegular.Defs
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs
import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Stability
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Basic
public import Preliminaries.CommutativeAlgebra.Serre.FlatAscent
public import Preliminaries.MoreOnAlgebra.RegularRingHom
public import Preliminaries.Tags.StacksAttribute

open DCAG.Smooth.RegularRingAscent

@[expose] public section

/-!
# Ascending properties along regular ring maps

Let `f : R →+* S` be a regular homomorphism of Noetherian rings: `S` is flat over `R` and every
fibre `p.Fiber S = κ(p) ⊗[R] S` is Noetherian and geometrically regular over `κ(p)`. Then `S` is
reduced, normal, regular or Cohen–Macaulay when `R` is.

## Main results

* `isReduced_of_isRegularRingHom`: the target of a regular ring homomorphism of Noetherian rings
  is reduced when the source is reduced.
* `isNormalRing_of_flat_of_isGeometricallyRegular_fiber`: if `R → S` is flat with geometrically
  regular fibres, `R` and `S` are Noetherian and `R` is normal, then `S` is normal.
* `depth_eq_ringKrullDim_of_isRegularLocalRing`: a regular local ring has self-depth equal to its
  Krull dimension.

## References

* [Stacks Project, Tag 07QK](https://stacks.math.columbia.edu/tag/07QK)
* [Stacks Project, Tag 0BFK](https://stacks.math.columbia.edu/tag/0BFK)
* [Stacks Project, Tag 0H7S](https://stacks.math.columbia.edu/tag/0H7S)
* [Stacks Project, Tag 0H7T](https://stacks.math.columbia.edu/tag/0H7T)
-/

/-! ### Reducedness -/

section

section

set_option maxRecDepth 4096

@[expose] public section

open scoped TensorProduct

universe u v w

/-- A geometrically regular algebra over a field is a regular ring. -/
private theorem isRegularRing_of_isGeometricallyRegular (K A : Type*) [Field K] [CommRing A]
    [Algebra K A] [Algebra.IsGeometricallyRegular K A] : IsRegularRing A :=
  IsRegularRing.of_ringEquiv (Algebra.TensorProduct.lid K A).toRingEquiv

private theorem isReduced_of_isGeometricallyRegular (k A : Type*) [Field k] [CommRing A]
    [Algebra k A] [Algebra.IsGeometricallyRegular k A] : IsReduced A := by
  have := isRegularRing_of_isGeometricallyRegular k A
  exact isReduced_ofLocalizationMaximal A fun J hJ ↦ by
    let : J.IsPrime := hJ.isPrime
    have : IsRegularLocalRing (Localization.AtPrime J) := inferInstance
    have : IsDomain (Localization.AtPrime J) := IsRegularLocalRing.isDomain _
    infer_instance

/-- If `f : R →+* S` is regular, `R` and `S` are Noetherian, and `R` is
reduced, then `S` is reduced. -/
@[stacks 07QK]
public theorem isReduced_of_isRegularRingHom {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : IsRegularRingHom f) [IsNoetherianRing R]
    [IsReduced R] : IsReduced S := by
  let : Algebra R S := f.toAlgebra
  have : Module.Flat R S := hf.1
  have : Finite {q : Ideal R // q ∈ minimalPrimes R} :=
    (minimalPrimes.finite_of_isNoetherianRing R).to_subtype
  refine DCAG.Flatness.ReducedFibreAscent.isReduced_of_flat_of_forall_isReduced_fiber (S := S)
    (ι := {q : Ideal R // q ∈ minimalPrimes R}) Subtype.val
    (hp := fun i ↦ Ideal.IsMinimalPrime.isPrime i.2)
    (fun r hr ↦ DCAG.Flatness.ReducedFibreAscent.eq_zero_of_forall_mem_minimalPrimes
      fun q hq ↦ hr ⟨q, hq⟩) ?_
  intro i
  have : i.1.IsPrime := Ideal.IsMinimalPrime.isPrime i.2
  have : Algebra.IsGeometricallyRegular i.1.ResidueField (i.1.Fiber S) := (hf.2 i.1).2
  exact isReduced_of_isGeometricallyRegular i.1.ResidueField (i.1.Fiber S)

end

end

end

/-! ### Normality -/

section

section

@[expose] public section

universe u v

/-- Let `R → S` be a regular map of Noetherian rings. If `R` is normal, then `S` is normal. -/
@[stacks 0BFK, ega "IV 6.5.4" "(ii), regular fibres"]
public theorem isNormalRing_of_flat_of_isGeometricallyRegular_fiber
    (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]
    [IsNoetherianRing R] [IsNoetherianRing S] [Module.Flat R S]
    (hR : IsNormalRing R)
    (hfiber : ∀ (p : Ideal R) [p.IsPrime],
      Algebra.IsGeometricallyRegular p.ResidueField (p.Fiber S)) :
    IsNormalRing S := by
  apply isNormalRing_of_flat_of_isNormalRing_fiber hR
  intro p _
  have := hfiber p
  have := isRegularRing_of_isGeometricallyRegular p.ResidueField (p.Fiber S)
  exact isNormalRing_of_isRegularRing _

end

end

end

/-! ### Cohen–Macaulayness -/

section

section

@[expose] public section

open IsLocalRing

universe u v

/-- A regular local ring has self-depth equal to its Krull dimension. -/
@[sga "2 IV 5.3"]
lemma depth_eq_ringKrullDim_of_isRegularLocalRing (A : Type*) [CommRing A]
    [IsRegularLocalRing A] :
    (Module.depth A (maximalIdeal A) A : WithBot ℕ∞) = ringKrullDim A := by
  have : IsNoetherianRing A := IsRegularLocalRing.toIsNoetherian
  have h :=
    (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay A).2
  rw [Module.IsMaximalCohenMacaulay] at h
  exact_mod_cast h

end

end

end

end

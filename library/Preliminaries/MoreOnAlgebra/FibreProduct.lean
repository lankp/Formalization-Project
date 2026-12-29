/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/FibreProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.LocalRing.Pullback
public import Preliminaries.Tags.StacksAttribute

/-!
# Fibre products of rings

Let `f : A → B` and `g : C → B` be maps of `R`-algebras.  Their fibre product `A ×_B C` is the
subalgebra of `A × C` cut out by `f a = g c`; it is Mathlib's `AlgHom.pullback`, and for plain
ring maps `RingHom.pullback`.  This file collects the ring-theoretic properties of such a fibre
product that do not involve modules over it.

## Main definitions

* `RingFibreProduct.Situation` is Stacks Tag 08KH: the data of a map `B → A` together with a
  surjection `A' → A` with a specified kernel `I`.  Its `fibreProduct` is the fourth corner
  `B ×_A A'` of the resulting cartesian square, and `pullbackConeIsLimit` records that the
  square really is cartesian.

## Main results

* `RingFibreProduct.pullback_snd_isIntegral_of_surjective` is Stacks Tag 0E1S: the projection
  `B ×_A A' → A'` is integral as soon as `B → A` is integral and `A' → A` is surjective.

## Implementation notes

Finite type of `A ×_B C` is deduced from the Artin-Tate lemma (`fg_of_fg_of_fg`, Stacks Tag
00IS) applied to the tower `R → A ×_B C → A × C`, so the work is in showing that `A × C` is a
finite module over the fibre product.  The source of Tag 00IT also assumes that `B` is of finite
type over `R`; that follows from the hypotheses on `C` and `g`, so it is omitted.

The situation of Tag 08KH is phrased with an explicitly named kernel because the sections on
Milnor patching quantify over that ideal; the cartesian square itself is Mathlib's concrete
pullback cone in `CommRingCat`, which is why the categorical statements are restricted to a
single universe.

## References

* [Stacks Project, Tag 00IT](https://stacks.math.columbia.edu/tag/00IT)
* [Stacks Project, Tag 08KH](https://stacks.math.columbia.edu/tag/08KH)
* [Stacks Project, Tag 08NI](https://stacks.math.columbia.edu/tag/08NI)
* [Stacks Project, Tag 0E1S](https://stacks.math.columbia.edu/tag/0E1S)
-/

@[expose] public section

/-! ### The fibre product situation -/

section

open CategoryTheory CategoryTheory.Limits

namespace RingFibreProduct
universe u uA uA' uB

variable {A : Type uA} {A' : Type uA'} {B : Type uB} [CommRing A] [CommRing A'] [CommRing B]

@[expose] public section

/-- The setup for a ring fibre product `B ×_A A'` in which `A' → A` is surjective and
has the specified ideal `I` as its kernel. -/
@[stacks 08KH]
public structure Situation (toBase : B →+* A) (surjection : A' →+* A)
    (I : Ideal A') : Prop where
  surjective_surjection : Function.Surjective surjection
  ker_surjection : RingHom.ker surjection = I

namespace Situation

variable {A A' B : Type u} [CommRing A] [CommRing A'] [CommRing B]

/-- The canonical cone whose point is `B ×_A A'` and whose legs are the two projections. -/
@[stacks 08KH]
public abbrev pullbackCone {toBase : B →+* A} {surjection : A' →+* A} {I : Ideal A'}
    (_s : Situation toBase surjection I) :
    PullbackCone (CommRingCat.ofHom toBase) (CommRingCat.ofHom surjection) :=
  CommRingCat.pullbackCone (CommRingCat.ofHom toBase) (CommRingCat.ofHom surjection)

end Situation

end

end RingFibreProduct

end

/-! ### Finite type -/

variable {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
variable [Algebra R A] [Algebra R B] [Algebra R C]

/-! ### Integrality of the projections -/

section

section
open CategoryTheory CategoryTheory.Limits Polynomial

namespace RingFibreProduct
universe u

variable {A A' B : Type u} [CommRing A] [CommRing A'] [CommRing B]

/-- The second projection `B ×_A A' → A'` is integral when `B → A` is integral and
`A' → A` is surjective. -/
@[stacks 0E1S]
public theorem pullback_snd_isIntegral_of_surjective (toBase : B →+* A) (surjection : A' →+* A)
    (hSurjective : Function.Surjective surjection) (hIntegral : toBase.IsIntegral) :
    (CommRingCat.pullbackCone (CommRingCat.ofHom toBase)
      (CommRingCat.ofHom surjection)).snd.hom.IsIntegral := by
  let cone := CommRingCat.pullbackCone (CommRingCat.ofHom toBase)
    (CommRingCat.ofHom surjection)
  let fst : cone.pt →+* B := cone.fst.hom
  let snd : cone.pt →+* A' := cone.snd.hom
  have hfst : Function.Surjective fst :=
    RingHom.surjective_pullbackFst_of_surjective toBase surjection hSurjective
  change snd.IsIntegral
  rcases subsingleton_or_nontrivial B with hB | hB
  · have hzero : (0 : A) = 1 := by
      rw [← map_zero toBase, ← map_one toBase, Subsingleton.elim (0 : B) 1]
    have : Subsingleton A := subsingleton_of_zero_eq_one hzero
    intro a'
    let y : cone.pt := ⟨(0, a'), Subsingleton.elim _ _⟩
    refine ⟨X - C y, monic_X_sub_C y, ?_⟩
    rw [eval₂_sub, eval₂_X, eval₂_C]
    change a' - a' = 0
    exact sub_self a'
  have : Nontrivial cone.pt := hfst.nontrivial
  intro x
  obtain ⟨p, hp, hpx⟩ := hIntegral (surjection x)
  obtain ⟨q, hqmap, hqdeg, hq⟩ :=
    lifts_and_natDegree_eq_and_monic (mem_lifts_of_surjective hfst (p * X)) (hp.mul monic_X)
  let e : A' := eval₂ snd x q
  have he : surjection e = 0 := by
    rw [show surjection e = eval₂ (surjection.comp snd) (surjection x) q by
      simp [e, hom_eval₂],
      show surjection.comp snd = toBase.comp fst from RingHom.ext fun y ↦ y.property.symm,
      ← eval₂_map, hqmap]
    simp [hpx]
  let k : cone.pt := ⟨(0, e), by simpa [e] using he.symm⟩
  refine ⟨q - C k, ?_, ?_⟩
  · apply hq.add_of_left
    rw [degree_neg]
    refine degree_C_lt.trans_le ?_
    rw [degree_eq_natDegree hq.ne_zero, hqdeg, natDegree_mul_X hp.ne_zero]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le p.natDegree)
  · rw [eval₂_sub, eval₂_C]
    change e - e = 0
    exact sub_self e

end RingFibreProduct
end

end

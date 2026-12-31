/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Preliminaries.Tags.Attribute
public import SchemeTheory.Divisors.Ramification.Defs
public import SchemeTheory.Divisors.StrictNormalCrossings.Defs
public import SchemeTheory.MorphismsOfSchemes.KummerCover.Defs
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineChartStalkRings
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
import Preliminaries.CommutativeAlgebra.KummerAlgebra.Regular
import Preliminaries.CommutativeAlgebra.RegularLocalRing.ParameterTransfer
import Preliminaries.DerivedCategories.AdjointsForExactFunctors
import Preliminaries.DerivedCategories.DerivableOfInverts
import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveCorepresents
import Preliminaries.DerivedCategories.RightDerivedCoEdge
import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
import Preliminaries.MoreOnAlgebra.Tor.DerivedBaseChangeComparison
import Preliminaries.MoreOnAlgebra.Tor.Independence
import SchemeTheory.CohomologyOfSchemes.AffineVanishingQuasicoherentComplex
import SchemeTheory.Divisors.AssociatedPointPrime.Basic
import SchemeTheory.Divisors.Ramification.Basic
import SchemeTheory.Divisors.StrictNormalCrossings.Affine
import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion
import SchemeTheory.PropertiesOfSchemes.QuasiCoherent.Coherator.Grothendieck
import SchemeTheory.Schemes.SpecStalk

/-!
# Kummer covers: strict normal crossings and ramification

Let `B` be a regular ring in which `w` is a unit, and let $(a_i)$ be a finite family such that at
every prime ideal the members which vanish there form part of a regular system of parameters.

## Main results

* `AlgebraicGeometry.hasStrictNormalCrossingsSupport_zeroLocus_root`: the zero locus of the product
  of the roots is empty or a strict normal crossings divisor.
* `AlgebraicGeometry.ramificationIndex_kummerCover_of_mem`,
  `AlgebraicGeometry.ramificationIndex_kummerCover_of_notMem`: the ramification index at a prime
  divisor is `w` over the zero loci of the $a_i$, and `1` elsewhere.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.20.
-/

public section

open CategoryTheory TopologicalSpace Order IsLocalRing DCAG.DiscreteValuationRing.Ramification

universe u

/-- If the maximal ideal of `A` generates the power $\mathfrak{m}_C^n$ in a Noetherian local domain
`C` which is not a field, then the ramification index is `n`. -/
theorem DCAG.DiscreteValuationRing.Ramification.ramificationIdx_eq_of_map_eq_pow {A C : Type*}
    [CommRing A] [IsLocalRing A] [CommRing C] [IsLocalRing C] [IsNoetherianRing C] [IsDomain C]
    [Algebra A C] (hC : maximalIdeal C ≠ ⊥) {n : ℕ}
    (h : (maximalIdeal A).map (algebraMap A C) = maximalIdeal C ^ n) : ramificationIdx A C = n := by
  refine (ramificationIdx_def A C).trans (Ideal.ramificationIdx'_spec h.le fun hle ↦ ?_)
  have h0 := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal C) (maximalIdeal C ^ n)
    (IsNoetherian.noetherian _) ((h.ge.trans hle).trans (pow_succ' _ _).le)
    (maximalIdeal_le_jacobson _)
  exact hC (IsNilpotent.eq_zero ⟨n, h0⟩)

namespace AlgebraicGeometry

variable {B ι : Type u} [CommRing B] (a : ι → B) (w : ℕ)

/-- The image of a point under a Kummer cover is the preimage of the prime ideal in `B`. -/
theorem mem_asIdeal_kummerCover_iff (x : Spec (.of (KummerAlgebra a w))) (b : B) :
    b ∈ (kummerCover a w x).asIdeal ↔ algebraMap B (KummerAlgebra a w) b ∈ x.asIdeal :=
  .rfl

/-- **Lemma 9.20 (1)** (`lem:vanishing-kummer`), the zero locus of the roots.

Source statement: "Finally, the reduced closed subscheme of $U$ with support the zero locus of
$s_1 \cdots s_c$ is empty or a strict normal crossings divisor."

The root of the unit $u$ is one more factor of the product here; it is a unit, so that the zero
locus is that of the print. -/
@[paper Lan26m "lem:vanishing-kummer" "(1, strict normal crossings)"]
theorem hasStrictNormalCrossingsSupport_zeroLocus_root [Fintype ι] [NeZero w] [IsRegularRing B]
    (ha : ∀ (p : Ideal B) [p.IsPrime], IsPartOfRegularParametersAt a p) (hw : IsUnit (w : B)) :
    HasStrictNormalCrossingsSupport (Y := Spec (.of (KummerAlgebra a w)))
      ⟨PrimeSpectrum.zeroLocus {∏ i, KummerAlgebra.root a w i},
        PrimeSpectrum.isClosed_zeroLocus _⟩ := by
  have := KummerAlgebra.isRegularRing a w ha hw
  refine hasStrictNormalCrossingsSupport_zeroLocus (R := .of (KummerAlgebra a w))
    (s := KummerAlgebra.root a w) (KummerAlgebra.isPartOfRegularParametersAt_root a w ha hw)
    fun y ↦ ?_
  have : y.asIdeal.IsPrime := y.isPrime
  exact Set.singleton_subset_iff.trans (Ideal.IsPrime.prod_mem_iff.trans (by simp))

variable [Finite ι] [NeZero w]

/-- A Kummer cover is finite. -/
instance isFinite_kummerCover : IsFinite (kummerCover a w) :=
  (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 (KummerAlgebra.free_and_finite a w).2)

/-- A Kummer cover is flat. -/
instance flat_kummerCover : Flat (kummerCover a w) :=
  have := (KummerAlgebra.free_and_finite a w).1
  (Flat.SpecMap_iff).2 (RingHom.flat_algebraMap_iff.2 inferInstance)

/-- **Lemma 9.20 (3)** (`lem:vanishing-kummer`), images of prime divisors.

Source statement: "Let $P^\prime$ be a prime divisor of $U$.  Then its image $P$ is a prime divisor
of $Y_1$."

A finite morphism is closed, so the image is the closure of the image of the generic point; the
statement is that this image has codimension one, and more generally that every point has the
codimension of its image. -/
@[paper Lan26m "lem:vanishing-kummer" "(3, images of prime divisors)"]
theorem coheight_kummerCover (x : Spec (.of (KummerAlgebra a w))) :
    coheight (kummerCover a w x) = coheight x :=
  le_antisymm (coheight_apply_le_of_generalizingMap _ (Flat.generalizingMap _) x)
    (coheight_le_coheight_apply_of_strictMono _ (strictMono_of_isFinite _) x)

variable [IsRegularRing B] (ha : ∀ (p : Ideal B) [p.IsPrime], IsPartOfRegularParametersAt a p)
  (hw : IsUnit (w : B))

include ha hw

/-- The ramification index of a Kummer cover at a prime divisor, from the image of the maximal
ideal. -/
private theorem ramificationIndex_eq {x : Spec (.of (KummerAlgebra a w))} (hx : coheight x = 1)
    {n : ℕ} (h : (maximalIdeal _).map ((kummerCover a w).stalkMap x).hom = maximalIdeal _ ^ n) :
    (kummerCover a w).ramificationIndex x = n := by
  let : Algebra ((Spec (.of B)).presheaf.stalk (kummerCover a w x))
      ((Spec (.of (KummerAlgebra a w))).presheaf.stalk x) :=
    ((kummerCover a w).stalkMap x).hom.toAlgebra
  have : IsRegularRing (CommRingCat.of (KummerAlgebra a w)) := KummerAlgebra.isRegularRing a w ha hw
  have := isRegularLocalRing_stalk_spec_of_isRegularRing x
  have := IsRegularLocalRing.isDomain ((Spec (.of (KummerAlgebra a w))).presheaf.stalk x)
  refine ramificationIdx_eq_of_map_eq_pow (fun h0 ↦ ?_) h
  have h1 := ringKrullDim_eq_zero_of_isField (isField_iff_maximalIdeal_eq.2 h0)
  rw [ringKrullDim_stalk_eq_coheight, hx] at h1
  exact absurd h1 (by simp)

omit [Finite ι] [NeZero w] [IsRegularRing B] ha hw in
/-- The homomorphism of local rings maps the germ of `b` to that of its image. -/
private theorem stalkMap_specGermRingHom (x : Spec (.of (KummerAlgebra a w))) (b : B) :
    ((kummerCover a w).stalkMap x).hom (specGermRingHom (.of B) (kummerCover a w x) b) =
      specGermRingHom _ x (algebraMap B (KummerAlgebra a w) b) :=
  congrArg (· b) (specGermRingHom_stalkMap (CommRingCat.ofHom (algebraMap B (KummerAlgebra a w))) x)

/-- **Lemma 9.20 (3)** (`lem:vanishing-kummer`), the ramification index over the zero loci.

Source statement: "If $P$ is contained in the zero locus of some $z_j$, then the ramification index
of $U \to Y_1$ at $P^\prime$ is $w$." -/
@[paper Lan26m "lem:vanishing-kummer" "(3, ramified)"]
theorem ramificationIndex_kummerCover_of_mem {x : Spec (.of (KummerAlgebra a w))}
    (hx : coheight x = 1) {i : ι} (hi : a i ∈ (kummerCover a w x).asIdeal) :
    (kummerCover a w).ramificationIndex x = w := by
  have : IsRegularRing (CommRingCat.of B) := ‹IsRegularRing B›
  have : IsRegularRing (CommRingCat.of (KummerAlgebra a w)) := KummerAlgebra.isRegularRing a w ha hw
  have : x.asIdeal.IsPrime := x.isPrime
  refine ramificationIndex_eq a w ha hw hx ?_
  rw [maximalIdeal_stalk_eq_span_singleton (R := .of B) ha
      ((coheight_kummerCover a w x).trans hx) hi,
    maximalIdeal_stalk_eq_span_singleton (R := .of (KummerAlgebra a w))
      (KummerAlgebra.isPartOfRegularParametersAt_root a w ha hw) hx
      ((KummerAlgebra.root_mem_iff a w x.asIdeal i).2 hi), Ideal.map_span, Set.image_singleton,
    stalkMap_specGermRingHom, Ideal.span_singleton_pow, ← map_pow, KummerAlgebra.root_pow]

/-- **Lemma 9.20 (3)** (`lem:vanishing-kummer`), the ramification index elsewhere.

Source statement: "Otherwise, it is $1$." -/
@[paper Lan26m "lem:vanishing-kummer" "(3, unramified)"]
theorem ramificationIndex_kummerCover_of_notMem {x : Spec (.of (KummerAlgebra a w))}
    (hx : coheight x = 1) (hi : ∀ i, a i ∉ (kummerCover a w x).asIdeal) :
    (kummerCover a w).ramificationIndex x = 1 := by
  have : x.asIdeal.IsPrime := x.isPrime
  refine ramificationIndex_eq a w ha hw hx ?_
  let := (specGermRingHom _ x).toAlgebra
  have := isLocalization_atPrime_specGermRingHom _ x
  let φ := IsLocalization.algEquiv x.asIdeal.primeCompl (Localization.AtPrime x.asIdeal)
    ((Spec (.of (KummerAlgebra a w))).presheaf.stalk x)
  have h := congrArg (Ideal.map φ.toRingEquiv.toRingHom)
    (KummerAlgebra.map_under_eq_maximalIdeal_of_forall_notMem a w hw x.asIdeal hi)
  rw [Ideal.map_map] at h
  rw [pow_one, ← map_specGermRingHom_asIdeal, Ideal.map_map]
  refine Eq.trans (congrArg (Ideal.map · _) (RingHom.ext fun b ↦ ?_))
    (h.trans (IsLocalRing.map_ringEquiv_maximalIdeal φ.toRingEquiv))
  exact (stalkMap_specGermRingHom a w x b).trans (φ.commutes _).symm

end AlgebraicGeometry

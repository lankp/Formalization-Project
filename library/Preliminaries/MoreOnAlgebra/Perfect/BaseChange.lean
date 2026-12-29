/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.RingTheory.TensorProduct.Finite
public import Preliminaries.MoreOnAlgebra.Perfect.Basic
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars

@[expose] public section

/-!
# Perfect complexes under change of rings

Let `f : A → B` be a homomorphism of commutative rings. This module records the two change-of-ring
permanence properties of perfect complexes: restriction of scalars along `f` preserves perfectness
as soon as `B` is itself perfect as an `A`-module, and derived extension of scalars along `f`
always preserves perfectness.

## Main results

* `DCAG.Perfect.isPerfect_derivedExtensionScalars`: the derived base change `K ⊗_A^L B` of a
  perfect object of `D(A)` is a perfect object of `D(B)` ([stacks 066W]).
* `DCAG.Perfect.isPerfect_derivedExtensionScalars_of_comparison`: its general form, for any
  functor equipped with a comparison to termwise extension of scalars that is invertible on
  bounded-above complexes of projectives.

## Implementation notes

Both proofs work with an explicit bounded finite-projective representative, which is exactly what
`DCAG.Perfect.IsPerfect` provides.

For [stacks 066V] this avoids the Tor-amplitude route of the source: rather than combining
pseudo-coherence over `A` with a bound on the Tor amplitude of `B` over `A`, the argument observes
that a finite projective `B`-module is a direct summand of `Bⁿ`, hence -- by the summand statement
[stacks 066S] and the closure of perfect objects under finite direct sums, both applied in `D(A)`
-- is perfect as an `A`-module; a bounded complex of perfect `A`-modules is then perfect by
[stacks 066T]. Restriction of scalars is exact, so it induces a functor on derived categories and
the representative may be transported along it. The consequence is that this module needs no
derived tensor product and no Tor-amplitude comparison at all.

Derived extension of scalars, by contrast, cannot be described without naming the functor
computing it, since termwise extension of scalars is only right exact. [stacks 066W] is therefore
stated for the canonical total derived extension of scalars
`CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars` of [stacks 064H]. The proof
uses only one property of that functor, namely that its comparison to termwise extension of
scalars is invertible on bounded-above complexes of projectives, so it is factored through a
general form quantifying over any functor with such a comparison.

The `A`-module carrier universe is the universe of `B` in [stacks 066V], which is what lets the
statement speak about `B` itself rather than a universe lift of it; the ring universes stay
independent. For [stacks 066W] the carrier universe is `max v uA uB`, as extension of scalars
enlarges a carrier by the universe of the target ring.

## References

* [Stacks Project, Tag 066V](https://stacks.math.columbia.edu/tag/066V)
* [Stacks Project, Tag 066W](https://stacks.math.columbia.edu/tag/066W)
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe uA uB u v

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.Perfect

/-! ### Generalities on perfect objects

Three facts about `IsPerfect` used by both change-of-ring statements. They are consequences of
[stacks 066R] and are kept private, being auxiliary to the two results of this module.
-/

section Generalities

variable {R : Type u} [CommRing R]

/-- A functor preserving zero morphisms keeps a complex bounded between degrees `a` and `b`
bounded between the same degrees. -/
private lemma isStrictlyGE_and_isStrictlyLE_map {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (P : CochainComplex C ℤ) (a b : ℤ) [P.IsStrictlyGE a] [P.IsStrictlyLE b] :
    CochainComplex.IsStrictlyGE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) a ∧
      CochainComplex.IsStrictlyLE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) b :=
  ⟨(CochainComplex.isStrictlyGE_iff _ _).2 fun i hi =>
      F.map_isZero (P.isZero_of_isStrictlyGE a i hi),
    (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi =>
      F.map_isZero (P.isZero_of_isStrictlyLE b i hi)⟩

end Generalities

/-! ### Derived extension of scalars -/

section ExtendScalars

variable {A : Type uA} {B : Type uB} [CommRing A] [CommRing B] (f : A →+* B)
  [(ModuleCat.extendScalars.{uA, uB, max v uA uB} f).Additive]

/-- The general form of [stacks 066W]: let `f : A → B` be a homomorphism of commutative rings, let
`F` be a total left derived functor of termwise extension of scalars along `f` -- that is, a
functor `F : D(A) ⥤ D(B)` together with a comparison `c : Q ⋙ F ⟶ (B ⊗_A -) ⋙ Q` which is
invertible on bounded-above complexes of projectives -- and let `K` be a perfect object of `D(A)`.
Then `F.obj K = K ⊗_A^L B` is a perfect object of `D(B)`.

Only invertibility of the comparison on bounded-above complexes of projectives enters the proof,
so this applies to any construction of `- ⊗_A^L B`. The canonical case, which is the statement of
the source, is `DCAG.Perfect.isPerfect_derivedExtensionScalars`. -/
theorem isPerfect_derivedExtensionScalars_of_comparison
    (F : DerivedCategory (ModuleCat.{max v uA uB} A) ⥤
      DerivedCategory (ModuleCat.{max v uA uB} B))
    (c : DerivedCategory.Q ⋙ F ⟶
      (ModuleCat.extendScalars.{uA, uB, max v uA uB} f).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (hc : ∀ (P : CochainComplex (ModuleCat.{max v uA uB} A) ℤ) (n : ℤ), P.IsStrictlyLE n →
      (∀ i : ℤ, Projective (P.X i)) → IsIso (c.app P))
    (K : DerivedCategory (ModuleCat.{max v uA uB} A)) (hK : IsPerfect K) :
    IsPerfect (F.obj K) := by
  obtain ⟨P, a, b, hPa, hPb, hfin, hproj, ⟨e⟩⟩ := hK
  have := hPa
  have := hPb
  have := hfin
  have := hproj
  let : Algebra A B := f.toAlgebra
  have hcP : IsIso (c.app P) := hc P b hPb fun i => inferInstance
  obtain ⟨hGE, hLE⟩ := isStrictlyGE_and_isStrictlyLE_map
    (ModuleCat.extendScalars.{uA, uB, max v uA uB} f) P a b
  refine ⟨((ModuleCat.extendScalars.{uA, uB, max v uA uB} f).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj P, a, b, hGE, hLE, ?_, ?_, ⟨F.mapIso e ≪≫ asIso (c.app P)⟩⟩
  · intro i
    change Module.Finite B (TensorProduct A B (P.X i))
    infer_instance
  · intro i
    change Module.Projective B (TensorProduct A B (P.X i))
    infer_instance

end ExtendScalars

section CanonicalExtendScalars

variable {A : Type uA} {B : Type uB} [CommRing A] [CommRing B]

/-- **Stacks 066W.** Let `f : A → B` be a homomorphism of commutative rings and let `K` be a
perfect object of `D(A)`. Then the derived base change `K ⊗_A^L B` is a perfect object of
`D(B)`. -/
@[stacks 066W]
theorem isPerfect_derivedExtensionScalars (f : A →+* B)
    (K : DerivedCategory (ModuleCat.{max v uA uB} A)) (hK : IsPerfect K) :
    IsPerfect ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{uA, uB, v}
      f).functor.obj K) := by
  let : (ModuleCat.extendScalars.{uA, uB, max v uA uB} f).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{max uA v, uA, uB} f).isLeftAdjoint
  let : (ModuleCat.extendScalars.{uA, uB, max v uA uB} f).Additive :=
    CategoryTheory.rightExactFunctor_le_additiveFunctor _ _ _
      (by change PreservesFiniteColimits _; infer_instance)
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{uA, uB, v} f
  exact isPerfect_derivedExtensionScalars_of_comparison.{uA, uB, v} f D.functor D.comparison
    (fun P n hP hproj => by
      have := hP
      have := hproj
      exact D.comparison_isIso_of_projective P n) K hK

end CanonicalExtendScalars

end DCAG.Perfect

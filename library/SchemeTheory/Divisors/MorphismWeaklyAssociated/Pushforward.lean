/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/MorphismWeaklyAssociated/Pushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.AssociatedPoints
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.Divisors.Flatness.WeaklyAssociated
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.SliceRestriction
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.PresentationDescent
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.BasicOpenLocalization
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.Pushforward
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Basic
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Functoriality

/-!
# Associated and weakly associated points of a direct image

Let `f : X ⟶ S` be a morphism of schemes and let `F` be a quasi-coherent `𝒪_X`-module. This
file compares the associated and the weakly associated points of the direct image `f_* F` with
those of `F`.

For an affine morphism the weakly associated points of `f_* F` are always *contained* in the
image of the weakly associated points of `F`: the comparison is affine-local, where it is the
statement that a weakly associated prime of a module over a ring extension contracts to a
weakly associated prime of the base.

Two cases give an equality. If the source is locally Noetherian then associated and weakly
associated points agree on both sides, and the image of `Ass(F)` is exactly `Ass(f_* F)`; the
nontrivial inclusion comes from the affine-local comparison of associated points with
associated primes of the modules of sections. If instead `f` is finite then no Noetherian
hypothesis is needed, because over a finite ring extension the weakly associated primes of the
base are precisely the contractions of the weakly associated primes upstairs.

## Main results

* `AlgebraicGeometry.weaklyAssociatedPoints_pushforward_eq_image_of_isFinite`: for a finite
  morphism, `WeakAss(f_* F) = f(WeakAss(F))`, with no Noetherian hypothesis.

## Implementation notes

The direct image is Mathlib's `AlgebraicGeometry.Scheme.Modules.pushforward`, and the image on
points is the set-theoretic image of the underlying continuous map of the scheme morphism. The
affine-local comparisons are taken on a preimage `f ⁻¹ᵁ U` of an affine open `U` of `S`, which
is affine because `f` is affine; the algebra structure of `Γ(X, f ⁻¹ᵁ U)` over `Γ(S, U)` is the
one induced by `f.app U`.

## References

* [Stacks Project, Tag 05EX](https://stacks.math.columbia.edu/tag/05EX)
* [Stacks Project, Tag 05EY](https://stacks.math.columbia.edu/tag/05EY)
* [Stacks Project, Tag 05EZ](https://stacks.math.columbia.edu/tag/05EZ)
-/

@[expose] public section

universe u

namespace AlgebraicGeometry

/-- Contracting a prime of the sections over `f ⁻¹ᵁ U` along `f.app U` gives the prime of the
image point. -/
private theorem comap_app_primeIdealOf
    {X S : Scheme.{u}} (f : X ⟶ S) [IsAffineHom f] {U : S.Opens} (hU : IsAffineOpen U)
    {x : X} (hx : x ∈ f ⁻¹ᵁ U) :
    Ideal.comap (f.app U).hom ((hU.preimage f).primeIdealOf ⟨x, hx⟩).asIdeal =
      (hU.primeIdealOf ⟨f x, hx⟩).asIdeal := by
  have hc := congrArg PrimeSpectrum.asIdeal
    (IsAffineOpen.comap_primeIdealOf_appLE U hU _ (hU.preimage f) le_rfl hx)
  change Ideal.comap _ _ = _ at hc
  simpa only [Scheme.Hom.app_eq_appLE] using hc

/-- A weakly associated prime of the sections of `F` over the preimage of an affine open `U`
which contracts to the prime of `s ∈ U` exhibits `s` as the image of a weakly associated point
of `F`. -/
private theorem mem_image_weaklyAssociatedPoints_of_comap_eq
    {X S : Scheme.{u}} (f : X ⟶ S) [IsAffineHom f] (F : X.Modules) [F.IsQuasicoherent]
    {U : S.Opens} (hU : IsAffineOpen U) {s : S} (hsU : s ∈ U) {q : Ideal Γ(X, f ⁻¹ᵁ U)}
    (hq : IsWeaklyAssociatedPrime Γ(X, f ⁻¹ᵁ U) Γ(F, f ⁻¹ᵁ U) q)
    (hqs : Ideal.comap (f.app U).hom q = (hU.primeIdealOf ⟨s, hsU⟩).asIdeal) :
    s ∈ f '' DCAG.Divisors.weaklyAssociatedPoints F := by
  have hV : IsAffineOpen (f ⁻¹ᵁ U) := hU.preimage f
  let q' : Spec Γ(X, f ⁻¹ᵁ U) := ⟨q, hq.isPrime⟩
  let x : X := hV.fromSpec q'
  have hxV : x ∈ f ⁻¹ᵁ U := by
    have hx : hV.fromSpec q' ∈ Set.range hV.fromSpec := Set.mem_range_self q'
    rwa [hV.range_fromSpec] at hx
  have hqx : hV.primeIdealOf ⟨x, hxV⟩ = q' :=
    hV.fromSpec.isOpenEmbedding.injective (by rw [hV.fromSpec_primeIdealOf])
  refine ⟨x, ?_, ?_⟩
  · rwa [DCAG.Divisors.mem_weaklyAssociatedPoints_iff,
      ← isWeaklyAssociatedPrime_iff_isWeaklyAssociatedPoint F _ hV x hxV, hqx]
  · have hc := comap_app_primeIdealOf f hU hxV
    rw [hqx] at hc
    have he : hU.primeIdealOf ⟨f x, hxV⟩ = hU.primeIdealOf ⟨s, hsU⟩ :=
      PrimeSpectrum.ext (hc.symm.trans hqs)
    exact congrArg Subtype.val
      ((CategoryTheory.ConcreteCategory.bijective_of_isIso hU.isoSpec.hom.base).injective he)

/-- **Stacks Project, Tag 05EZ.** For a finite morphism, the weakly associated points of the
pushforward of a quasi-coherent module are the images of its weakly associated points. -/
@[stacks 05EZ]
theorem weaklyAssociatedPoints_pushforward_eq_image_of_isFinite
    {X S : Scheme.{u}} (f : X ⟶ S) [IsFinite f]
    (F : X.Modules) [F.IsQuasicoherent] :
    DCAG.Divisors.weaklyAssociatedPoints ((Scheme.Modules.pushforward f).obj F) =
      f '' DCAG.Divisors.weaklyAssociatedPoints F := by
  ext s
  obtain ⟨U, hU, hsU, -⟩ := exists_isAffineOpen_mem_and_subset (x := s) (U := ⊤) trivial
  let V : X.Opens := f ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage f
  let : Algebra Γ(S, U) Γ(X, V) := (f.app U).hom.toAlgebra
  let : Module Γ(X, V) Γ((Scheme.Modules.pushforward f).obj F, U) := by
    change Module Γ(X, V) Γ(F, V)
    infer_instance
  let : IsScalarTower Γ(S, U) Γ(X, V)
      Γ((Scheme.Modules.pushforward f).obj F, U) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have hfin : Module.Finite Γ(S, U) Γ(X, V) := f.finite_app U hU
  rw [DCAG.Divisors.mem_weaklyAssociatedPoints_iff,
    ← isWeaklyAssociatedPrime_iff_isWeaklyAssociatedPoint
      ((Scheme.Modules.pushforward f).obj F) U hU s hsU,
    mem_weakAss_iff_exists_comap_of_finite
      (M := Γ((Scheme.Modules.pushforward f).obj F, U)) hfin]
  refine ⟨fun ⟨q, hq, hqs⟩ ↦ mem_image_weaklyAssociatedPoints_of_comap_eq f F hU hsU hq hqs, ?_⟩
  rintro ⟨x, hx, rfl⟩
  have hxV : x ∈ V := hsU
  refine ⟨(hV.primeIdealOf ⟨x, hxV⟩).asIdeal,
    (isWeaklyAssociatedPrime_iff_isWeaklyAssociatedPoint F V hV x hxV).2 hx, ?_⟩
  simpa only [RingHom.algebraMap_toAlgebra] using comap_app_primeIdealOf f hU hxV

end AlgebraicGeometry

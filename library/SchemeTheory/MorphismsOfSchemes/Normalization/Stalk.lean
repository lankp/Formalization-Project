/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Normalization/Stalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Localization.Algebra
public import SchemeTheory.MorphismsOfSchemes.Normalization.Affine
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.CategoryTheory.Presentable.Directed
public import Mathlib.FieldTheory.CardinalEmb
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.RingTheory.Adjoin.Field
public import Mathlib.RingTheory.Etale.QuasiFinite
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TFAE
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LocalRing.ResidueField.Instances
public import Mathlib.RingTheory.Polynomial.Subring
public import Preliminaries.CommutativeAlgebra.Henselian.QuasiFinite
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Descent
public import Preliminaries.CommutativeAlgebra.MinimalPrimes.Reduced
public import SchemeTheory.MorphismsOfSchemes.Normalization.TotalFractionRing
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.RingTheory.SurjectiveOnStalks
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Stalk of the normalization

Let `X` be a scheme such that every quasi-compact open has finitely many irreducible
components, and let `Xⁿ ⟶ X` be its normalization. At a point `x`, the stalk of the
pushforward of `𝒪_{Xⁿ}` is canonically the integral closure of `𝒪_{X,x}` both in the total
ring of fractions of its reduction and in the product of the residue fields of its minimal
primes. The set of those minimal primes is finite.

## Main definitions

* `DCAG.NormalizationStalkAmbient.reductionFractionRingHom` and
  `minimalPrimes.residueFieldProductHom` are the canonical maps from a ring into the two ambient
  algebras: the total ring of fractions of its reduction, and the product of the residue fields
  of its minimal primes.
* `AlgebraicGeometry.Scheme.normalizationPushforwardStalk` is the stalk at `x` of the
  pushforward of the structure sheaf of the normalization.

## Main results

The remaining results live in the `AlgebraicGeometry.Scheme` namespace.

* `pushforwardStalk_isLocalization`: for an affine open `U` containing `x` and a quasi-compact
  quasi-separated `f : Y ⟶ X`, the stalk at `x` of `f _* 𝒪_Y` is the localization of
  `Γ(Y, f ⁻¹ᵁ U)` at the image of the prime of `x`.

## Implementation notes

The reduction of a ring `A` is represented by `A ⧸ nilradical A`, and the residue field at a
prime `p` by `Ideal.ResidueField p`. The algebra structure on the pushforward stalk is induced
by the stalk of the structure-sheaf map of the normalization morphism. Thus both displayed
equivalences are equivalences over `𝒪_{X,x}` and in particular record the canonical
compatibility with the local-ring maps. The subalgebra form of the integral closure is
Mathlib's `integralClosure`.

## References

* [Stacks Project, Tag 0C3B](https://stacks.math.columbia.edu/tag/0C3B)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry.Scheme

/-- The stalk at `x` of the pushforward `f _* 𝒪_Y` along a quasi-compact quasi-separated
morphism is the localization of `Γ(Y, f ⁻¹ᵁ U)`, for an affine open `U` containing `x`, at the
image of the complement of the prime corresponding to `x`. -/
public lemma pushforwardStalk_isLocalization {Y X : Scheme.{u}} (f : Y ⟶ X)
    [QuasiCompact f] [QuasiSeparated f] (U : X.Opens) (hU : IsAffineOpen U)
    (x : X) (hx : x ∈ U) :
    let F := f.base _* Y.presheaf
    letI : Algebra Γ(Y, f ⁻¹ᵁ U) (F.stalk x) := (F.germ U x hx).hom.toAlgebra
    IsLocalization (((hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl).map (f.app U).hom)
      (F.stalk x) := by
  let F := f.base _* Y.presheaf
  let S := Γ(Y, f ⁻¹ᵁ U)
  let p := hU.primeIdealOf ⟨x, hx⟩
  let : Algebra S (F.stalk x) := (F.germ U x hx).hom.toAlgebra
  have hloc (r : Γ(X, U)) :
      let : Algebra S Γ(Y, f ⁻¹ᵁ X.basicOpen r) :=
        (F.map (homOfLE (X.basicOpen_le r)).op).hom.toAlgebra
      IsLocalization.Away (f.app U r) Γ(Y, f ⁻¹ᵁ X.basicOpen r) := by
    dsimp +instances [F, S]
    rw! (castMode := .all) [f.preimage_basicOpen r]
    exact isLocalization_basicOpen_of_qcqs (f.isCompact_preimage hU.isCompact)
      (f.isQuasiSeparated_preimage hU.isQuasiSeparated) (f.app U r)
  have hpr (r : Γ(X, U)) (hr : x ∈ X.basicOpen r) : r ∈ p.asIdeal.primeCompl := by
    change p ∈ PrimeSpectrum.basicOpen r
    rw [← hU.fromSpec_preimage_basicOpen r]
    change hU.fromSpec p ∈ X.basicOpen r
    rwa [hU.fromSpec_primeIdealOf]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, r, hr, rfl⟩
    change IsUnit ((F.germ U x hx) (f.app U r))
    change IsUnit ((f.c.app (op U) ≫ F.germ U x hx) r)
    rw [← TopCat.Presheaf.stalkFunctor_map_germ]
    let := X.presheaf.algebra_section_stalk ⟨x, hx⟩
    have := hU.isLocalization_stalk ⟨x, hx⟩
    exact (IsLocalization.map_units (X.presheaf.stalk x) ⟨r, hr⟩).map
      ((TopCat.Presheaf.stalkFunctor CommRingCat x).map f.c).hom
  · intro z
    obtain ⟨V, hxV, s, hs⟩ := F.exists_germ_eq z
    obtain ⟨r, hrV, hr⟩ := hU.exists_basicOpen_le ⟨x, hxV⟩ hx
    let s' : Γ(Y, f ⁻¹ᵁ X.basicOpen r) := F.map (homOfLE hrV).op s
    have hs' : F.germ (X.basicOpen r) x hr s' = z :=
      (F.germ_res_apply (homOfLE hrV) x hr s).trans hs
    let : Algebra S Γ(Y, f ⁻¹ᵁ X.basicOpen r) :=
      (F.map (homOfLE (X.basicOpen_le r)).op).hom.toAlgebra
    have := hloc r
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ := IsLocalization.surj (.powers (f.app U r)) s'
    refine ⟨⟨a, ⟨f.app U r ^ n, ⟨r ^ n, p.asIdeal.primeCompl.pow_mem (hpr r hr) n,
      map_pow _ _ _⟩⟩⟩, ?_⟩
    change z * F.germ U x hx (f.app U r ^ n) = F.germ U x hx a
    rw [← hs', ← F.germ_res_apply (homOfLE (X.basicOpen_le r)) x hr,
      ← F.germ_res_apply (homOfLE (X.basicOpen_le r)) x hr, ← map_mul]
    exact congrArg (F.germ (X.basicOpen r) x hr) ha
  · intro a b hab
    change F.germ U x hx a = F.germ U x hx b at hab
    obtain ⟨V, hxV, i, j, hij⟩ := F.germ_eq x hx hx a b hab
    obtain ⟨r, hrV, hr⟩ := hU.exists_basicOpen_le ⟨x, hxV⟩ hx
    let : Algebra S Γ(Y, f ⁻¹ᵁ X.basicOpen r) :=
      (F.map (homOfLE (X.basicOpen_le r)).op).hom.toAlgebra
    have := hloc r
    have hab' : algebraMap S Γ(Y, f ⁻¹ᵁ X.basicOpen r) a =
        algebraMap S Γ(Y, f ⁻¹ᵁ X.basicOpen r) b := by
      have := congrArg (F.map (homOfLE hrV).op) hij
      change F.map (homOfLE (X.basicOpen_le r)).op a =
        F.map (homOfLE (X.basicOpen_le r)).op b
      simpa only [← CommRingCat.comp_apply, ← Functor.map_comp,
        show i.op ≫ (homOfLE hrV).op = (homOfLE (X.basicOpen_le r)).op from
          Subsingleton.elim _ _,
        show j.op ≫ (homOfLE hrV).op = (homOfLE (X.basicOpen_le r)).op from
          Subsingleton.elim _ _] using this
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalization.exists_of_eq (M := .powers (f.app U r)) hab'
    exact ⟨⟨f.app U r ^ n, ⟨r ^ n, p.asIdeal.primeCompl.pow_mem (hpr r hr) n,
      map_pow _ _ _⟩⟩, hn⟩

end AlgebraicGeometry.Scheme

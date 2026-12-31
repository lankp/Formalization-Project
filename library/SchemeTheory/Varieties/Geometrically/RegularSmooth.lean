/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometrically/RegularSmooth.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import Preliminaries.MoreOnAlgebra.GeometricallyRegular.FormalSmoothness
public import SchemeTheory.Varieties.Geometrically.Regular
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Geometric regularity and smoothness over a field

A scheme locally of finite type over a field is geometrically regular at a point if and only if its
structure morphism is smooth there.

## Main results

* `AlgebraicGeometry.isGeometricallyRegularAt_iff_smoothAt`: the statement above.

## References

* [Stacks Project, Tag 038X](https://stacks.math.columbia.edu/tag/038X)
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry

open scoped TensorProduct

universe u

/-- A Noetherian local algebra over a field is geometrically regular if and only if it is formally
smooth for the topology defined by its maximal ideal. -/
@[ega "0 19.0.2",
  ega "0 19.6.5" "more general",
  ega "0 19.6.6" "more general",
  ega "0 19.6.7",
  ega "0 22.5.8",
  ega "0 22.6.7" "more general",
  ega "IV 7.5.4" "special case"]
private lemma isGeometricallyRegular_iff_formallySmoothNAdic
    (k : Type u) (A : Type u) [Field k] [CommRing A] [Algebra k A]
    [IsNoetherianRing A] [IsLocalRing A] :
    Algebra.IsGeometricallyRegular k A ↔
      RingHom.FormallySmoothNAdic.{u} (algebraMap k A) (IsLocalRing.maximalIdeal A) := by
  let : TopologicalSpace k := ⊥
  have : DiscreteTopology k := ⟨rfl⟩
  let : TopologicalSpace A := (IsLocalRing.maximalIdeal A).adicTopology
  have : IsTopologicalRing A := (IsLocalRing.maximalIdeal A).ringFilterBasis.isTopologicalRing
  have : IsLinearTopology A A := (IsLocalRing.maximalIdeal A).isLinearTopology
  rw [← isFormallySmooth_iff_formallySmoothNAdic (algebraMap k A) (IsLocalRing.maximalIdeal A)
    rfl]
  obtain hk | ⟨p, hp, hkp⟩ := CharP.exists' k
  · have : CharZero k := hk
    rw [← (formalSmoothness_maximalIdeal_characterizations k A).1]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have : IsRegularRing (k ⊗[k] A) := h.isRegularRing_tensorProduct k
      have : IsRegularRing A :=
        IsRegularRing.of_ringEquiv (Algebra.TensorProduct.lid k A).toRingEquiv
      exact IsRegularLocalRing.of_isRegularRing_of_isLocalRing A
    · have : IsRegularLocalRing A := h
      have : IsRegularRing A := ((IsLocalRing.isRegularRing_tfae (R := A)).out 1 3).mp h
      exact isGeometricallyRegular_of_isRegularRing_of_charZero k A
  · have := hp
    have := hkp
    exact ((formalSmoothness_maximalIdeal_characterizations k A).2 p).out 1 2

/-- Let `A` be a `k`-algebra formally smooth for the `I`-adic topology. A homomorphism `a : A → B`
that vanishes on a power of `I` lifts along every surjection `B' → B` with kernel of square zero. -/
private lemma exists_comp_eq_of_formallySmoothNAdic {k A B' B : Type u} [Field k] [CommRing A]
    [CommRing B'] [CommRing B] [Algebra k A] [Algebra k B'] [Algebra k B] {I : Ideal A}
    (h : RingHom.FormallySmoothNAdic.{u} (algebraMap k A) I)
    (φ : B' →ₐ[k] B) (hφ : Function.Surjective φ) (hsq : RingHom.ker φ ^ 2 = ⊥)
    (a : A →ₐ[k] B) (n : ℕ) (hn : I ^ n ≤ RingHom.ker a) :
    ∃ g : A →ₐ[k] B', φ.comp g = a := by
  let e : (B' ⧸ RingHom.ker φ) ≃ₐ[k] B := Ideal.quotientKerAlgEquivOfSurjective hφ
  let ψ : A →ₐ[k] B' ⧸ RingHom.ker φ := e.symm.toAlgHom.comp a
  obtain ⟨g, hg, hgk⟩ := h B' (RingHom.ker φ) hsq (algebraMap k B') ψ ψ.comp_algebraMap
    ⟨n + 1, by lia, fun z hz ↦ by
      have hz : a z = 0 := hn (Ideal.pow_le_pow_right n.le_succ hz)
      simp [ψ, hz]⟩
  refine ⟨⟨g, RingHom.congr_fun hgk⟩, AlgHom.ext fun z ↦ ?_⟩
  exact (congrArg e (RingHom.congr_fun hg z)).trans (e.apply_symm_apply (a z))

/-- A Noetherian local algebra essentially of finite type over a field is formally smooth if it is
so for the topology defined by its maximal ideal. -/
@[ega "0 22.6.7" "(i), b)⇒a), case k = k₀"]
private lemma formallySmooth_of_formallySmoothNAdic_of_essFiniteType
    (k : Type u) (A : Type u) [Field k] [CommRing A] [Algebra k A]
    [IsNoetherianRing A] [IsLocalRing A] [Algebra.EssFiniteType k A]
    (h : RingHom.FormallySmoothNAdic.{u} (algebraMap k A)
      (IsLocalRing.maximalIdeal A)) : Algebra.FormallySmooth k A := by
  apply InfinitesimalLifting.formallySmooth_of_algLifts_essFiniteType k A
  intro B' B _ _ _ _ _ _ _ _ φ hφ hsq _ a ha
  have : IsLocalHom a.toRingHom := ha.isLocalHom
  obtain ⟨n, hn⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal B).mp inferInstance
  refine exists_comp_eq_of_formallySmoothNAdic h φ hφ hsq a n fun z hz ↦ ?_
  have hzmap := Ideal.mem_map_of_mem a.toRingHom hz
  rw [Ideal.map_pow] at hzmap
  have hz' := pow_le_pow_left' (IsLocalRing.map_maximalIdeal_le a.toRingHom) n hzmap
  rwa [hn] at hz'

/-- A formally smooth algebra is formally smooth for the topology defined by any ideal. -/
private lemma formallySmoothNAdic_of_formallySmooth
    (k : Type u) (A : Type u) [Field k] [CommRing A] [Algebra k A]
    (h : Algebra.FormallySmooth k A) (I : Ideal A) :
    RingHom.FormallySmoothNAdic.{u} (algebraMap k A) I := by
  intro B _ J hJ f ψ hcomm _
  let : Algebra k B := f.toAlgebra
  let ψₐ : A →ₐ[k] B ⧸ J := ⟨ψ, RingHom.congr_fun hcomm⟩
  obtain ⟨g, hg⟩ := h.exists_lift J ⟨2, hJ⟩ ψₐ
  exact ⟨g.toRingHom, congrArg AlgHom.toRingHom hg, g.comp_algebraMap⟩

/-- A scheme locally of finite type over a field is geometrically regular at a point if and only if
its structure morphism is smooth there. -/
@[stacks 038X,
  ega "IV 17.5.2" "base a field, pointwise",
  ega "IV 17.5.5" "base = Spec k",
  ega "IV 17.15.2" "more general", sga "1 II 5.4" "more general"]
lemma isGeometricallyRegularAt_iff_smoothAt
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (x : X) :
    IsGeometricallyRegularAt f x ↔ InfinitesimalLifting.SmoothAt f x := by
  let R := (Spec (.of k)).presheaf.stalk (f.base x)
  let A := X.presheaf.stalk x
  let : Algebra k R := StructureSheaf.stalkAlgebra k (f.base x)
  let : Algebra R A := (f.stalkMap x).hom.toAlgebra
  let : Algebra k A := ((f.stalkMap x).hom.comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq' rfl
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hgeo := (geometricallyRegularAt_tfae k X f x).out 1 3
  have : (f.base x).asIdeal.IsPrime := (f.base x).isPrime
  have : IsLocalization.AtPrime R (f.base x).asIdeal :=
    StructureSheaf.IsLocalization.to_stalk k (f.base x)
  have : Algebra.FormallyEtale k R :=
    Algebra.FormallyEtale.of_isLocalization (f.base x).asIdeal.primeCompl
  have : Algebra.EssFiniteType R A := LocallyOfFiniteType.stalkMap f x
  have : Algebra.EssFiniteType k R :=
    Algebra.EssFiniteType.of_isLocalization (R := k) (S := R) (f.base x).asIdeal.primeCompl
  have : Algebra.EssFiniteType k A := Algebra.EssFiniteType.comp k R A
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact InfinitesimalLifting.formallySmooth_stalkMap_smoothAt f x
      (Algebra.FormallySmooth.iff_restrictScalars.mp
        (formallySmooth_of_formallySmoothNAdic_of_essFiniteType k A
          ((isGeometricallyRegular_iff_formallySmoothNAdic k A).mp (hgeo.mp h))))
  · exact hgeo.mpr ((isGeometricallyRegular_iff_formallySmoothNAdic k A).mpr
      (formallySmoothNAdic_of_formallySmooth k A
        (Algebra.FormallySmooth.iff_restrictScalars.mpr
          (InfinitesimalLifting.SmoothAt.formallySmooth_stalkMap f x h)) _))

end AlgebraicGeometry

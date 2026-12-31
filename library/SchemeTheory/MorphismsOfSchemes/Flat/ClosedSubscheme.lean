/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Flat/ClosedSubscheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Std.Tactic.BVDecide.Normalize.Prop
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Preliminaries.CommutativeAlgebra.Ideal.Pure
public import Preliminaries.Tags.StacksAttribute

/-!
# Flat closed subschemes

The underlying closed subset gives a bijection from the closed subschemes of a scheme `X` with flat
inclusion to the closed subsets of `X` stable under generalization. A morphism to `X` whose image
lies in such a closed subscheme factors uniquely through it.

## Main results

* `AlgebraicGeometry.support_bijOn_flat_closedImmersions`: the bijection.
* `AlgebraicGeometry.existsUnique_lift_of_flat_closedImmersion`: the factorization.

## References

* [Stacks Project, Tag 04PW](https://stacks.math.columbia.edu/tag/04PW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The image of a pure ideal in a localization of the ring is pure. -/
private theorem pure_map_of_isLocalization {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (M : Submonoid R) [IsLocalization M S] (I : Ideal R) [I.Pure] :
    (I.map (algebraMap R S)).Pure := by
  apply ((Ideal.pure_tfae (I.map (algebraMap R S))).out 5 1).mp
  intro z hz
  obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq M z
  obtain ⟨t, htM, htr⟩ :=
    (IsLocalization.mk'_mem_map_algebraMap_iff M S I r s).mp hz
  obtain ⟨y, hy, hry⟩ := Ideal.exists_eq_mul_of_pure (I := I) htr
  have htunit : IsUnit (algebraMap R S t) := IsLocalization.map_units S ⟨t, htM⟩
  have hry' : algebraMap R S r = algebraMap R S r * algebraMap R S y := by
    apply (IsUnit.mul_right_inj htunit).mp
    simpa [map_mul, mul_assoc, mul_left_comm, mul_comm] using
      congrArg (algebraMap R S) hry
  refine ⟨algebraMap R S y, Ideal.mem_map_of_mem _ hy, ?_⟩
  apply (IsUnit.mul_right_inj (IsLocalization.map_units S s)).mp
  calc
    algebraMap R S s * IsLocalization.mk' S r s = algebraMap R S r :=
      IsLocalization.mk'_spec' S r s
    _ = algebraMap R S r * algebraMap R S y := hry'
    _ = algebraMap R S s * (IsLocalization.mk' S r s * algebraMap R S y) := by
      rw [← IsLocalization.mk'_spec' S r s]
      ring

/-- A pure ideal of the sections over an affine open whose vanishing locus is the preimage of a
given generalization-stable closed subset. -/
private noncomputable def affinePureIdeal {X : Scheme.{u}} (Z : Closeds X)
    (hgen : StableUnderGeneralization (Z : Set X)) (U : X.affineOpens) :
    Ideal Γ(X, U) :=
  Classical.choose <|
    exists_pure_zeroLocus_eq
      (U.2.fromSpec ⁻¹' (Z : Set X))
      (Z.isClosed.preimage U.2.fromSpec.continuous)
      (hgen.preimage U.2.fromSpec.continuous)

/-- The ideal `affinePureIdeal Z hgen U` is pure, and its vanishing locus is the preimage of `Z`. -/
private lemma affinePureIdeal_spec {X : Scheme.{u}} (Z : Closeds X)
    (hgen : StableUnderGeneralization (Z : Set X)) (U : X.affineOpens) :
    (affinePureIdeal Z hgen U).Pure ∧
      PrimeSpectrum.zeroLocus (affinePureIdeal Z hgen U : Set Γ(X, U)) =
        U.2.fromSpec ⁻¹' (Z : Set X) :=
  Classical.choose_spec <|
    exists_pure_zeroLocus_eq _ (Z.isClosed.preimage U.2.fromSpec.continuous)
      (hgen.preimage U.2.fromSpec.continuous)

/-- The pure ideals of a closed subset stable under generalization are compatible with restriction
to a basic open. -/
private lemma affinePureIdeal_map {X : Scheme.{u}} (Z : Closeds X)
    (hgen : StableUnderGeneralization (Z : Set X)) (U : X.affineOpens) (f : Γ(X, U)) :
    (affinePureIdeal Z hgen U).map
        (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom =
      affinePureIdeal Z hgen (X.affineBasicOpen f) := by
  let V := X.affineBasicOpen f
  let F : Γ(X, U) ⟶ Γ(X, V) := X.presheaf.map (homOfLE (X.basicOpen_le f)).op
  let : Algebra Γ(X, U) Γ(X, X.basicOpen f) := F.hom.toAlgebra
  let : IsLocalization (Submonoid.powers f) Γ(X, X.basicOpen f) :=
    U.2.isLocalization_basicOpen f
  have : (affinePureIdeal Z hgen U).Pure := (affinePureIdeal_spec Z hgen U).1
  have hPureMap : ((affinePureIdeal Z hgen U).map F.hom).Pure :=
    pure_map_of_isLocalization (R := Γ(X, U)) (S := Γ(X, X.basicOpen f))
      (Submonoid.powers f) (affinePureIdeal Z hgen U)
  have hzeroEq : PrimeSpectrum.zeroLocus
      (((affinePureIdeal Z hgen U).map F.hom : Ideal Γ(X, V)) : Set Γ(X, V)) =
      PrimeSpectrum.zeroLocus (affinePureIdeal Z hgen V : Set Γ(X, V)) := by
    refine (PrimeSpectrum.zeroLocus_span _).trans ?_
    rw [← PrimeSpectrum.preimage_comap_zeroLocus, (affinePureIdeal_spec Z hgen U).2,
      (affinePureIdeal_spec Z hgen V).2]
    have hmap : (fun p : PrimeSpectrum Γ(X, V) =>
        U.2.fromSpec (PrimeSpectrum.comap F.hom p)) = fun p => V.2.fromSpec p := by
      funext p
      calc
        U.2.fromSpec (PrimeSpectrum.comap F.hom p) =
            U.2.fromSpec (Spec.map F p) := by rfl
        _ = (Spec.map F ≫ U.2.fromSpec) p := (Scheme.Hom.comp_apply _ _ _).symm
        _ = V.2.fromSpec p := congrArg (fun g : Spec Γ(X, V) ⟶ X => g p)
          (U.2.map_fromSpec V.2 (homOfLE (X.basicOpen_le f)).op)
    ext p
    exact Iff.of_eq (congrArg (fun x : X => x ∈ (Z : Set X)) (congrFun hmap p))
  exact (@Ideal.zeroLocus_inj_of_pure (Γ(X, V)) _
    ((affinePureIdeal Z hgen U).map F.hom)
    (affinePureIdeal Z hgen V) hPureMap (affinePureIdeal_spec Z hgen V).1).mp hzeroEq

/-- A point of `U` lies in `Z` if and only if it lies in the vanishing locus of
`affinePureIdeal Z hgen U`. -/
private lemma affinePureIdeal_mem_support_iff {X : Scheme.{u}} (Z : Closeds X)
    (hgen : StableUnderGeneralization (Z : Set X)) (U : X.affineOpens) (x : X) (hxU : x ∈ U.1) :
    x ∈ (Z : Set X) ↔ x ∈ X.zeroLocus (U := U.1) (affinePureIdeal Z hgen U) := by
  have hzero : X.zeroLocus (U := U.1) (affinePureIdeal Z hgen U) ∩ U.1 =
      (Z : Set X) ∩ U.1 := by
    rw [← U.2.fromSpec_image_zeroLocus, (affinePureIdeal_spec Z hgen U).2]
    simp [Set.image_preimage_eq_inter_range, U.2.range_fromSpec]
  have hmem : x ∈ X.zeroLocus (U := U.1) (affinePureIdeal Z hgen U) ↔ x ∈ (Z : Set X) := by
    have h := congrArg (fun s : Set X => x ∈ s) hzero
    simpa [Set.mem_inter_iff, hxU] using h
  simpa [Scheme.mem_zeroLocus_iff] using hmem.symm

/-- The closed subscheme cut out by a generalization-stable closed subset, with pure ideals over
every affine open. -/
private noncomputable def idealSheafOfClosedGeneralizationStable {X : Scheme.{u}}
    (Z : Closeds X) (hgen : StableUnderGeneralization (Z : Set X)) : X.IdealSheafData :=
  Scheme.IdealSheafData.mkOfMemSupportIff
    (affinePureIdeal Z hgen)
    (affinePureIdeal_map Z hgen)
    (Z : Set X)
    (affinePureIdeal_mem_support_iff Z hgen)

/-- If the inclusion of a closed subscheme is flat, its ideals over affine opens are pure. -/
private lemma pure_ideal_of_flat_subscheme {X : Scheme.{u}} (I : X.IdealSheafData)
    [Flat I.subschemeι] (U : X.affineOpens) : (I.ideal U).Pure := by
  have hflat : (I.subschemeι.app U.1).hom.Flat := by
    simpa only [Scheme.Hom.appLE_eq_app] using
      (Flat.flat_appLE I.subschemeι U.2 (U.2.preimage I.subschemeι) le_rfl)
  rw [I.subschemeι_app U] at hflat
  exact (RingHom.Flat.comp_iff_of_bijective_left
    (ConcreteCategory.bijective_of_isIso (I.subschemeObjIso U).inv)).mp hflat

/-- If the ideals of a closed subscheme over affine opens are pure, its inclusion is flat. -/
private lemma flat_subscheme_of_pure_ideals {X : Scheme.{u}} (I : X.IdealSheafData)
    (hI : ∀ U, (I.ideal U).Pure) : Flat I.subschemeι := by
  rw [flat_iff]
  intro U hU V hV e
  let U₀ : X.affineOpens := ⟨U, hU⟩
  have : IsAffine (U.toScheme) := hU
  let W : I.subscheme.Opens := I.subschemeι ⁻¹ᵁ U
  have hW : IsAffineOpen W := hU.preimage I.subschemeι
  let g : W.toScheme ⟶ U.toScheme := I.subschemeι.resLE U W le_rfl
  have hg : Flat g := by
    have : IsAffine (W.toScheme) := hW
    rw [HasRingHomProperty.iff_of_isAffine (P := @Flat), Scheme.Hom.appTop,
      Scheme.Hom.resLE_app_top, Scheme.Hom.appLE_eq_app, I.subschemeι_app U₀]
    have hquot' : (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U₀))).hom.Flat := hI U₀
    have hiso {A B : CommRingCat.{u}} (e : A ⟶ B) [IsIso e] : e.hom.Flat :=
      RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)
    simpa only [CommRingCat.hom_comp, RingHom.comp_assoc] using
      (((hiso U.topIso.hom).comp hquot').comp (hiso (I.subschemeObjIso U₀).inv)).comp
        (hiso W.topIso.inv)
  have hr : Flat ((𝟙 I.subscheme : I.subscheme ⟶ I.subscheme).resLE W V e) := by
    rw [Scheme.Hom.resLE_id]
    infer_instance
  have hcomp : (𝟙 I.subscheme : I.subscheme ⟶ I.subscheme).resLE W V e ≫ g =
      I.subschemeι.resLE U V e := by
    simp [g]
  have hflat : Flat (I.subschemeι.resLE U V e) := hcomp ▸
    (inferInstance : Flat ((𝟙 I.subscheme : I.subscheme ⟶ I.subscheme).resLE W V e ≫ g))
  have : IsAffine (V.toScheme) := hV
  have htop : (CommRingCat.Hom.hom ((I.subschemeι.resLE U V e).appTop)).Flat :=
    (HasRingHomProperty.iff_of_isAffine (P := @Flat)).mp hflat
  exact (RingHom.Flat.respectsIso.arrow_mk_iso_iff
    (arrowResLEAppIso I.subschemeι U V e)).mp htop

/-- Two closed subschemes with flat closed immersions and the same support are equal. -/
private theorem eq_of_flat_subschemeι_of_support_eq {X : Scheme.{u}} (I J : X.IdealSheafData)
    [Flat I.subschemeι] [Flat J.subschemeι] (hsup : I.support = J.support) : I = J := by
  apply Scheme.IdealSheafData.ext
  funext U
  have hzeroX : X.zeroLocus (U := U.1) (I.ideal U) =
      X.zeroLocus (U := U.1) (J.ideal U) := by
    ext x
    by_cases hx : x ∈ U.1
    · rw [← I.mem_support_iff_of_mem hx, hsup, J.mem_support_iff_of_mem hx]
    · have hK (K : X.IdealSheafData) : x ∈ X.zeroLocus (U := U.1) (K.ideal U) := by
        rw [Scheme.mem_zeroLocus_iff]
        exact fun f _ hbasic => hx (X.basicOpen_le f hbasic)
      exact iff_of_true (hK I) (hK J)
  have hzeroSpec : PrimeSpectrum.zeroLocus (I.ideal U : Set Γ(X, U)) =
      PrimeSpectrum.zeroLocus (J.ideal U : Set Γ(X, U)) := by
    ext p
    rw [← U.2.fromSpec_preimage_zeroLocus, ← U.2.fromSpec_preimage_zeroLocus]
    exact Iff.of_eq (congrArg (fun s : Set X => U.2.fromSpec p ∈ s) hzeroX)
  have := pure_ideal_of_flat_subscheme I U
  have := pure_ideal_of_flat_subscheme J U
  exact (Ideal.zeroLocus_inj_of_pure (I := I.ideal U) (J := J.ideal U)).mp hzeroSpec

/-- **Stacks 04PW.** Taking the support is a bijection from the closed subschemes of a scheme with
flat inclusion to the closed subsets stable under generalization. -/
@[stacks 04PW "bijection"]
public theorem support_bijOn_flat_closedImmersions (X : Scheme.{u}) :
    Set.BijOn (fun I : X.IdealSheafData => I.support)
      {I : X.IdealSheafData | Flat I.subschemeι}
      {Z : Closeds X | StableUnderGeneralization (Z : Set X)} := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro I (hI : Flat I.subschemeι)
    change StableUnderGeneralization (I.support : Set X)
    rw [← I.range_subschemeι]
    exact (Flat.generalizingMap I.subschemeι).stableUnderGeneralization_range
  · intro I (hI : Flat I.subschemeι) J (hJ : Flat J.subschemeι) hsup
    exact eq_of_flat_subschemeι_of_support_eq I J hsup
  · exact fun Z hZ => ⟨idealSheafOfClosedGeneralizationStable Z hZ,
      flat_subscheme_of_pure_ideals _ fun U => (affinePureIdeal_spec Z hZ U).1, rfl⟩

/-- **Stacks 04PW.** A morphism whose image lies in a closed subscheme with flat inclusion factors
uniquely through it. -/
@[stacks 04PW "factorization", ega "I 4.1.8" "special case"]
public theorem existsUnique_lift_of_flat_closedImmersion {X Y : Scheme.{u}}
    (I : X.IdealSheafData) [Flat I.subschemeι] (g : Y ⟶ X)
    (hg : Set.range g ⊆ (I.support : Set X)) :
    ∃! h : Y ⟶ I.subscheme, h ≫ I.subschemeι = g := by
  have : Surjective (pullback.fst g I.subschemeι) := by
    rw [surjective_iff, ← Set.range_eq_univ, Scheme.Pullback.range_fst,
      Set.preimage_eq_univ_iff]
    rintro y ⟨x, rfl⟩
    rw [I.range_subschemeι]
    exact hg ⟨x, rfl⟩
  have : IsIso (pullback.fst g I.subschemeι) := Flat.isIso_of_surjective_of_mono _
  refine ⟨inv (pullback.fst g I.subschemeι) ≫ pullback.snd g I.subschemeι, ?_, ?_⟩
  · simp [← pullback.condition]
  · exact fun h hh => (cancel_mono I.subschemeι).1 (hh.trans (by simp [← pullback.condition]))

end AlgebraicGeometry

end

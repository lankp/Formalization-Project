/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/FiniteOverSmooth/AffineFactorization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Preliminaries.CommutativeAlgebra.FinitePresentation.FiniteTypeDescent
public import Preliminaries.Topology.Separation.IsolatedPoint
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.AffineSpaceSmooth
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.FibreDimensionAffine
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.PurelyTranscendental
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.PurelyTranscendentalPrime
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldSpecMap
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldTrdeg

/-!
# Factoring a morphism of finite type through affine space over the base

Let `f : X ⟶ S` be locally of finite type, let `x` be a point of `X` and let `n` be the local
dimension at `x` of the fibre through `x`. An affine open neighbourhood of `x` has a morphism over
`S`, quasi-finite at `x`, to an open subscheme of an affine space of dimension `n` over an affine
open of `S`, such that the residue field at the image of `x` is purely transcendental over that of
`f x`.

## Main results

* `Algebra.exists_quasiFinite_mvPolynomial_away_purelyTranscendental`: the statement for algebras
  (Tag 0520).
* `AlgebraicGeometry.purelyTranscendental_residueField_of_square`: pure transcendence of residue
  field extensions in a commutative square.
* `AlgebraicGeometry.exists_quasiFinite_over_affineSpace`: the statement for schemes.

## References

* [Stacks Project, Lemma 37.47.1 (Tag 052E)](https://stacks.math.columbia.edu/tag/052E)
* [Stacks Project, Lemma 10.125.3 (Tag 0520)](https://stacks.math.columbia.edu/tag/0520)
-/

@[expose] public section

open IntermediateField MvPolynomial

attribute [local instance] Ideal.residueFieldAlgebra

/-- The structure map of `Ideal.residueFieldAlgebra` is `Ideal.ResidueField.map`. -/
private theorem algebraMap_residueFieldAlgebra {R T : Type*} [CommRing R] [CommRing T]
    [Algebra R T] (p : Ideal R) [p.IsPrime] (q : Ideal T) [q.IsPrime] [q.LiesOver p] :
    algebraMap p.ResidueField q.ResidueField =
      Ideal.ResidueField.map p q (algebraMap R T) (Ideal.over_def q p) := rfl

attribute [local instance] Ideal.isScalarTower_residueField

/-- Localising at an element `a ∉ 𝔭` maps `𝔭` to a prime which contracts back to `𝔭`. -/
private theorem isPrime_map_away_and_comap_eq {R : Type*} [CommRing R] (p : Ideal R) [p.IsPrime]
    {a : R} (ha : a ∉ p) :
    (p.map (algebraMap R (Localization.Away a))).IsPrime ∧
      (p.map (algebraMap R (Localization.Away a))).comap (algebraMap R (Localization.Away a)) =
        p := by
  have h : Disjoint (Submonoid.powers a : Set R) (p : Set R) := by
    rw [Set.disjoint_left]
    rintro _ ⟨j, rfl⟩ h
    exact ha (Ideal.IsPrime.mem_of_pow_mem ‹_› j h)
  exact ⟨IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers a) _ p ‹_› h,
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers a) _ ‹_› h⟩

namespace Algebra

variable {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]

/-- The residue field map of a composite of algebra maps is the composite of the residue field
maps. -/
private theorem residueField_map_comp {A : Type*} [CommRing A] [Algebra R A] [Algebra T A]
    [IsScalarTower R T A] (p : Ideal R) [p.IsPrime] (P : Ideal T) [P.IsPrime]
    (Q : Ideal A) [Q.IsPrime] (h₁ : p = P.comap (algebraMap R T))
    (h₂ : P = Q.comap (algebraMap T A)) (h₃ : p = Q.comap (algebraMap R A)) :
    (Ideal.ResidueField.map P Q (algebraMap T A) h₂).comp
        (Ideal.ResidueField.map p P (algebraMap R T) h₁) =
      Ideal.ResidueField.map p Q (algebraMap R A) h₃ := by
  refine Ideal.ResidueField.ringHom_ext (RingHom.ext fun r ↦ ?_)
  simp only [RingHom.comp_apply, Ideal.ResidueField.map_algebraMap,
    IsScalarTower.algebraMap_apply R T A]

/-- Localising at an element outside a prime does not change the residue field: the induced map
`κ(𝔭) → κ(𝔭 R_a)` is bijective. -/
private theorem bijective_residueField_map_localizationAway (a : R) (p : Ideal R) [p.IsPrime]
    (P : Ideal (Localization.Away a)) [P.IsPrime]
    (h : p = P.comap (algebraMap R (Localization.Away a))) :
    Function.Bijective (Ideal.ResidueField.map p P (algebraMap R (Localization.Away a)) h) :=
  RingHom.SurjectiveOnStalks.residueFieldMap_bijective
    (RingHom.surjectiveOnStalks_of_isLocalization (Submonoid.powers a) _) p P h

/-- Let `𝔔` be a prime of `T` over the prime `𝔓` of `R_a`, and let `𝔓` contract to the prime `𝔭` of
`R`. If the residue field of `𝔔` is purely transcendental over that of `𝔓`, it is so over that of
`𝔭`. -/
private theorem purelyTranscendental_residueField_of_away {R T : Type*} [CommRing R] [CommRing T]
    (a : R) [Algebra (Localization.Away a) T] [Algebra R T]
    [IsScalarTower R (Localization.Away a) T] (p : Ideal R) [p.IsPrime]
    (P : Ideal (Localization.Away a)) [P.IsPrime] (Q : Ideal T) [Q.IsPrime]
    (hP : p = P.comap (algebraMap R _)) (hQ : P = Q.comap (algebraMap _ T))
    (hQp : p = Q.comap (algebraMap R T))
    (h : letI := (Ideal.ResidueField.map P Q _ hQ).toAlgebra
      PurelyTranscendental P.ResidueField Q.ResidueField) :
    letI := (Ideal.ResidueField.map p Q _ hQp).toAlgebra
    PurelyTranscendental p.ResidueField Q.ResidueField := by
  let : Algebra P.ResidueField Q.ResidueField := (Ideal.ResidueField.map P Q _ hQ).toAlgebra
  let : Algebra p.ResidueField Q.ResidueField := (Ideal.ResidueField.map p Q _ hQp).toAlgebra
  have : PurelyTranscendental P.ResidueField Q.ResidueField := h
  let e : p.ResidueField ≃+* P.ResidueField :=
    RingEquiv.ofBijective _ (bijective_residueField_map_localizationAway a p P hP)
  refine .of_ringEquiv_square e.symm (RingEquiv.refl _) (RingHom.ext fun z ↦ ?_)
  obtain ⟨u, rfl⟩ := e.surjective z
  change Ideal.ResidueField.map p Q _ hQp (e.symm (e u)) =
    Ideal.ResidueField.map P Q _ hQ (Ideal.ResidueField.map p P _ hP u)
  rw [RingEquiv.symm_apply_apply]
  exact (RingHom.congr_fun (Algebra.residueField_map_comp p P Q hP hQ hQp) u).symm

/-- Let `R → T` be of finite type and let `𝔮 ⊂ T` be a prime lying over `𝔭 ⊂ R` with `dim_𝔮(T/R) =
n`. Then there are `a ∉ 𝔭`, `b ∉ 𝔮` and a quasi-finite `R`-algebra map `Φ : R_a[x_1, …, x_n] → T_b`
such that the contraction `Q` of `𝔮 T_b` along `Φ` is a prime lying over `𝔭` whose residue field is
a purely transcendental extension of `κ(𝔭)`. -/
theorem exists_quasiFinite_mvPolynomial_away_purelyTranscendental
    [Algebra.FiniteType R T] (p : Ideal R) [p.IsPrime] (q : Ideal T) [q.IsPrime] [q.LiesOver p]
    {n : ℕ} (hn : Algebra.relativeDimensionAt R q = n) :
    ∃ a ∉ p, ∃ b ∉ q, ∃ Φ : MvPolynomial (Fin n) (Localization.Away a) →+* Localization.Away b,
      ∃ Q : PrimeSpectrum (MvPolynomial (Fin n) (Localization.Away a)),
        Φ.comp (C.comp (algebraMap R (Localization.Away a))) =
            algebraMap R (Localization.Away b) ∧
          Φ.FiniteType ∧ Φ.QuasiFinite ∧
          Q.asIdeal = (q.map (algebraMap T (Localization.Away b))).comap Φ ∧
          ∃ hQp : p = Q.asIdeal.comap (C.comp (algebraMap R (Localization.Away a))),
            letI : Algebra p.ResidueField Q.asIdeal.ResidueField :=
              (Ideal.ResidueField.map p Q.asIdeal _ hQp).toAlgebra
            PurelyTranscendental p.ResidueField Q.asIdeal.ResidueField := by
  classical
  obtain ⟨r, hr⟩ := Algebra.exists_trdeg_residueField_eq_natCast p q
  obtain ⟨a, ha, b, hb, Φ, hcomm, hft, hqf, hcomap⟩ :=
    Algebra.exists_quasiFinite_mvPolynomial_away_comap_map_eq p q hn hr
  obtain ⟨hPprime, hPp⟩ := isPrime_map_away_and_comap_eq p ha
  set A := Localization.Away a
  set P : Ideal A := p.map (algebraMap R A)
  set s : Set (Fin n) := {i : Fin n | r ≤ (i : ℕ)}
  have hQprime : (Ideal.map C P ⊔ Ideal.span (X '' s)).IsPrime :=
    MvPolynomial.isPrime_mapC_sup_span_X_image P s
  have hCP : (Ideal.map C P ⊔ Ideal.span (X '' s)).comap
      (C : A →+* MvPolynomial (Fin n) A) = P :=
    MvPolynomial.comap_C_mapC_sup_span_X_image P s
  have hQp : p = (Ideal.map C P ⊔ Ideal.span (X '' s)).comap
      (C.comp (algebraMap R A)) := by
    rw [← Ideal.comap_comap, hCP, hPp]
  have hliesover : (Ideal.map C P ⊔ Ideal.span (X '' s)).LiesOver P := ⟨hCP.symm⟩
  have hpt : PurelyTranscendental P.ResidueField
      (Ideal.map C P ⊔ Ideal.span (X '' s)).ResidueField :=
    MvPolynomial.purelyTranscendental_residueField_mapC_sup_span_X_image P s _ rfl
      fun c ↦ by
        rw [algebraMap_residueFieldAlgebra,
          Ideal.ResidueField.map_algebraMap, MvPolynomial.algebraMap_eq]
  exact ⟨a, ha, b, hb, Φ, ⟨Ideal.map C P ⊔ Ideal.span (X '' s), hQprime⟩, hcomm, hft, hqf,
    hcomap.symm, hQp, purelyTranscendental_residueField_of_away a p P _ hPp.symm hCP.symm hQp hpt⟩

end Algebra

namespace AlgebraicGeometry

open CategoryTheory

universe u

/-- In a commutative square of schemes whose vertical morphisms induce isomorphisms on residue
fields, purely transcendental residue field extensions of the lower morphism lift to the upper
one. -/
theorem purelyTranscendental_residueField_of_square {Y Y' S S' : Scheme.{u}} (h : Y ⟶ S)
    (h' : Y' ⟶ S') (t : Y' ⟶ Y) (v : S' ⟶ S) (hc : t ≫ h = h' ≫ v) (y' : Y') (y : Y) (s' : S')
    (s : S) (hy : t y' = y) (hs : v s' = s) (hh : h y = s) (hh' : h' y' = s')
    [IsIso (t.residueFieldMap y')] [IsIso (v.residueFieldMap s')]
    (hpt : letI : Algebra (S.residueField s) (Y.residueField y) :=
        ((S.residueFieldCongr hh).inv ≫ h.residueFieldMap y).hom.toAlgebra
      PurelyTranscendental (S.residueField s) (Y.residueField y)) :
    letI : Algebra (S'.residueField s') (Y'.residueField y') :=
      ((S'.residueFieldCongr hh').inv ≫ h'.residueFieldMap y').hom.toAlgebra
    PurelyTranscendental (S'.residueField s') (Y'.residueField y') := by
  let : Algebra (S.residueField s) (Y.residueField y) :=
    ((S.residueFieldCongr hh).inv ≫ h.residueFieldMap y).hom.toAlgebra
  let : Algebra (S'.residueField s') (Y'.residueField y') :=
    ((S'.residueFieldCongr hh').inv ≫ h'.residueFieldMap y').hom.toAlgebra
  have : PurelyTranscendental (S.residueField s) (Y.residueField y) := hpt
  exact PurelyTranscendental.of_ringEquiv_square
    ((S.residueFieldCongr hs).symm ≪≫ asIso (v.residueFieldMap s')).commRingCatIsoToRingEquiv
    ((Y.residueFieldCongr hy).symm ≪≫ asIso (t.residueFieldMap y')).commRingCatIsoToRingEquiv
    (congrArg CommRingCat.Hom.hom
      (residueFieldMap_square h h' t v hc y' y s' s hy hs hh hh').symm)

/-- Affine `n`-space over a basic open `D(a)` of an affine open `U ⊆ S` is smooth of relative
dimension `n` over `S`. -/
theorem smoothOfRelativeDimension_specMap_away_C_comp_fromSpec {S : Scheme.{u}} {U : S.Opens}
    (hU : IsAffineOpen U) (a : Γ(S, U)) (n : ℕ) :
    SmoothOfRelativeDimension n
      (Spec.map ((CommRingCat.ofHom (algebraMap Γ(S, U) (Localization.Away a)) :
          Γ(S, U) ⟶ CommRingCat.of (Localization.Away a)) ≫
        CommRingCat.ofHom (C : Localization.Away a →+* MvPolynomial (Fin n) _)) ≫
          hU.fromSpec) := by
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have : SmoothOfRelativeDimension 0
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) (Localization.Away a)) :
        Γ(S, U) ⟶ CommRingCat.of (Localization.Away a)) ≫ hU.fromSpec) := inferInstance
  have := smoothOfRelativeDimension_specMap_C (Localization.Away a) n
  have := SmoothOfRelativeDimension.comp_relativeDimension_zero n
    (Spec.map (CommRingCat.ofHom (C : Localization.Away a →+* MvPolynomial (Fin n) _)))
    (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) (Localization.Away a)) :
      Γ(S, U) ⟶ CommRingCat.of (Localization.Away a)) ≫ hU.fromSpec)
  rwa [← Category.assoc, ← Spec.map_comp] at this

/-- A factorisation `φ ≫ Φ = f.appLE U V hVU ≫ β` of ring maps over affine opens `U` and `V` gives
the corresponding commuting square of schemes. -/
theorem specMap_fromSpec_comp_eq_of_comp_eq {X S : Scheme.{u}} (f : X ⟶ S) {U : S.Opens}
    (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U)
    {A B : CommRingCat.{u}} (φ : Γ(S, U) ⟶ A) (Φ : A ⟶ B) (β : Γ(X, V) ⟶ B)
    (h : φ ≫ Φ = f.appLE U V hVU ≫ β) :
    (Spec.map β ≫ hV.fromSpec) ≫ f = Spec.map Φ ≫ Spec.map φ ≫ hU.fromSpec :=
  calc (Spec.map β ≫ hV.fromSpec) ≫ f = Spec.map β ≫ hV.fromSpec ≫ f := Category.assoc _ _ _
    _ = Spec.map β ≫ Spec.map (f.appLE U V hVU) ≫ hU.fromSpec := by
          rw [← hU.SpecMap_appLE_fromSpec f hV hVU]
    _ = Spec.map (f.appLE U V hVU ≫ β) ≫ hU.fromSpec := by
          rw [← Category.assoc, ← Spec.map_comp]
    _ = Spec.map Φ ≫ Spec.map φ ≫ hU.fromSpec := by rw [← h, Spec.map_comp, Category.assoc]

/-- Pure transcendence transports along a commutative square of ring isomorphisms, for field
extensions given by ring homomorphisms. -/
private theorem purelyTranscendental_of_comp_ringEquiv_eq {k K k' K' : Type*} {_ : Field k}
    {_ : Field K} {_ : Field k'} {_ : Field K'} (f : k →+* K) (g : k' →+* K') (e : k ≃+* k')
    (E : K ≃+* K') (hc : g.comp e.toRingHom = E.toRingHom.comp f)
    (h : letI := f.toAlgebra; PurelyTranscendental k K) :
    letI := g.toAlgebra; PurelyTranscendental k' K' :=
  let _ := f.toAlgebra
  let _ := g.toAlgebra
  have := h
  .of_ringEquiv_square e E hc

/-- Pure transcendence of the residue field extension of a ring map `φ : Γ(S, U) ⟶ A` at primes `𝔭 =
φ⁻¹ Q` passes to the residue field extension of `Spec A → S` at `Q`. -/
theorem purelyTranscendental_residueField_specMap_comp_fromSpec {S : Scheme.{u}} {U : S.Opens}
    (hU : IsAffineOpen U) {A : CommRingCat.{u}} (φ : Γ(S, U) ⟶ A) (pp : PrimeSpectrum Γ(S, U))
    (Q : PrimeSpectrum A) (hQp : pp.asIdeal = Q.asIdeal.comap φ.hom) {y₀ : Spec A}
    (hQy : (Q : Spec A) = y₀) {s : S} (hy : (Spec.map φ ≫ hU.fromSpec) y₀ = s)
    (hpt : letI := (Ideal.ResidueField.map pp.asIdeal Q.asIdeal φ.hom hQp).toAlgebra
      PurelyTranscendental pp.asIdeal.ResidueField Q.asIdeal.ResidueField) :
    letI := (((S.residueFieldCongr hy).inv ≫
      (Spec.map φ ≫ hU.fromSpec).residueFieldMap y₀).hom).toAlgebra
    PurelyTranscendental (S.residueField s) ((Spec A).residueField y₀) := by
  obtain rfl : pp = PrimeSpectrum.comap φ.hom Q := PrimeSpectrum.ext hQp
  subst hQy hy
  let p : PrimeSpectrum Γ(S, U) := PrimeSpectrum.comap φ.hom Q
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  let b := Scheme.Spec.residueFieldIso A Q
  let j := asIso (hU.fromSpec.residueFieldMap (Spec.map φ (show Spec A from Q)))
  let c := j ≪≫ Scheme.Spec.residueFieldIso Γ(S, U) p
  let m : CommRingCat.of p.asIdeal.ResidueField ⟶ CommRingCat.of Q.asIdeal.ResidueField :=
    CommRingCat.ofHom (Ideal.ResidueField.map _ _ φ.hom hQp)
  have h : (S.residueFieldCongr rfl).inv ≫ (Spec.map φ ≫ hU.fromSpec).residueFieldMap Q =
      c.hom ≫ m ≫ b.inv :=
    (Category.id_comp _).trans <| (Scheme.residueFieldMap_comp _ _ _).trans <|
      congr(j.hom ≫ $(residueFieldMap_specMap φ Q)).trans
        (Category.assoc _ _ _).symm
  exact purelyTranscendental_of_comp_ringEquiv_eq _ _ c.symm.commRingCatIsoToRingEquiv
    b.symm.commRingCatIsoToRingEquiv (congrArg CommRingCat.Hom.hom
      ((congrArg (c.inv ≫ ·) h).trans (c.inv_hom_id_assoc _))) hpt

/-- If a point `x₀` of `Spec B` lies over the prime of `x` under `β : Γ(X, V) ⟶ B`, its image in `X`
is `x`. -/
private theorem specMap_comp_fromSpec_apply {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)
    {B : CommRingCat.{u}} (β : Γ(X, V) ⟶ B) (x₀ : Spec B) {x : X} (hxV : x ∈ V)
    (h : x₀.asIdeal.comap β.hom = (hV.primeIdealOf ⟨x, hxV⟩).asIdeal) :
    (Spec.map β ≫ hV.fromSpec) x₀ = x :=
  (Scheme.Hom.comp_apply _ _ _).trans <|
    (congrArg hV.fromSpec (PrimeSpectrum.ext h)).trans (hV.fromSpec_primeIdealOf ⟨x, hxV⟩)

/-- The conclusion of `exists_quasiFinite_over_affineSpace`, for affine opens `U ⊆ S` and
`V ⊆ f⁻¹ U` with `x ∈ V`. -/
theorem exists_quasiFinite_over_affineSpace_of_isAffineOpen
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (x : X) (n : ℕ)
    (hdim : topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = n) {U : S.Opens}
    (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U)
    (hxU : f x ∈ U) (hxV : x ∈ V) :
    ∃ (X₀ Y₀ : Scheme.{u}) (ι : X₀ ⟶ X) (π₀ : X₀ ⟶ Y₀) (hY : Y₀ ⟶ S) (x₀ : X₀),
      IsOpenImmersion ι ∧ ι x₀ = x ∧ SmoothOfRelativeDimension n hY ∧
      LocallyOfFiniteType π₀ ∧ IsIsolatedPoint (π₀.asFiber x₀) ∧
      ι ≫ f = π₀ ≫ hY ∧
      ∃ hy : hY (π₀ x₀) = f x,
        letI : Algebra (S.residueField (f x)) (Y₀.residueField (π₀ x₀)) :=
          (((S.residueFieldCongr hy).inv ≫ hY.residueFieldMap (π₀ x₀)).hom).toAlgebra
        PurelyTranscendental (S.residueField (f x)) (Y₀.residueField (π₀ x₀)) := by
  have hfiniteType : (f.appLE U V hVU).hom.FiniteType := f.finiteType_appLE hU hV hVU
  algebraize [(f.appLE U V hVU).hom]
  have : (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.LiesOver (hU.primeIdealOf ⟨f x, hxU⟩).asIdeal :=
    ⟨congr(($(IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hxV (f := f))).1).symm⟩
  obtain ⟨a, ha, b, hb, Φ, Q, hcomm, hft, hqf, hQdef, hQp, hpt⟩ :=
    Algebra.exists_quasiFinite_mvPolynomial_away_purelyTranscendental
      (hU.primeIdealOf ⟨f x, hxU⟩).asIdeal (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
      (relativeDimensionAt_appLE_eq_of_fiber_dim f hU hV hVU hxV hdim)
  obtain ⟨hQBprime, hQBq⟩ := isPrime_map_away_and_comap_eq (hV.primeIdealOf ⟨x, hxV⟩).asIdeal hb
  set β : Γ(X, V) ⟶ .of (Localization.Away b) := CommRingCat.ofHom (algebraMap Γ(X, V) _)
  set α : Γ(S, U) ⟶ .of (Localization.Away a) := CommRingCat.ofHom (algebraMap Γ(S, U) _)
  set γ := CommRingCat.ofHom (C : Localization.Away a →+* MvPolynomial (Fin n) _)
  set Φ' := CommRingCat.ofHom Φ
  set ι := Spec.map β ≫ hV.fromSpec
  set hYm := Spec.map (α ≫ γ) ≫ hU.fromSpec
  set x₀ : PrimeSpectrum (Localization.Away b) :=
    ⟨(hV.primeIdealOf ⟨x, hxV⟩).asIdeal.map (algebraMap ↥Γ(X, V) (Localization.Away b)), hQBprime⟩
  have hιx : ι x₀ = x := specMap_comp_fromSpec_apply hV β x₀ hxV hQBq
  have := hV.isOpenImmersion_fromSpec
  have hsq : ι ≫ f = Spec.map Φ' ≫ hYm :=
    specMap_fromSpec_comp_eq_of_comp_eq f hU hV hVU (α ≫ γ) Φ' β
      (CommRingCat.hom_ext (hcomm.trans (IsScalarTower.algebraMap_eq Γ(S, U) Γ(X, V) _)))
  have := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := Φ')).mpr hft
  have := (HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite) (φ := Φ')).mpr hqf
  have hy : hYm ((Spec.map Φ') x₀) = f x := congr($hsq x₀).symm.trans (congrArg f hιx)
  exact ⟨_, _, ι, Spec.map Φ', hYm, x₀, inferInstance, hιx,
    smoothOfRelativeDimension_specMap_away_C_comp_fromSpec hU a n, inferInstance,
    (Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber).mp ((Spec.map Φ').quasiFiniteAt x₀),
    hsq, hy, purelyTranscendental_residueField_specMap_comp_fromSpec hU (α ≫ γ) _ Q hQp
      (y₀ := (Spec.map Φ') x₀) (PrimeSpectrum.ext hQdef) hy hpt⟩

/-- A morphism `f : X ⟶ S` locally of finite type whose fibre through `x` has local dimension `n`
factors, on an open neighbourhood `X₀` of `x`, as a morphism `π₀` which is locally of finite type
and has `x` isolated in its fibre, followed by a morphism `Y₀ ⟶ S` smooth of relative dimension `n`;
and the residue field of `Y₀` at `π₀ x` is a purely transcendental extension of the residue field of
`S` at `f x`. -/
theorem exists_quasiFinite_over_affineSpace
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (x : X) (n : ℕ)
    (hdim : topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = n) :
    ∃ (X₀ Y₀ : Scheme.{u}) (ι : X₀ ⟶ X) (π₀ : X₀ ⟶ Y₀) (hY : Y₀ ⟶ S) (x₀ : X₀),
      IsOpenImmersion ι ∧ ι x₀ = x ∧ SmoothOfRelativeDimension n hY ∧
      LocallyOfFiniteType π₀ ∧ IsIsolatedPoint (π₀.asFiber x₀) ∧
      ι ≫ f = π₀ ≫ hY ∧
      ∃ hy : hY (π₀ x₀) = f x,
        letI : Algebra (S.residueField (f x)) (Y₀.residueField (π₀ x₀)) :=
          (((S.residueFieldCongr hy).inv ≫ hY.residueFieldMap (π₀ x₀)).hom).toAlgebra
        PurelyTranscendental (S.residueField (f x)) (Y₀.residueField (π₀ x₀)) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU : V ≤ f ⁻¹ᵁ U⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (f ⁻¹ᵁ U).2
  exact exists_quasiFinite_over_affineSpace_of_isAffineOpen f x n hdim hU hV hVU hxU hxV

end AlgebraicGeometry

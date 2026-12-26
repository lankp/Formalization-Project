/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Defs
import FourierMukai.AlgebraicSpace.Functors
import FourierMukai.ForMathlib.AlgebraicGeometry.SpecInt
import FourierMukai.ForStacks.AlgebraicGeometry.Spaces.AffineDerivedPullbackQuotient
import FourierMukai.ForStacks.CategoryTheory.Limits.ZeroCoproduct
import FourierMukai.IntegralTransform.Kernels.Basic
import StacksFrontier.Algebra.Homology.DerivedCategory.ShiftedSumIsProduct
import StacksFrontier.AlgebraicGeometry.Spaces.DerivedModulePushforward
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.PseudoCoherent.DerivedPullbackTriangulated
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackLocallyFree
import StacksFrontier.AlgebraicGeometry.Spaces.SteinConnectedFibreCore
import StacksFrontier.Homology.Injectives.DerivedCategory.ProductsAndCoproducts

/-!
# A sum of shifted skyscraper sheaves on `Spec ℤ`

For a sequence of prime numbers `p₁ < p₂ < ⋯`, with `t_n : Spec 𝔽_{p_n} ⟶ Spec ℤ` the closed
immersions, this file studies the complex

`K = 𝒪 ⊕ ⨁_{n ≥ 1} (t_n)_*𝒪[n]`

on `Spec ℤ` of [GL26], Example 6.17 (`ex:relative_perf_counterexample`): its derived pullback
to every field-valued point of `Spec ℤ`, and its cohomology, by which `K` is not bounded below.

The base scheme is the terminal scheme, which is `Spec ℤ`
(`AlgebraicGeometry.Scheme.specULiftIntIsoTerminal`).

## Main definitions

* `FourierMukai.BaseChange.primeFieldHom`: the closed immersion `Spec 𝔽_p ⟶ Spec ℤ`.
* `FourierMukai.BaseChange.primeSkyscraperSum`: the complex `K`.

## Main results

* `FourierMukai.BaseChange.represents_primeFieldPoint_iff`: a representative `Spec k ⟶ Spec ℤ`
  represents the point `(p)` if and only if `p = 0` in `k`.
* `FourierMukai.BaseChange.nonempty_pull_primeSkyscraperSum_iso_of_forall_ne`: `Lt^*K ≅ 𝒪` at
  the points other than the `p_n`.
* `FourierMukai.BaseChange.nonempty_pull_primeSkyscraperSum_iso`: `Lt^*K ≅ 𝒪 ⊕ 𝒪[n] ⊕ 𝒪[n+1]` at
  the point `p_n`.
* `FourierMukai.BaseChange.isZero_homology_primeSkyscraperSum`: the cohomology of `K` vanishes in
  positive degrees.
* `FourierMukai.BaseChange.not_isZero_homology_primeSkyscraperSum`: the cohomology of `K` in
  degree `-n` is nonzero for every `n ≥ 1`.

## References

* [GL26] Example 6.17.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.BaseChange

open FourierMukai.AlgebraicSpace


universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} (hZ : B.Contains (⊤_ Scheme.{u}))

/-! ### The points `Spec 𝔽_p ⟶ Spec ℤ` -/

section PrimeField

variable (p : ℕ) [Fact p.Prime]

/-- The prime field `𝔽_p`, in the universe of the site.
An abbreviation: the field structure is found by instance search. -/
abbrev PrimeField : Type u := ULift.{u} (ZMod p)

omit [Fact p.Prime] in
include hZ in
/-- The spectrum of `𝔽_p` is an object of every site that contains `Spec ℤ`, being of finite type
over it (AxiomMath's `AlgebraicGeometry.Space.contains_spec_of_locallyOfFiniteType`). -/
theorem contains_spec_primeField : B.Contains (Spec (.of (PrimeField.{u} p))) :=
  Space.contains_spec_of_locallyOfFiniteType hZ (terminal.from _)

/-- `Spec 𝔽_p` as an object of the big fppf site over `Spec ℤ`.
An abbreviation: the instances on `AlgebraicSpace.fieldObject` apply to it. -/
abbrev primeFieldObject : BigFppfOver B (⊤_ Scheme.{u}) hZ :=
  AlgebraicSpace.fieldObject hZ (contains_spec_primeField hZ p) (terminal.from _)

/-- `Spec ℤ` as an object of the big fppf site over itself.
An abbreviation: the lemmas on the terminal object `Over.mk (𝟙 _)` apply to it. -/
abbrev specIntObject : BigFppfOver B (⊤_ Scheme.{u}) hZ :=
  Over.mk (𝟙 (B.obj hZ))

/-- `Spec ℤ`, the base scheme, as an algebraic space.
An abbreviation: the statements on `baseSpace` apply to it. -/
abbrev specIntSpace : AlgebraicSpaces B (⊤_ Scheme.{u}) hZ :=
  AlgebraicSpace.baseSpace B (⊤_ Scheme.{u}) hZ

/-- The ring of global functions of `Spec ℤ`, as an object of the site.
An abbreviation: the statements on `Γ(U, ⊤)` for an affine `U` apply to it. -/
abbrev specIntRing : CommRingCat.{u} :=
  Γ((BigFppfOver.toScheme B _ hZ).obj (specIntObject hZ), ⊤)

/-- The scheme underlying `Spec ℤ`, as an object of the site, is affine. -/
local instance : IsAffine ((BigFppfOver.toScheme B _ hZ).obj (specIntObject hZ)) :=
  inferInstanceAs (IsAffine (⊤_ Scheme.{u}))

/-- The scheme underlying `Spec 𝔽_p`, as an object of the site, is affine. -/
local instance : IsAffine ((BigFppfOver.toScheme B _ hZ).obj (primeFieldObject hZ p)) :=
  inferInstanceAs (IsAffine (Spec (.of (PrimeField.{u} p))))

/-- The spectrum of the field of a representative, as an object of the site, is affine. -/
local instance (x : Representative (specIntSpace hZ)) :
    IsAffine ((BigFppfOver.toScheme B _ hZ).obj (x.siteObject B _ hZ _)) :=
  inferInstanceAs (IsAffine (Spec (.of x.carrier)))

/-- `Spec 𝔽_p` as an algebraic space over `Spec ℤ`.
An abbreviation: the statements on `AlgebraicSpace.fieldSpace` apply to it. -/
abbrev primeFieldSpace : AlgebraicSpaces B (⊤_ Scheme.{u}) hZ :=
  AlgebraicSpace.fieldSpace hZ (contains_spec_primeField hZ p) (terminal.from _)

/-- The structure morphism `Spec 𝔽_p ⟶ Spec ℤ` in the big fppf site.
An abbreviation: the lemmas on morphisms to the terminal object apply to it. -/
abbrev primeFieldObjectHom : primeFieldObject hZ p ⟶ specIntObject hZ :=
  Over.mkIdTerminal.from _

/-- The closed immersion `Spec 𝔽_p ⟶ Spec ℤ`, as a morphism of algebraic spaces.
An abbreviation: the statements on morphisms of representable spaces apply to it. -/
abbrev primeFieldHom : primeFieldSpace hZ p ⟶ specIntSpace hZ :=
  representedSpaceMap B _ hZ (primeFieldObjectHom hZ p)

/-- The point `(p) ∈ |Spec ℤ|`, the class of `Spec 𝔽_p ⟶ Spec ℤ`. -/
def primeFieldPoint : Pts (specIntSpace hZ) :=
  (AlgebraicSpace.ofHom (primeFieldHom hZ p)).point

/-- A representative `Spec k ⟶ Spec ℤ` represents the point `(p)` if and only if `p = 0` in `k`. -/
theorem represents_primeFieldPoint_iff (x : Representative (specIntSpace hZ)) :
    x.Represents (primeFieldPoint hZ p) ↔ (p : x.carrier) = 0 := by
  have hφ {k l : Type u} [Field k] [Field l] (φ : Spec (.of k) ⟶ Spec (.of l)) :
      Nonempty (l →+* k) := ⟨(Spec.preimage φ).hom⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨r, ⟨a, _⟩, ⟨b, _⟩⟩ := (FieldValuedPoint.class_eq_class_iff B _ hZ _ _ _).1 h
    obtain ⟨α⟩ := hφ ((BigFppfOver.toScheme B _ hZ).map a)
    obtain ⟨β⟩ := hφ (l := PrimeField.{u} p) ((BigFppfOver.toScheme B _ hZ).map b)
    have hp : (p : PrimeField.{u} p) = 0 := ULift.down_injective (ZMod.natCast_self p)
    apply α.injective
    rw [map_natCast, map_zero, ← map_natCast β, hp, map_zero]
  · have := (CharP.charP_iff_prime_eq_zero (R := x.carrier) Fact.out).2 h
    let φ : PrimeField.{u} p →+* x.carrier := (ZMod.castHom dvd_rfl x.carrier).comp
      ULift.ringEquiv.toRingHom
    let a : x.siteObject B _ hZ _ ⟶ primeFieldObject hZ p :=
      Over.homMk (ObjectProperty.homMk (Spec.map (CommRingCat.ofHom φ)))
        (ObjectProperty.hom_ext _ (terminal.hom_ext _ _))
    exact Quot.sound ⟨x, FieldValuedPoint.dominates_refl B _ hZ _ x,
      ⟨a, Over.mkIdTerminal.hom_ext _ _⟩⟩

/-- The ring of global functions of `Spec 𝔽_p` is `ℤ ⧸ p`. -/
def zmodRingEquivΓSpecPrimeField : ZMod p ≃+* Γ(Spec (.of (PrimeField.{u} p)), ⊤) :=
  ULift.ringEquiv.symm.trans
    (Scheme.ΓSpecIso (.of (PrimeField.{u} p))).symm.commRingCatIsoToRingEquiv

/-- The ring map of `Spec 𝔽_p ⟶ Spec ℤ` is surjective. -/
theorem surjective_primeFieldObjectHom :
    Function.Surjective (representedAffineCommRingCatHom B _ hZ (primeFieldObjectHom hZ p)).hom :=
  (EquivLike.comp_surjective _ (zmodRingEquivΓSpecPrimeField p).symm).1 (ZMod.ringHom_surjective
    ((zmodRingEquivΓSpecPrimeField p).symm.toRingHom.comp
      (representedAffineCommRingCatHom B _ hZ (primeFieldObjectHom hZ p)).hom))

/-- The kernel of the ring map of `Spec 𝔽_p ⟶ Spec ℤ` is generated by `p`. -/
theorem ker_primeFieldObjectHom :
    RingHom.ker (representedAffineCommRingCatHom B _ hZ (primeFieldObjectHom hZ p)).hom =
      Ideal.span {(p : specIntRing hZ)} :=
  RingHom.ker_eq_span_natCast_of_zmodEquiv Scheme.intRingEquivΓTerminal
    (zmodRingEquivΓSpecPrimeField p) _

/-- A prime number is a non-zero-divisor on the ring of global functions of `Spec ℤ`. -/
theorem isSMulRegular_natCast_specInt : IsSMulRegular (specIntRing hZ) (p : specIntRing hZ) := by
  let e : ℤ ≃+* specIntRing hZ := Scheme.intRingEquivΓTerminal
  have : IsDomain (specIntRing hZ) := e.symm.toMulEquiv.isDomain ℤ
  refine .of_ne_zero fun h₀ ↦ (Fact.out : p.Prime).ne_zero ?_
  rwa [← map_natCast e, map_eq_zero_iff _ e.injective, Nat.cast_eq_zero] at h₀

/-- `(t_p)_*𝒪 ≅ (ℤ ⧸ p)^~`, for the closed immersion `t_p : Spec 𝔽_p ⟶ Spec ℤ`. -/
theorem nonempty_push_primeFieldHom_iso :
    Nonempty ((push (primeFieldHom hZ p)).obj (structureDerived (primeFieldSpace hZ p)) ≅
      (representedAffineDerivedAssociated B _ hZ (specIntObject hZ)).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          (ModuleCat.of (specIntRing hZ) (QuotSMulTop (p : specIntRing hZ) (specIntRing hZ))))) :=
  nonempty_pushforward_structureDerived_iso B _ hZ (primeFieldObjectHom hZ p)
    (surjective_primeFieldObjectHom hZ p) (ker_primeFieldObjectHom hZ p)

/-- `(t_p)_*𝒪` is a nonzero module placed in degree `0`. -/
theorem exists_push_primeFieldHom_iso_single :
    ∃ N : Space.Modules.{u, u} B _ hZ (specIntSpace hZ).1 (specIntSpace hZ).2,
      ¬ IsZero N ∧ Nonempty ((push (primeFieldHom hZ p)).obj
        (structureDerived (primeFieldSpace hZ p)) ≅ (DerivedCategory.singleFunctor _ 0).obj N) := by
  obtain ⟨i⟩ := nonempty_push_primeFieldHom_iso hZ p
  let R' := Γ((BigFppfOver.toScheme B _ hZ).obj (primeFieldObject hZ p), ⊤)
  let Φ := representedAffineAssociated B _ hZ (specIntObject hZ)
  obtain ⟨e⟩ := ModuleCat.nonempty_restrictScalars_self_iso_quotSMulTop
    (surjective_primeFieldObjectHom hZ p) (ker_primeFieldObjectHom hZ p)
  refine ⟨Φ.obj _, fun h ↦ ?_, ⟨i ≪≫ (Φ.mapDerivedCategorySingleFunctor 0).app _⟩⟩
  have := (representedAffineAssociatedFullyFaithful B _ hZ (specIntObject hZ)).full
  have := (representedAffineAssociatedFullyFaithful B _ hZ (specIntObject hZ)).faithful
  have hM := IsZero.of_full_of_faithful_of_isZero Φ _ h
  have h₁ : Subsingleton R' := ModuleCat.subsingleton_of_isZero (hM.of_iso e)
  have h₂ : Nontrivial R' :=
    (Scheme.ΓSpecIso (.of (PrimeField.{u} p))).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  exact not_subsingleton R' h₁

variable (x : Representative (specIntSpace hZ))

/-- The derived pullback of `(t_p)_*𝒪` to a field-valued point of `Spec ℤ` other than `(p)` is
zero. -/
theorem isZero_pull_push_primeFieldHom (h : (p : x.carrier) ≠ 0) :
    IsZero ((pull x.hom).obj
      ((push (primeFieldHom hZ p)).obj (structureDerived (primeFieldSpace hZ p)))) := by
  obtain ⟨i⟩ := nonempty_push_primeFieldHom_iso hZ p
  let e : x.carrier ≃+* Γ(Spec (.of x.carrier), ⊤) :=
    (Scheme.ΓSpecIso (.of x.carrier)).symm.commRingCatIsoToRingEquiv
  have hu : IsUnit (p : Γ(Spec (.of x.carrier), ⊤)) :=
    map_natCast e p ▸ (IsUnit.mk0 _ h).map e
  exact (isZero_pullback_representedAffineDerivedAssociated_quotSMulTop B _ hZ
    (U' := x.siteObject B _ hZ _) (U := specIntObject hZ) x.value
    (isSMulRegular_natCast_specInt hZ p) hu).of_iso ((pull x.hom).mapIso i)

/-- The derived pullback of `(t_p)_*𝒪` to a representative of the point `(p)` is `𝒪 ⊕ 𝒪[1]`. -/
theorem nonempty_pull_push_primeFieldHom_iso (h : (p : x.carrier) = 0) :
    Nonempty ((pull x.hom).obj
        ((push (primeFieldHom hZ p)).obj (structureDerived (primeFieldSpace hZ p))) ≅
      structureDerived x.space ⊞ (structureDerived x.space)⟦(1 : ℤ)⟧) := by
  obtain ⟨i⟩ := nonempty_push_primeFieldHom_iso hZ p
  let e : x.carrier ≃+* Γ(Spec (.of x.carrier), ⊤) :=
    (Scheme.ΓSpecIso (.of x.carrier)).symm.commRingCatIsoToRingEquiv
  have hu : (p : Γ(Spec (.of x.carrier), ⊤)) = 0 := by rw [← map_natCast e, h, map_zero]
  obtain ⟨j⟩ := nonempty_pullback_representedAffineDerivedAssociated_quotSMulTop_iso B _ hZ
    (U' := x.siteObject B _ hZ _) (U := specIntObject hZ) x.value
    (isSMulRegular_natCast_specInt hZ p) hu
  exact ⟨(pull x.hom).mapIso i ≪≫ j⟩

end PrimeField

/-! ### The complex `K` -/

section Sum

/-- The derived category of an algebraic space has coproducts indexed by the positive integers. -/
instance hasCoproductsOfShape_pnat_D {S : Scheme.{u}} {hS : B.Contains S}
    (X : AlgebraicSpaces B S hS) : HasCoproductsOfShape ℕ+ (D B S hS X) :=
  have : IsGrothendieckAbelian.{u} (Space.Modules.{u, u} B S hS X.1 X.2) :=
    Space.isGrothendieckAbelian_modules B S hS X.1 X.2
  have := Stacks.Injectives.hasCoproducts_derivedCategory (Space.Modules.{u, u} B S hS X.1 X.2)
  hasCoproductsOfShape_of_small.{u} _ ℕ+

variable (p : ℕ+ → ℕ) [∀ n, Fact (p n).Prime]

/-- The summand `(t_n)_*𝒪[n]` of `K`, where `t_n : Spec 𝔽_{p n} ⟶ Spec ℤ`.
An abbreviation: the statements on shifts and direct images apply to it. -/
abbrev primeSkyscraperSummand (n : ℕ+) : D B _ hZ (specIntSpace hZ) :=
  ((push (primeFieldHom hZ (p n))).obj (structureDerived (primeFieldSpace hZ (p n))))⟦(n : ℤ)⟧

/-- The complex `K = 𝒪 ⊕ ⨁_{n ≥ 1} (t_n)_*𝒪[n]` on `Spec ℤ` of [GL26], Example 6.17
(`ex:relative_perf_counterexample`), where `t_n : Spec 𝔽_{p n} ⟶ Spec ℤ` is the closed immersion
of the `n`-th member of a sequence of prime numbers. -/
def primeSkyscraperSum : D B _ hZ (specIntSpace hZ) :=
  structureDerived (specIntSpace hZ) ⊞ ∐ primeSkyscraperSummand hZ p

variable (x : Representative (specIntSpace hZ))

/-- The derived pullback of `(t_n)_*𝒪[n]` to a field-valued point other than `p n` is zero. -/
theorem isZero_pull_primeSkyscraperSummand (n : ℕ+) (h : (p n : x.carrier) ≠ 0) :
    IsZero ((pull x.hom).obj (primeSkyscraperSummand hZ p n)) := by
  let := commShift_smallEtaleDerivedModulePullback B _ hZ x.hom
  exact ((shiftFunctor _ (n : ℤ)).map_isZero (isZero_pull_push_primeFieldHom hZ (p n) x h)).of_iso
    (((pull x.hom).commShiftIso (n : ℤ)).app _)

/-- The derived pullback of `(t_n)_*𝒪[n]` to a representative of the point `p n` is
`𝒪[n] ⊕ 𝒪[n+1]`. -/
theorem nonempty_pull_primeSkyscraperSummand_iso (n : ℕ+) (h : (p n : x.carrier) = 0) :
    Nonempty ((pull x.hom).obj (primeSkyscraperSummand hZ p n) ≅
      (structureDerived x.space)⟦(n : ℤ)⟧ ⊞ (structureDerived x.space)⟦(n + 1 : ℤ)⟧) := by
  let := commShift_smallEtaleDerivedModulePullback B _ hZ x.hom
  obtain ⟨i⟩ := nonempty_pull_push_primeFieldHom_iso hZ (p n) x h
  have := preservesBinaryBiproduct_of_preservesBiproduct (shiftFunctor (D B _ hZ x.space) (n : ℤ))
    (structureDerived x.space) ((structureDerived x.space)⟦(1 : ℤ)⟧)
  exact ⟨((pull x.hom).commShiftIso (n : ℤ)).app _ ≪≫ (shiftFunctor _ (n : ℤ)).mapIso i ≪≫
    (shiftFunctor _ (n : ℤ)).mapBiprod _ _ ≪≫
    biprod.mapIso (Iso.refl _) ((shiftFunctorAdd' _ (1 : ℤ) n (n + 1) (add_comm _ _)).symm.app _)⟩

/-- **`Lt^*K` at the other points.**  If `t : Spec k ⟶ Spec ℤ` represents none of the points
`p n`, then `Lt^*K ≅ 𝒪`. -/
theorem nonempty_pull_primeSkyscraperSum_iso_of_forall_ne
    (h : ∀ n, ¬ x.Represents (primeFieldPoint hZ (p n))) :
    Nonempty ((pull x.hom).obj (primeSkyscraperSum hZ p) ≅ structureDerived x.space) := by
  have := additive_smallEtaleDerivedModulePullback B _ hZ x.hom
  have := (pullPushAdj x.hom).leftAdjoint_preservesColimits
  obtain ⟨i⟩ := (pull x.hom).nonempty_obj_biprod_sigma_iso_of_isZero
    (structureDerived (specIntSpace hZ)) (primeSkyscraperSummand hZ p) fun n ↦
      isZero_pull_primeSkyscraperSummand hZ p x n
        ((represents_primeFieldPoint_iff hZ (p n) x).not.1 (h n))
  exact ⟨i ≪≫ smallEtaleDerivedModulePullbackUnitIso x.hom⟩

/-- **`Lt^*K` at the point `p n`.**  Let the prime numbers `p n` be pairwise distinct.  If
`t : Spec k ⟶ Spec ℤ` represents the point `p n`, then `Lt^*K ≅ 𝒪 ⊕ 𝒪[n] ⊕ 𝒪[n+1]`. -/
theorem nonempty_pull_primeSkyscraperSum_iso (hp : Function.Injective p) (n : ℕ+)
    (h : x.Represents (primeFieldPoint hZ (p n))) :
    Nonempty ((pull x.hom).obj (primeSkyscraperSum hZ p) ≅
      structureDerived x.space ⊞
        ((structureDerived x.space)⟦(n : ℤ)⟧ ⊞ (structureDerived x.space)⟦(n + 1 : ℤ)⟧)) := by
  have h₀ := (represents_primeFieldPoint_iff hZ (p n) x).1 h
  have := additive_smallEtaleDerivedModulePullback B _ hZ x.hom
  have := (pullPushAdj x.hom).leftAdjoint_preservesColimits
  obtain ⟨i⟩ := (pull x.hom).nonempty_obj_biprod_sigma_iso_biprod
    (structureDerived (specIntSpace hZ)) (primeSkyscraperSummand hZ p) n fun m hm ↦
      isZero_pull_primeSkyscraperSummand hZ p x m fun h₁ ↦ hm <| hp <| by
        have hn := (CharP.charP_iff_prime_eq_zero (R := x.carrier) Fact.out).2 h₀
        have hm := (CharP.charP_iff_prime_eq_zero (R := x.carrier) Fact.out).2 h₁
        exact CharP.eq x.carrier hm hn
  obtain ⟨j⟩ := nonempty_pull_primeSkyscraperSummand_iso hZ p x n h₀
  exact ⟨i ≪≫ biprod.mapIso (smallEtaleDerivedModulePullbackUnitIso x.hom) j⟩

/-! ### The cohomology of `K` -/

/-- The cohomology functors of the derived category of an algebraic space preserve coproducts
indexed by the positive integers. -/
theorem preservesColimitsOfShape_pnat_homologyFunctor {S : Scheme.{u}} {hS : B.Contains S}
    (X : AlgebraicSpaces B S hS) (j : ℤ) : PreservesColimitsOfShape (Discrete ℕ+)
      (DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) j) :=
  have : IsGrothendieckAbelian.{u} (Space.Modules.{u, u} B S hS X.1 X.2) :=
    Space.isGrothendieckAbelian_modules B S hS X.1 X.2
  Stacks.ShiftedSum.derivedHomology_preservesCoproducts
    (A := Space.Modules.{u, u} B S hS X.1 X.2) ℕ+ j

/-- The cohomology of `(t_n)_*𝒪[n]` in degree `j` is that of `(t_n)_*𝒪` in degree `n + j`. -/
def homologyPrimeSkyscraperSummandIso (n : ℕ+) (j : ℤ) :
    (DerivedCategory.homologyFunctor _ j).obj (primeSkyscraperSummand hZ p n) ≅
      (DerivedCategory.homologyFunctor _ (n + j)).obj ((push (primeFieldHom hZ (p n))).obj
        (structureDerived (primeFieldSpace hZ (p n)))) :=
  ((DerivedCategory.homologyFunctor _ 0).shiftIso (n : ℤ) j (n + j) rfl).app _

/-- The cohomology of `(t_n)_*𝒪[n]` vanishes in every degree other than `-n`. -/
theorem isZero_homology_primeSkyscraperSummand (n : ℕ+) (j : ℤ) (h : j ≠ -n) :
    IsZero ((DerivedCategory.homologyFunctor _ j).obj (primeSkyscraperSummand hZ p n)) := by
  obtain ⟨N, _, ⟨i⟩⟩ := exists_push_primeFieldHom_iso_single hZ (p n)
  exact (DerivedCategory.isZero_homology_singleFunctor_obj N (by lia)).of_iso
    (homologyPrimeSkyscraperSummandIso hZ p n j ≪≫
      (DerivedCategory.homologyFunctor _ (n + j)).mapIso i)

/-- The cohomology of `(t_n)_*𝒪[n]` in degree `-n` does not vanish. -/
theorem not_isZero_homology_primeSkyscraperSummand (n : ℕ+) :
    ¬ IsZero ((DerivedCategory.homologyFunctor _ (-n : ℤ)).obj
      (primeSkyscraperSummand hZ p n)) := by
  obtain ⟨N, hN, ⟨i⟩⟩ := exists_push_primeFieldHom_iso_single hZ (p n)
  intro h
  have h₁ := (h.of_iso (homologyPrimeSkyscraperSummandIso hZ p n (-n)).symm).of_iso
    ((DerivedCategory.homologyFunctor _ _).mapIso i.symm)
  rw [add_neg_cancel] at h₁
  exact hN (h₁.of_iso ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app N).symm)

/-- The cohomology of `K` in degree `-n`, `n ≥ 1`, is that of `(t_n)_*𝒪[n]`. -/
theorem nonempty_homology_primeSkyscraperSum_iso (n : ℕ+) :
    Nonempty ((DerivedCategory.homologyFunctor _ (-n : ℤ)).obj (primeSkyscraperSum hZ p) ≅
      (DerivedCategory.homologyFunctor _ (-n : ℤ)).obj (primeSkyscraperSummand hZ p n)) := by
  have := preservesColimitsOfShape_pnat_homologyFunctor (specIntSpace hZ) (-n : ℤ)
  obtain ⟨i⟩ := (DerivedCategory.homologyFunctor _ (-n : ℤ)).nonempty_obj_biprod_sigma_iso_biprod
    (structureDerived (specIntSpace hZ)) (primeSkyscraperSummand hZ p) n
    fun m hm ↦ isZero_homology_primeSkyscraperSummand hZ p m _ (by simpa using hm.symm)
  exact ⟨i ≪≫ (isoZeroBiprod (DerivedCategory.isZero_homology_singleFunctor_obj _ (by simp))).symm⟩

/-- The cohomology of `K` in a degree `j` other than the `-n`, `n ≥ 1`, is that of `𝒪`. -/
theorem nonempty_homology_primeSkyscraperSum_iso_of_forall_ne (j : ℤ) (h : ∀ n : ℕ+, j ≠ -n) :
    Nonempty ((DerivedCategory.homologyFunctor _ j).obj (primeSkyscraperSum hZ p) ≅
      (DerivedCategory.homologyFunctor _ j).obj (structureDerived (specIntSpace hZ))) :=
  have := preservesColimitsOfShape_pnat_homologyFunctor (specIntSpace hZ) j
  (DerivedCategory.homologyFunctor _ j).nonempty_obj_biprod_sigma_iso_of_isZero _ _
    fun n ↦ isZero_homology_primeSkyscraperSummand hZ p n _ (h n)

/-- The cohomology of `K` vanishes in positive degrees. -/
theorem isZero_homology_primeSkyscraperSum (j : ℤ) (h : 0 < j) :
    IsZero ((DerivedCategory.homologyFunctor _ j).obj (primeSkyscraperSum hZ p)) := by
  obtain ⟨i⟩ := nonempty_homology_primeSkyscraperSum_iso_of_forall_ne hZ p j fun n ↦ by lia
  exact (DerivedCategory.isZero_homology_singleFunctor_obj _ h.ne).of_iso i

/-- **`K` is not bounded below**: its cohomology in degree `-n` is nonzero for every `n ≥ 1`. -/
theorem not_isZero_homology_primeSkyscraperSum (n : ℕ+) :
    ¬ IsZero ((DerivedCategory.homologyFunctor _ (-n : ℤ)).obj (primeSkyscraperSum hZ p)) := by
  obtain ⟨i⟩ := nonempty_homology_primeSkyscraperSum_iso hZ p n
  exact fun h ↦ not_isZero_homology_primeSkyscraperSummand hZ p n (h.of_iso i.symm)

/-- `K` does not lie in `D^b_qc(Spec ℤ)`. -/
theorem not_dbqc_primeSkyscraperSum : ¬ Dbqc (specIntSpace hZ) (primeSkyscraperSum hZ p) := by
  rintro ⟨⟨⟨a, ha⟩, _⟩, _⟩
  exact not_isZero_homology_primeSkyscraperSum hZ p ⟨a.natAbs + 1, by lia⟩
    (ha _ (by simp only [PNat.mk_coe]; lia))

end Sum

end FourierMukai.BaseChange

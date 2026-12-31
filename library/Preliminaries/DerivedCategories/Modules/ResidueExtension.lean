/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.PID
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Preliminaries.CommutativeAlgebra.Module.HomQuotientPow

/-!
# The self-extension of the simple module over a discrete valuation ring

Let `R` be a discrete valuation ring with uniformizer `t`, let `F n = R ⧸ (t ^ n)`, and let `St : A
⥤ Mod R` be a functor from an abelian category with an exact fully faithful right adjoint `Sk`, for
instance the stalk of a sheaf at a closed point of a smooth curve and the skyscraper sheaf. The
extension `0 ⟶ F 1 ⟶ F 2 ⟶ F 1 ⟶ 0` gives a morphism `e : Sk (F 1) ⟶ Sk (F 1)⟦1⟧` in the derived
category of `A`. It is nonzero, it commutes with the endomorphisms of `Sk (F 1)`, and it is
annihilated by the morphisms between `Sk (F 1)` and the other indecomposable objects `X` of `A`
whose stalk is finite. Indeed, either the stalk of `X` is projective, or `X ≅ Sk (F (n + 2))`; in
the second case the morphisms factor through `Sk (F (n + 1))` by [CS12, Lemma 3.3], and two
consecutive morphisms of a triangle have composite zero. This is the argument of [CS12, proof of
Proposition 2.3].

## Main definitions

* `ModuleCat.residueShortComplex`: the short complex `F 1 ⟶ F 2 ⟶ F 1`.
* `DerivedCategory.residueExtension`: the morphism `e`.

## Main results

* `ModuleCat.projective_or_exists_retraction`: a finite module over a discrete valuation ring is
  projective or has a direct summand `F (n + 1)`.
* `DerivedCategory.projective_or_nonempty_iso`: the two cases for an indecomposable object.
* `DerivedCategory.residueExtension_ne_zero`, `DerivedCategory.comp_residueExtension`,
  `DerivedCategory.map_comp_residueExtension_eq_zero`,
  `DerivedCategory.residueExtension_comp_map_eq_zero`: the properties of `e`.

## References

* [CS12] A. Canonaco, P. Stellari, *Non-uniqueness of Fourier–Mukai kernels*, Lemma 3.3,
  Proposition 2.3.
-/

@[expose] public noncomputable section

universe w v u u'

open CategoryTheory Limits Ideal IsDiscreteValuationRing

namespace CategoryTheory

section Indecomposable

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A nonzero direct summand of an indecomposable object is isomorphic to it. -/
theorem Indecomposable.isIso_of_retraction {X Y : C} (hX : Indecomposable X) (hY : ¬ IsZero Y)
    {i : Y ⟶ X} {r : X ⟶ Y} (h : i ≫ r = 𝟙 Y) : IsIso i := by
  let S : ShortComplex C := ShortComplex.mk (kernel.ι r) r (by simp)
  have hS : S.Exact := S.exact_of_f_is_kernel (kernelIsKernel r)
  let s : S.Splitting := ShortComplex.Splitting.ofExactOfSection S hS i h inferInstance
  have hk : IsZero (kernel r) := (hX.2 _ _ s.isoBinaryBiproduct).resolve_right hY
  have : Mono r := Preadditive.mono_of_kernel_zero (hk.eq_of_src _ _)
  have : IsSplitEpi r := ⟨⟨i, h⟩⟩
  have : IsIso r := isIso_of_mono_of_isSplitEpi r
  rw [← IsIso.eq_comp_inv] at h
  rw [h]
  infer_instance

end Indecomposable

end CategoryTheory

open scoped DirectSum

namespace ModuleCat

/-- The module `R ⧸ (t ^ n)`, as an object of the category of `R`-modules.  An abbreviation, so that
the simplicity of a quotient by a maximal ideal applies. -/
abbrev quotientPow (R : Type u') [CommRing R] (t : R) (n : ℕ) : ModuleCat.{u'} R :=
  ModuleCat.of R (R ⧸ span {t ^ n})

section ShortComplex

variable {R : Type u'} [CommRing R] {t : R}

variable (R t) in
/-- The short complex `R ⧸ (t) ⟶ R ⧸ (t ^ 2) ⟶ R ⧸ (t)`. It is reducible, so that its terms are seen
to be these quotients. -/
@[simps]
abbrev residueShortComplex : ShortComplex (ModuleCat.{u'} R) where
  X₁ := quotientPow R t 1
  X₂ := quotientPow R t 2
  X₃ := quotientPow R t 1
  f := ModuleCat.ofHom (mulPow t 1)
  g := ModuleCat.ofHom (quotPow t 1)
  zero := ModuleCat.hom_ext (exact_mulPow_quotPow_one (t := t)).linearMap_comp_eq_zero

/-- For a non-zero-divisor `t` of `R`, the sequence $0\to R/(t)\to R/(t^2)\to R/(t)\to0$, whose
first map is the multiplication by `t` and whose second map is the projection, is exact. -/
theorem shortExact_residueShortComplex (ht : t ∈ nonZeroDivisors R) :
    (residueShortComplex R t).ShortExact where
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
    (exact_mulPow_quotPow_one (t := t))
  mono_f := (ModuleCat.mono_iff_injective _).2 (mulPow_injective 1 ht)
  epi_g := (ModuleCat.epi_iff_surjective _).2 (quotPow_surjective t 1)

/-- An endomorphism of `R ⧸ (t ^ n)` is the multiplication by an element of `R`. -/
theorem exists_eq_smul_id {n : ℕ} (f : quotientPow R t n ⟶ quotientPow R t n) :
    ∃ r : R, f = r • 𝟙 _ := by
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (f.hom (Submodule.Quotient.mk 1))
  refine ⟨r, ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext_ring ?_))⟩
  refine hr.symm.trans ((congr_arg Submodule.Quotient.mk (mul_one r).symm).trans ?_)
  exact Submodule.Quotient.mk_smul _ r (1 : R)

/-- The endomorphism of `R ⧸ (t) ⟶ R ⧸ (t ^ 2) ⟶ R ⧸ (t)` given by the multiplication by `r`. -/
def residueShortComplexSmul (r : R) : residueShortComplex R t ⟶ residueShortComplex R t :=
  ShortComplex.homMk (r • 𝟙 _) (r • 𝟙 _) (r • 𝟙 _)
    (by rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id])
    (by rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id])

end ShortComplex

section DiscreteValuationRing

variable {R : Type u'} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {t : R}

/-- **A finite module over a discrete valuation ring is projective, or it has a direct summand
`R ⧸ (t ^ (n + 1))`.** -/
theorem projective_or_exists_retraction (ht : Irreducible t) (M : ModuleCat.{u'} R)
    [Module.Finite R M] : Projective M ∨
      ∃ (n : ℕ) (s : quotientPow R t (n + 1) ⟶ M)
        (r : M ⟶ quotientPow R t (n + 1)), s ≫ r = 𝟙 _ := by
  classical
  obtain ⟨m, ι, _, p, hp, e, ⟨E⟩⟩ := Module.equiv_free_prod_directSum (R := R) (M := M)
  have hspan (i : ι) : span {p i ^ e i} = span {t ^ e i} :=
    span_singleton_eq_span_singleton.2
      ((IsDiscreteValuationRing.associated_of_irreducible R (hp i) ht).pow_pow)
  by_cases h : ∃ i, e i ≠ 0
  · obtain ⟨i, hi⟩ := h
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hi
    let q : (R ⧸ span {t ^ (n + 1)}) ≃ₗ[R] R ⧸ Submodule.span R {p i ^ e i} :=
      Submodule.quotEquivOfEq _ _ (by rw [← Nat.succ_eq_add_one, ← hn]; exact (hspan i).symm)
    refine .inr ⟨n, ModuleCat.ofHom (E.symm.toLinearMap ∘ₗ LinearMap.inr R _ _ ∘ₗ
      DirectSum.lof R ι (fun i ↦ R ⧸ Submodule.span R {p i ^ e i}) i ∘ₗ q.toLinearMap),
      ModuleCat.ofHom (q.symm.toLinearMap ∘ₗ DirectSum.component R ι
        (fun i ↦ R ⧸ Submodule.span R {p i ^ e i}) i ∘ₗ LinearMap.snd R _ _ ∘ₗ E.toLinearMap), ?_⟩
    ext
    simp
  · push Not at h
    have (i : ι) : Subsingleton (R ⧸ Submodule.span R {p i ^ e i}) := by
      rw [Submodule.Quotient.subsingleton_iff, h i, pow_zero]
      exact Ideal.span_singleton_one
    have := Module.Projective.of_equiv E.symm
    exact .inl ((IsProjective.iff_projective (R := R) M).1 this)

/-- The projection `R ⧸ (t ^ 2) ⟶ R ⧸ (t)` has no section: a linear map `R ⧸ (t) ⟶ R ⧸ (t ^ 2)`
factors through the injection, the multiplication by `t` ([CS12, Lemma 3.3]). -/
theorem residueShortComplex_comp_g_ne_id (ht : Irreducible t)
    (s : quotientPow R t 1 ⟶ quotientPow R t 2) : s ≫ (residueShortComplex R t).g ≠ 𝟙 _ := by
  intro h
  obtain ⟨g, hg⟩ := exists_mulPow_comp_eq ht le_rfl s.hom
  have h₀ : 𝟙 (quotientPow R t 1) = 0 := by
    rw [← h, show s = ModuleCat.ofHom g ≫ (residueShortComplex R t).f from
      ModuleCat.hom_ext hg.symm, Category.assoc, (residueShortComplex R t).zero, comp_zero]
  have h₁ := ModuleCat.isZero_iff_subsingleton.1 ((IsZero.iff_id_eq_zero _).2 h₀)
  exact ht.not_isUnit ((isUnit_pow_succ_iff (n := 0)).1 (span_singleton_eq_top.1
    (Submodule.Quotient.subsingleton_iff.1 h₁)))

omit [IsDiscreteValuationRing R] in
/-- A linear map from `R ⧸ (t ^ n)` to a projective module is zero. -/
theorem hom_eq_zero_of_projective (ht : t ≠ 0) {n : ℕ} {M : ModuleCat.{u'} R} [Projective M]
    (f : quotientPow R t n ⟶ M) : f = 0 := by
  have h : t ^ n • f.hom (Submodule.Quotient.mk 1) = 0 := by
    rw [← map_smul, ← Submodule.Quotient.mk_smul,
      (Submodule.Quotient.mk_eq_zero _).2 (mem_span_singleton.2 (by simp)), map_zero]
  exact ModuleCat.hom_ext (Submodule.linearMap_qext _
    (LinearMap.ext_ring ((smul_eq_zero.1 h).resolve_left (pow_ne_zero n ht))))

end DiscreteValuationRing

end ModuleCat

namespace DerivedCategory

open ModuleCat

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A] {R : Type u'}
  [CommRing R] {t : R} {St : A ⥤ ModuleCat.{u'} R} {Sk : ModuleCat.{u'} R ⥤ A}

section

variable (ht : t ∈ nonZeroDivisors R) (Sk) [PreservesFiniteLimits Sk] [PreservesFiniteColimits Sk]

/-- **The class of the extension `0 ⟶ Sk (R ⧸ (t)) ⟶ Sk (R ⧸ (t ^ 2)) ⟶ Sk (R ⧸ (t)) ⟶ 0`**, for an
exact functor `Sk` from the category of `R`-modules, as a morphism in the derived category. -/
def residueExtension : (singleFunctor A 0).obj (Sk.obj (quotientPow R t 1)) ⟶
    ((singleFunctor A 0).obj (Sk.obj (quotientPow R t 1)))⟦(1 : ℤ)⟧ :=
  ((shortExact_residueShortComplex ht).map_of_exact Sk).singleδ

/-- Let `t` be a non-zero-divisor of `R` and $\mathrm{Sk}$ an exact functor on the category of
`R`-modules. The class of the extension
$0\to\mathrm{Sk}(R/(t))\to\mathrm{Sk}(R/(t^2))\to\mathrm{Sk}(R/(t))\to0$ becomes zero after
composition with the projection $\mathrm{Sk}(R/(t^2))\to\mathrm{Sk}(R/(t))$ on its source. -/
theorem map_comp_residueExtension :
    (singleFunctor A 0).map (Sk.map (residueShortComplex R t).g) ≫ residueExtension Sk ht = 0 :=
  Pretriangulated.comp_distTriang_mor_zero₂₃ _
    ((shortExact_residueShortComplex ht).map_of_exact Sk).singleTriangle_distinguished

/-- Let `t` be a non-zero-divisor of `R` and $\mathrm{Sk}$ an exact functor on the category of
`R`-modules. The class of the extension
$0\to\mathrm{Sk}(R/(t))\to\mathrm{Sk}(R/(t^2))\to\mathrm{Sk}(R/(t))\to0$ becomes zero after
composition with the shift of the inclusion $\mathrm{Sk}(R/(t))\to\mathrm{Sk}(R/(t^2))$ on its
target. -/
theorem residueExtension_comp_map :
    residueExtension Sk ht ≫
      ((singleFunctor A 0).map (Sk.map (residueShortComplex R t).f))⟦(1 : ℤ)⟧' = 0 :=
  Pretriangulated.comp_distTriang_mor_zero₃₁ _
    ((shortExact_residueShortComplex ht).map_of_exact Sk).singleTriangle_distinguished

variable [Sk.Full]

omit [PreservesFiniteLimits Sk] [PreservesFiniteColimits Sk] in
/-- The endomorphisms of `Sk (R ⧸ (t))` commute, for a full functor `Sk`: they are the
multiplications by the elements of `R`. -/
theorem comp_comm_quotientPow_one (f g : (singleFunctor A 0).obj (Sk.obj (quotientPow R t 1)) ⟶
    (singleFunctor A 0).obj (Sk.obj (quotientPow R t 1))) : f ≫ g = g ≫ f := by
  obtain ⟨f, rfl⟩ := (singleFunctor A 0).map_surjective f
  obtain ⟨f, rfl⟩ := Sk.map_surjective f
  obtain ⟨g, rfl⟩ := (singleFunctor A 0).map_surjective g
  obtain ⟨g, rfl⟩ := Sk.map_surjective g
  obtain ⟨r, hr⟩ := exists_eq_smul_id f
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, hr,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

/-- The extension commutes with the endomorphisms of `Sk (R ⧸ (t))`. -/
theorem comp_residueExtension
    (f : (singleFunctor A 0).obj (Sk.obj (quotientPow R t 1)) ⟶
      (singleFunctor A 0).obj (Sk.obj (quotientPow R t 1))) :
    f ≫ residueExtension Sk ht = residueExtension Sk ht ≫ f⟦(1 : ℤ)⟧' := by
  obtain ⟨f, rfl⟩ := (singleFunctor A 0).map_surjective f
  obtain ⟨f, rfl⟩ := Sk.map_surjective f
  obtain ⟨r, hf⟩ : ∃ r : R, f = (residueShortComplexSmul r).τ₁ := exists_eq_smul_id f
  have hS := (shortExact_residueShortComplex ht).map_of_exact Sk
  have h := (ShortComplex.ShortExact.singleTriangle.map hS hS
    (Sk.mapShortComplex.map (residueShortComplexSmul r))).comm₃
  rw [hf]
  exact h.symm

/-- Every multiple of the extension commutes with the endomorphisms of `Sk (R ⧸ (t))`. -/
theorem comp_comp_residueExtension
    (a f : (singleFunctor A 0).obj (Sk.obj (quotientPow R t 1)) ⟶
      (singleFunctor A 0).obj (Sk.obj (quotientPow R t 1))) :
    f ≫ a ≫ residueExtension Sk ht = (a ≫ residueExtension Sk ht) ≫ f⟦(1 : ℤ)⟧' := by
  rw [← Category.assoc, comp_comm_quotientPow_one, Category.assoc, comp_residueExtension,
    Category.assoc]

end

variable [IsDomain R]

section

variable [IsDiscreteValuationRing R] (ht : Irreducible t) (Sk) [PreservesFiniteLimits Sk]
  [PreservesFiniteColimits Sk] [Sk.Full]

/-- **The extension is not split.** -/
theorem residueExtension_ne_zero [Sk.Faithful] :
    residueExtension Sk (mem_nonZeroDivisors_of_ne_zero ht.ne_zero) ≠ 0 := by
  intro h
  obtain ⟨s, hs⟩ := Pretriangulated.Triangle.coyoneda_exact₃ _
    ((shortExact_residueShortComplex (mem_nonZeroDivisors_of_ne_zero ht.ne_zero)).map_of_exact
      Sk).singleTriangle_distinguished (𝟙 _) ((Category.id_comp _).trans h)
  obtain ⟨s, rfl⟩ := (singleFunctor A 0).map_surjective s
  obtain ⟨s, rfl⟩ := Sk.map_surjective s
  refine residueShortComplex_comp_g_ne_id ht s (Sk.map_injective
    ((singleFunctor A 0).map_injective ?_))
  rw [Sk.map_comp, Functor.map_comp, Sk.map_id, CategoryTheory.Functor.map_id]
  exact hs.symm

/-- **The extension is annihilated by the morphisms `Sk (R ⧸ (t ^ (n + 2))) ⟶ Sk (R ⧸ (t))`.** -/
theorem map_quotientPow_comp_residueExtension (n : ℕ)
    (f : quotientPow R t (n + 2) ⟶ quotientPow R t 1) :
    (singleFunctor A 0).map (Sk.map f) ≫
      residueExtension Sk (mem_nonZeroDivisors_of_ne_zero ht.ne_zero) = 0 := by
  induction n with
  | zero =>
    obtain ⟨g, hg⟩ := exists_comp_quotPow_eq ht le_rfl f.hom
    rw [show f = (residueShortComplex R t).g ≫ ModuleCat.ofHom g from ModuleCat.hom_ext hg.symm,
      Sk.map_comp, Functor.map_comp, Category.assoc, comp_residueExtension,
      reassoc_of% map_comp_residueExtension, zero_comp]
  | succ n ih =>
    obtain ⟨g, hg⟩ := exists_comp_quotPow_eq ht (show 1 ≤ n + 2 by lia) f.hom
    rw [show f = ModuleCat.ofHom (quotPow t (n + 2)) ≫ ModuleCat.ofHom g from
      ModuleCat.hom_ext hg.symm, Sk.map_comp, Functor.map_comp, Category.assoc, ih, comp_zero]

/-- **The extension is annihilated by the morphisms `Sk (R ⧸ (t)) ⟶ Sk (R ⧸ (t ^ (n + 2)))`.** -/
theorem residueExtension_comp_map_quotientPow (n : ℕ)
    (f : quotientPow R t 1 ⟶ quotientPow R t (n + 2)) :
    residueExtension Sk (mem_nonZeroDivisors_of_ne_zero ht.ne_zero) ≫
      ((singleFunctor A 0).map (Sk.map f))⟦(1 : ℤ)⟧' = 0 := by
  induction n with
  | zero =>
    obtain ⟨g, hg⟩ := exists_mulPow_comp_eq ht le_rfl f.hom
    rw [show f = ModuleCat.ofHom g ≫ (residueShortComplex R t).f from ModuleCat.hom_ext hg.symm,
      Sk.map_comp, Functor.map_comp, Functor.map_comp, ← Category.assoc, ← comp_residueExtension,
      Category.assoc, residueExtension_comp_map, comp_zero]
  | succ n ih =>
    obtain ⟨g, hg⟩ := exists_mulPow_comp_eq ht (show 1 ≤ n + 2 by lia) f.hom
    rw [show f = ModuleCat.ofHom g ≫ ModuleCat.ofHom (mulPow t (n + 2)) from
      ModuleCat.hom_ext hg.symm, Sk.map_comp, Functor.map_comp, Functor.map_comp,
      ← Category.assoc, ih, zero_comp]

end

variable (adj : St ⊣ Sk) [IsIso adj.counit]

omit [HasDerivedCategory.{w} A] in
include adj in
/-- **Let `X` be an indecomposable object with finite stalk such that every linear map
`R ⧸ (t ^ (n + 1)) ⟶ St X` comes from a morphism `Sk (R ⧸ (t ^ (n + 1))) ⟶ X`.  Then the stalk of
`X` is projective, or `X ≅ Sk (R ⧸ (t ^ (n + 1)))` for some `n`.** -/
theorem projective_or_nonempty_iso [IsDiscreteValuationRing R] (ht : Irreducible t) {X : A}
    (hX : Indecomposable X) [Module.Finite R (St.obj X)]
    (hlift : ∀ (n : ℕ) (s : quotientPow R t (n + 1) ⟶ St.obj X),
      ∃ s' : Sk.obj (quotientPow R t (n + 1)) ⟶ X, St.map s' = adj.counit.app _ ≫ s) :
    Projective (St.obj X) ∨ ∃ n : ℕ, Nonempty (Sk.obj (quotientPow R t (n + 1)) ≅ X) := by
  refine (projective_or_exists_retraction ht (St.obj X)).imp_right
    fun ⟨n, s, r, h⟩ ↦ ⟨n, ?_⟩
  obtain ⟨s', hs'⟩ := hlift n s
  have h' : s' ≫ adj.homEquiv _ _ r = 𝟙 _ := by
    refine (adj.homEquiv _ _).symm.injective ?_
    rw [adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply, hs', Category.assoc, h,
      adj.homEquiv_counit, St.map_id, Category.id_comp]
    exact Category.comp_id _
  have hne : ¬ IsZero (Sk.obj (quotientPow R t (n + 1))) := by
    have : St.PreservesZeroMorphisms :=
      have := adj.isLeftAdjoint
      inferInstance
    intro h0
    have h₁ : IsZero (quotientPow R t (n + 1)) :=
      (St.map_isZero h0).of_iso (asIso (adj.counit.app _)).symm
    have h₂ := (ModuleCat.isZero_iff_subsingleton).1 h₁
    exact ht.not_isUnit ((isUnit_pow_succ_iff).1 (span_singleton_eq_top.1
      (Submodule.Quotient.subsingleton_iff.1 h₂)))
  have := hX.isIso_of_retraction hne h'
  exact ⟨asIso s'⟩

variable [PreservesFiniteLimits Sk] [PreservesFiniteColimits Sk]
  [IsDiscreteValuationRing R]

include adj in
/-- **The extension is annihilated by the morphisms from an object `X`** whose stalk is projective
or which is isomorphic to `Sk (R ⧸ (t ^ (n + 1)))` for some `n`, if `X` is not isomorphic to
`Sk (R ⧸ (t))`. -/
theorem map_comp_residueExtension_eq_zero (ht : Irreducible t) {X : A}
    (hX : Projective (St.obj X) ∨ ∃ n : ℕ, Nonempty (Sk.obj (quotientPow R t (n + 1)) ≅ X))
    (hne : IsEmpty (X ≅ Sk.obj (quotientPow R t 1))) (f : X ⟶ Sk.obj (quotientPow R t 1)) :
    (singleFunctor A 0).map f ≫
      residueExtension Sk (mem_nonZeroDivisors_of_ne_zero ht.ne_zero) = 0 := by
  have := adj.fullyFaithfulROfIsIsoCounit.full
  rcases hX with hX | ⟨n, ⟨e⟩⟩
  · have := (shortExact_residueShortComplex (mem_nonZeroDivisors_of_ne_zero ht.ne_zero)).epi_g
    obtain ⟨g, hg⟩ := Projective.factors ((adj.homEquiv _ _).symm f) (residueShortComplex R t).g
    have hf : adj.homEquiv _ _ g ≫ Sk.map (residueShortComplex R t).g = f :=
      (adj.homEquiv_naturality_right _ _).symm.trans
        ((congr_arg _ hg).trans ((adj.homEquiv _ _).apply_symm_apply f))
    rw [← hf, Functor.map_comp, Category.assoc, map_comp_residueExtension, comp_zero]
  · rcases n with - | n
    · exact hne.elim e.symm
    · rw [← cancel_epi ((singleFunctor A 0).map e.hom), comp_zero, ← Functor.map_comp_assoc,
        ← Sk.map_preimage (e.hom ≫ f)]
      exact map_quotientPow_comp_residueExtension Sk ht n _

include adj in
/-- **The extension is annihilated by the morphisms to an object `X`** whose stalk is projective or
which is isomorphic to `Sk (R ⧸ (t ^ (n + 1)))` for some `n`, if `X` is not isomorphic to
`Sk (R ⧸ (t))` and a morphism `Sk (R ⧸ (t)) ⟶ X` that is zero on stalks is zero. -/
theorem residueExtension_comp_map_eq_zero (ht : Irreducible t) {X : A}
    (hX : Projective (St.obj X) ∨ ∃ n : ℕ, Nonempty (Sk.obj (quotientPow R t (n + 1)) ≅ X))
    (hfaith : ∀ f : Sk.obj (quotientPow R t 1) ⟶ X, St.map f = 0 → f = 0)
    (hne : IsEmpty (X ≅ Sk.obj (quotientPow R t 1))) (f : Sk.obj (quotientPow R t 1) ⟶ X) :
    residueExtension Sk (mem_nonZeroDivisors_of_ne_zero ht.ne_zero) ≫
      ((singleFunctor A 0).map f)⟦(1 : ℤ)⟧' = 0 := by
  have := adj.fullyFaithfulROfIsIsoCounit.full
  rcases hX with hX | ⟨n, ⟨e⟩⟩
  · have hφ : inv (adj.counit.app _) ≫ St.map f = 0 := hom_eq_zero_of_projective ht.ne_zero _
    have hf : f = 0 := hfaith f (by rwa [IsIso.inv_comp_eq, comp_zero] at hφ)
    subst hf
    rw [Functor.map_zero, Functor.map_zero, comp_zero]
  · rcases n with - | n
    · exact hne.elim e.symm
    · rw [← cancel_mono (((singleFunctor A 0).map e.inv)⟦(1 : ℤ)⟧'), zero_comp, Category.assoc,
        ← Functor.map_comp, ← Functor.map_comp, ← Sk.map_preimage (f ≫ e.inv)]
      exact residueExtension_comp_map_quotientPow Sk ht n _

end DerivedCategory

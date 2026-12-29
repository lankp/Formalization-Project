/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/Ext/Basic/YonedaClassMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Data.Int.Interval
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegreeHom
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import Preliminaries.DerivedCategories.Elementary
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtAndYonedaExtensions

/-!
# The class map of Yoneda extensions

This file cuts and splices Yoneda extensions in an abelian category `𝒜`, and constructs the
class map from Yoneda extensions to `Ext` groups.

## Main results

* `CategoryTheory.Abelian.extClassMap`: the class map `δ`, sending a degree `n + 1` Yoneda
  extension of `B` by `A` to an element of `Ext^{n + 1}_𝒜(B, A)`. It is the unique map which in
  degree `1` is `CategoryTheory.ShortComplex.ShortExact.extClass` and is multiplicative for
  splicing (`CategoryTheory.Abelian.isExtClassMap_extClassMap`,
  `CategoryTheory.Abelian.eq_of_isExtClassMap`), it is surjective
  (`CategoryTheory.Abelian.surjective_extClassMap`), and two Yoneda extensions are equivalent
  exactly when they have the same class (`CategoryTheory.Abelian.extClassMap_eq_of_equivalent`,
  `CategoryTheory.Abelian.equivalent_of_extClassMap_eq`).

## Implementation notes

The class map of Yoneda extensions is not constructed by the recipe `δ(E) = f s⁻¹` of the
source, which needs the complex of `E` together with its quasi-isomorphism to `B[0]` and its map
to `A[i]`. It is characterised instead inside the theory of `Ext` groups: in degree `1` it is
`CategoryTheory.ShortComplex.ShortExact.extClass`, and it is multiplicative for splicing at the
left end. These two properties determine it, because every extension of degree at least `2` can
be cut at its left end, so the theorem can assert uniqueness; the map they characterise is built
here by recursion on the degree along those very cuts.

The source's own class `δ(E) = f s⁻¹` is constructed in
`StacksFrontier.Algebra.Homology.DerivedCategory.Ext.Basic.YonedaComplexClass` as
`CategoryTheory.Abelian.YonedaExtension.yonedaClass`, which is shown there to be the class map
of this file up to the sign `(-1)^{i(i + 1)/2}`, and the source's lemma is stated there for it.

## References

* [Stacks Project 06XU](https://stacks.math.columbia.edu/tag/06XU)
-/

@[expose] public section

universe w' w v u

namespace CategoryTheory

namespace Abelian

open Limits ComposableArrows

/-! ### Cutting and splicing Yoneda extensions -/

section

variable {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜]

/-- The differential `d^m` of a cochain complex which vanishes in degree `m - 1` and is exact
in degree `m` is a monomorphism. -/
private lemma mono_d_of_exactAt {L : CochainComplex 𝒜 ℤ} {m : ℤ}
    (hm : IsZero (L.X (m - 1))) (hL : L.ExactAt m) : Mono (L.d m (m + 1)) :=
  (ShortComplex.exact_iff_mono _ (hm.eq_of_src _ 0)).1
    ((HomologicalComplex.exactAt_iff' L (m - 1) m (m + 1) (by simp) (by simp)).1 hL)

/-- A null-homotopic morphism of cochain complexes is zero in the derived category. -/
private lemma Q_map_eq_zero_of_homotopy [HasDerivedCategory.{w} 𝒜] {K L : CochainComplex 𝒜 ℤ}
    {f : K ⟶ L} (H : Homotopy f 0) : DerivedCategory.Q.map f = 0 := by
  rw [← cancel_epi ((DerivedCategory.quotientCompQhIso 𝒜).hom.app K),
    ← DerivedCategory.quotientCompQhIso_hom_naturality,
    (HomotopyCategory.quotient_map_eq_zero_iff f).2 ⟨H⟩, Functor.map_zero, zero_comp, comp_zero]

/-- **Killing a morphism to a complex concentrated in one degree.** Let `L` be a cochain
complex whose differential `d^m` is a monomorphism and let `g : L ⟶ A[-m]` be a morphism to the
complex with `A` in degree `m`. Then `A` embeds into the pushout `Z = (L^{m + 1} ⊕ A)/L^m` of
`d^m` along `g^m`, and the composite `L ⟶ A[-m] ⟶ Z[-m]` is null-homotopic, the homotopy being
the other map `L^{m + 1} ⟶ Z` of the pushout. -/
private lemma exists_mono_nonempty_homotopy {L : CochainComplex 𝒜 ℤ} {m : ℤ} {A : 𝒜}
    [Mono (L.d m (m + 1))]
    (g : L ⟶ (HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) m).obj A) :
    ∃ (Z : 𝒜) (ι : A ⟶ Z) (_ : Mono ι),
      Nonempty (Homotopy (g ≫ (HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) m).map ι) 0) := by
  set γ : L.X m ⟶ A :=
    g.f m ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) m A).hom with hγ
  refine ⟨pushout (L.d m (m + 1)) γ, pushout.inr _ _, inferInstance, ?_⟩
  set h : ∀ (i j : ℤ), (ComplexShape.up ℤ).Rel j i →
      (L.X i ⟶ ((HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) m).obj
        (pushout (L.d m (m + 1)) γ)).X j) := fun i j hij =>
    if hj : j = m then
      (L.XIsoOfEq (show i = m + 1 by simp only [ComplexShape.up_Rel] at hij; omega)).hom ≫
        pushout.inl _ _ ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) m
            (pushout (L.d m (m + 1)) γ)).inv ≫
          (((HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) m).obj
            (pushout (L.d m (m + 1)) γ)).XIsoOfEq hj.symm).hom
    else 0 with hh
  have key : g ≫ (HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) m).map
      (pushout.inr (L.d m (m + 1)) γ) = Homotopy.nullHomotopicMap' h := by
    refine HomologicalComplex.hom_ext _ _ fun i => ?_
    rw [Homotopy.nullHomotopicMap'_f (k₂ := i - 1) (k₀ := i + 1) (by simp) (by simp)]
    by_cases hi : i = m
    · subst hi
      rw [hh]
      simp only [dite_eq_right (show ¬ (i - 1 = i) by omega), HomologicalComplex.single_obj_d,
        comp_zero, add_zero, HomologicalComplex.single_map_f_self, HomologicalComplex.comp_f,
        dite_true, HomologicalComplex.XIsoOfEq, eqToIso_refl, Iso.refl_hom, Category.id_comp,
        ← Category.assoc]
      rw [← hγ, pushout.condition, Category.comp_id]
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) m _ i hi).eq_of_tgt _ _
  exact ⟨key ▸ Homotopy.nullHomotopy' h⟩

/-- Exactness of a sequence of composable arrows is inherited by a quotient sequence: if
`ψ : F ⟶ T` is epimorphic in every degree and an isomorphism in every degree but the first,
then `T` is exact as soon as `F` is. -/
private lemma exact_of_epi_of_isIso {n : ℕ} {F T : ComposableArrows 𝒜 n} (ψ : F ⟶ T)
    (hF : F.Exact) (hepi : ∀ (i : ℕ) (hi : i ≤ n), Epi (app' ψ i hi))
    (hiso : ∀ (i : ℕ) (_ : 1 ≤ i) (hi : i ≤ n), IsIso (app' ψ i hi)) : T.Exact := by
  have hc : T.IsComplex := by
    refine IsComplex.mk fun i hi => ?_
    have hi' : i ≤ n := by omega
    have he := hepi i hi'
    rw [← cancel_epi (app' ψ i hi'), comp_zero, ← Category.assoc,
      ← naturality' ψ i (i + 1) (by omega) (by omega), Category.assoc,
      ← naturality' ψ (i + 1) (i + 2) (by omega) (by omega), ← Category.assoc,
      hF.toIsComplex.zero i hi, zero_comp]
  refine Exact.mk hc fun i hi => ?_
  have h1 : Epi (scMap ψ hF.toIsComplex hc i hi).τ₁ := hepi i (by omega)
  have h2 : IsIso (scMap ψ hF.toIsComplex hc i hi).τ₂ := hiso (i + 1) (by omega) (by omega)
  have h3 : IsIso (scMap ψ hF.toIsComplex hc i hi).τ₃ := hiso (i + 2) (by omega) (by omega)
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
    (scMap ψ hF.toIsComplex hc i hi)).1 (hF.exact i hi)

/-- Exactness of a two-term sequence is unchanged by factoring its first map through an
epimorphism: if `u ≫ v = t` with `u` an epimorphism, then `X → Z → W` is exact if and only if
`Y → Z → W` is. The two complex conditions `t ≫ w = 0` and `v ≫ w = 0` are themselves
equivalent, again because `u` is an epimorphism, so neither is a hypothesis. -/
private lemma exact₂_iff_of_epi_fac {X Y Z W : 𝒜} {u : X ⟶ Y} [Epi u] {v : Y ⟶ Z} {t : X ⟶ Z}
    (ht : u ≫ v = t) (w : Z ⟶ W) : (mk₂ t w).Exact ↔ (mk₂ v w).Exact := by
  have key : ∀ (h₁ : t ≫ w = 0) (h₂ : v ≫ w = 0),
      (ShortComplex.mk t w h₁).Exact ↔ (ShortComplex.mk v w h₂).Exact := fun h₁ h₂ =>
    ShortComplex.exact_iff_of_epi_of_isIso_of_mono ⟨u, 𝟙 _, 𝟙 _, by simpa using ht, by simp⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h₁ : t ≫ w = 0 := h.toIsComplex.zero 0
    have h₂ : v ≫ w = 0 := (cancel_epi u).1 (by rw [← Category.assoc, ht, h₁, comp_zero])
    exact exact₂_mk _ h₂
      ((key h₁ h₂).1 ((ShortComplex.exact_iff_exact_toComposableArrows _).2 h))
  · have h₂ : v ≫ w = 0 := h.toIsComplex.zero 0
    have h₁ : t ≫ w = 0 := by rw [← ht, Category.assoc, h₂, comp_zero]
    exact exact₂_mk _ h₁
      ((key h₁ h₂).2 ((ShortComplex.exact_iff_exact_toComposableArrows _).2 h))

variable {B A : 𝒜}

/-- The two maps of a degree `1` Yoneda extension compose to zero. -/
public lemma comp_g_eq_zero (E : YonedaExtension B A 0) : E.f ≫ E.g = 0 :=
  E.exact_g.toIsComplex.zero 0

/-- A degree `1` Yoneda extension is a short exact sequence `0 → A → Z₀ → B → 0`. -/
private lemma shortExact_zero (E : YonedaExtension B A 0) :
    (ShortComplex.mk E.f E.g (comp_g_eq_zero E)).ShortExact where
  exact := (ShortComplex.exact_iff_exact_toComposableArrows _).2 E.exact_g

/-- The map `coker(A ⟶ Z_n) ⟶ Z_{n - 1}` through which the map `Z_n ⟶ Z_{n - 1}` of a Yoneda
extension of degree at least `2` factors. -/
private noncomputable def cutMap {n : ℕ} (E : YonedaExtension B A (n + 1)) :
    cokernel E.f ⟶ E.Z.δ₀.left :=
  cokernel.desc E.f (E.Z.map' 0 1) (E.exact.toIsComplex.zero 0)

private lemma π_comp_cutMap {n : ℕ} (E : YonedaExtension B A (n + 1)) :
    cokernel.π E.f ≫ cutMap E = E.Z.map' 0 1 :=
  cokernel.π_desc _ _ _

private lemma mono_cutMap {n : ℕ} (E : YonedaExtension B A (n + 1)) : Mono (cutMap E) :=
  (E.exact.exact' 0 1 2).mono_cokernelDesc

set_option backward.isDefEq.respectTransparency false in
/-- The comparison map from the middle terms `Z_{n + 1} → ⋯ → Z_0` of a Yoneda extension `E` of
degree `n + 2` to the sequence `coker(A ⟶ Z_{n + 1}) → Z_n → ⋯ → Z_0` obtained by cutting `E`
at its left end: it is `Z_{n + 1} ↠ coker(A ⟶ Z_{n + 1})` in the first degree and the identity
in the others. -/
private noncomputable def cutHom {n : ℕ} (E : YonedaExtension B A (n + 1)) :
    E.Z ⟶ E.Z.δ₀.precomp (cutMap E) :=
  homMkSucc (cokernel.π E.f) (𝟙 E.Z.δ₀) ((Category.comp_id _).trans (π_comp_cutMap E).symm)

private lemma cutHom_app_zero {n : ℕ} (E : YonedaExtension B A (n + 1)) (h : 0 ≤ n + 1) :
    app' (cutHom E) 0 h = cokernel.π E.f := rfl

private lemma cutHom_app_succ {n : ℕ} (E : YonedaExtension B A (n + 1)) (i : ℕ)
    (hi : i + 1 ≤ n + 1) : app' (cutHom E) (i + 1) hi = 𝟙 _ := rfl

set_option backward.isDefEq.respectTransparency false in
private lemma epi_cutHom_app {n : ℕ} (E : YonedaExtension B A (n + 1)) (i : ℕ) (hi : i ≤ n + 1) :
    Epi (app' (cutHom E) i hi) := by
  obtain _ | j := i
  · rw [cutHom_app_zero]; infer_instance
  · rw [cutHom_app_succ]; exact IsIso.epi_of_iso _

set_option backward.isDefEq.respectTransparency false in
private lemma isIso_cutHom_app {n : ℕ} (E : YonedaExtension B A (n + 1)) (i : ℕ) (_ : 1 ≤ i)
    (hi : i ≤ n + 1) : IsIso (app' (cutHom E) i hi) := by
  obtain _ | j := i
  · omega
  · rw [cutHom_app_succ]; exact IsIso.id _

private lemma cut_exact {n : ℕ} (E : YonedaExtension B A (n + 1)) :
    (E.Z.δ₀.precomp (cutMap E)).Exact :=
  exact_of_epi_of_isIso (cutHom E) E.exact.δ₀ (epi_cutHom_app E) (isIso_cutHom_app E)

set_option backward.isDefEq.respectTransparency false in
private lemma cut_exact_g {n : ℕ} (E : YonedaExtension B A (n + 1)) :
    (mk₂ ((E.Z.δ₀.precomp (cutMap E)).map' n (n + 1)) E.g).Exact := by
  have hnn : n ≤ n + 1 := by omega
  have hn := epi_cutHom_app E n hnn
  have hnat : app' (cutHom E) n hnn ≫ (E.Z.δ₀.precomp (cutMap E)).map' n (n + 1) =
      E.Z.map' n (n + 1) := by
    rw [← naturality' (cutHom E) n (n + 1) (by omega) (by omega), cutHom_app_succ E n (by omega),
      Category.comp_id]
  exact (exact₂_iff_of_epi_fac hnat E.g).1 E.exact_g

set_option backward.isDefEq.respectTransparency false in
/-- **Cutting a Yoneda extension at its left end.** A Yoneda extension
`E : 0 → A → Z_{n + 1} → Z_n → ⋯ → Z_0 → B → 0` of degree `n + 2` gives a Yoneda extension
`0 → coker(A ⟶ Z_{n + 1}) → Z_n → ⋯ → Z_0 → B → 0` of `B` by `coker(A ⟶ Z_{n + 1})` of degree
`n + 1`: the map from the cokernel is a monomorphism because `E` is exact at `Z_{n + 1}`, and
exactness of the shorter sequence follows from that of `E` because `Z_{n + 1}` maps onto the
cokernel. Together with the short exact sequence `shortExact_cut`, it recovers `E`. -/
private noncomputable def cut {n : ℕ} (E : YonedaExtension B A (n + 1)) :
    YonedaExtension B (cokernel E.f) n where
  Z := E.Z.δ₀
  f := cutMap E
  g := E.g
  mono_f := mono_cutMap E
  exact := cut_exact E
  exact_g := cut_exact_g E

private lemma cut_f {n : ℕ} (E : YonedaExtension B A (n + 1)) : (cut E).f = cutMap E := rfl

private lemma cut_g {n : ℕ} (E : YonedaExtension B A (n + 1)) : (cut E).g = E.g := rfl

set_option backward.isDefEq.respectTransparency false in
private lemma π_comp_cut_f {n : ℕ} (E : YonedaExtension B A (n + 1)) :
    cokernel.π E.f ≫ (cut E).f = E.Z.map' 0 1 :=
  π_comp_cutMap E

/-- The short exact sequence `0 → A → Z_{n + 1} → coker(A ⟶ Z_{n + 1}) → 0` at the left end of
a Yoneda extension of degree at least `2`. -/
private lemma shortExact_cut {n : ℕ} (E : YonedaExtension B A (n + 1)) :
    (ShortComplex.mk E.f (cokernel.π E.f) (cokernel.condition E.f)).ShortExact where
  exact := ShortComplex.exact_cokernel E.f

set_option backward.isDefEq.respectTransparency false in
/-- Every degree `n + 2` Yoneda extension `E` of `B` by `A` can be cut at its left end: the
cokernel `C` of `E.f` gives a short exact sequence `0 → A → Z_{n + 1} → C → 0`, and the
remaining terms of `E`, with the induced map from `C`, form a degree `n + 1` Yoneda extension
of `B` by `C`. -/
lemma exists_cut {n : ℕ} (E : YonedaExtension B A (n + 1)) :
    ∃ (C : 𝒜) (E' : YonedaExtension B C n) (p : E.Z.left ⟶ C) (h : E.f ≫ p = 0)
      (_hS : (ShortComplex.mk E.f p h).ShortExact) (φ : E.Z.δ₀ ≅ E'.Z),
      E.Z.map' 0 1 ≫ app' φ.hom 0 = p ≫ E'.f ∧ app' φ.hom n ≫ E'.g = E.g :=
  ⟨cokernel E.f, cut E, cokernel.π E.f, cokernel.condition E.f, shortExact_cut E, Iso.refl _,
    (Category.comp_id _).trans (π_comp_cutMap E).symm, Category.id_comp _⟩

/-- The map on cokernels induced by a morphism of Yoneda extensions of degree at least `2`. -/
private noncomputable def cokernelMap {n : ℕ} {A₁ A₂ : 𝒜} (E₁ : YonedaExtension B A₁ (n + 1))
    (E₂ : YonedaExtension B A₂ (n + 1)) (u : A₁ ⟶ A₂) (φ : E₁.Z ⟶ E₂.Z)
    (w : E₁.f ≫ app' φ 0 = u ≫ E₂.f) : cokernel E₁.f ⟶ cokernel E₂.f :=
  cokernel.map E₁.f E₂.f u (app' φ 0) w

private lemma π_comp_cokernelMap {n : ℕ} {A₁ A₂ : 𝒜} (E₁ : YonedaExtension B A₁ (n + 1))
    (E₂ : YonedaExtension B A₂ (n + 1)) (u : A₁ ⟶ A₂) (φ : E₁.Z ⟶ E₂.Z)
    (w : E₁.f ≫ app' φ 0 = u ≫ E₂.f) :
    cokernel.π E₁.f ≫ cokernelMap E₁ E₂ u φ w = app' φ 0 ≫ cokernel.π E₂.f :=
  cokernel.π_desc _ _ _

omit [Abelian 𝒜] in
private lemma app'_δ₀Functor_map {m : ℕ} {F G : ComposableArrows 𝒜 (m + 1)} (φ : F ⟶ G) (i : ℕ)
    (hi : i ≤ m) : app' (δ₀Functor.map φ) i hi = app' φ (i + 1) (by omega) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Cutting is functorial: a morphism of Yoneda extensions of degree `n + 2` over the identity
of `B`, inducing `u` on the extended object, induces a morphism of the cut extensions over the
identity of `B`, inducing `cokernelMap` on the extended object. -/
private lemma cut_f_comp {n : ℕ} {A₁ A₂ : 𝒜} (E₁ : YonedaExtension B A₁ (n + 1))
    (E₂ : YonedaExtension B A₂ (n + 1)) (u : A₁ ⟶ A₂) (φ : E₁.Z ⟶ E₂.Z)
    (w : E₁.f ≫ app' φ 0 = u ≫ E₂.f) :
    (cut E₁).f ≫ app' (δ₀Functor.map φ) 0 = cokernelMap E₁ E₂ u φ w ≫ (cut E₂).f := by
  rw [← cancel_epi (cokernel.π E₁.f), cut_f, cut_f, ← Category.assoc, ← Category.assoc,
    π_comp_cutMap, π_comp_cokernelMap, app'_δ₀Functor_map, Category.assoc, π_comp_cutMap,
    naturality' φ 0 1]

/-- Exactness of a two-term sequence at its middle object is unchanged by composing its second
map with a monomorphism. -/
private lemma exact₂_comp_mono {X Y Z W : 𝒜} {u : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ W} [Mono w]
    {h₁ : u ≫ v = 0} (h : (ShortComplex.mk u v h₁).Exact) : (mk₂ u (v ≫ w)).Exact := by
  have h₂ : u ≫ v ≫ w = 0 := by rw [← Category.assoc, h₁, zero_comp]
  exact exact₂_mk _ h₂ ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono
    (S₁ := ShortComplex.mk u v h₁) (S₂ := ShortComplex.mk u (v ≫ w) h₂)
    ⟨𝟙 _, 𝟙 _, w, by simp, by simp⟩).1 h)

set_option backward.isDefEq.respectTransparency false in
/-- The degree `1` Yoneda extension that a short exact sequence `0 → X₁ → X₂ → X₃ → 0` is. -/
private def ofShortExact {S : ShortComplex 𝒜} (hS : S.ShortExact) :
    YonedaExtension S.X₃ S.X₁ 0 where
  Z := mk₀ S.X₂
  f := S.f
  g := S.g
  mono_f := hS.mono_f
  exact := exact₁ _
  exact_g := hS.exact.exact_toComposableArrows
  epi_g := hS.epi_g

/-- **Pulling back a short exact sequence.** Given a short exact sequence
`0 → A → Z → C → 0` and a map `u : B ⟶ C`, the pullback `Z ×_C B` sits in a short exact
sequence `0 → A → Z ×_C B → B → 0` which maps to the given one by the identity on `A` and by
`u` on the right. -/
lemma exists_shortExact_pullback {Z C : 𝒜} {f : A ⟶ Z} {p : Z ⟶ C} {hz : f ≫ p = 0}
    (hS : (ShortComplex.mk f p hz).ShortExact) (u : B ⟶ C) :
    ∃ (W : 𝒜) (f' : A ⟶ W) (q : W ⟶ B) (hz' : f' ≫ q = 0)
      (_ : (ShortComplex.mk f' q hz').ShortExact) (v : W ⟶ Z),
      f' ≫ v = f ∧ q ≫ u = v ≫ p := by
  have := hS.mono_f
  have := hS.epi_g
  refine ⟨pullback p u, pullback.lift f 0 (by rw [hz, zero_comp]), pullback.snd p u,
    pullback.lift_snd _ _ _, { exact := ?_, mono_f := ?_, epi_g := ?_ }, pullback.fst p u,
    pullback.lift_fst _ _ _, pullback.condition.symm⟩
  · exact ShortComplex.exact_iff_exact_up_to_refinements _ |>.2 (fun T z hz' => by
      have hz₀ : z ≫ pullback.snd p u = 0 := hz'
      obtain ⟨T', π, hπ, a, ha⟩ := hS.exact.exact_up_to_refinements (z ≫ pullback.fst p u) (by
        dsimp
        rw [Category.assoc, pullback.condition, ← Category.assoc, hz₀, zero_comp])
      refine ⟨T', π, hπ, a, pullback.hom_ext ?_ ?_⟩
      · dsimp
        rw [Category.assoc, Category.assoc, pullback.lift_fst]
        exact ha
      · simp only [Category.assoc, pullback.lift_snd, comp_zero, hz₀])
  · exact mono_of_mono_fac (pullback.lift_fst (f := p) (g := u) f 0 (by rw [hz, zero_comp]))
  · dsimp
    infer_instance

/-- Splicing a short exact sequence `0 → A → Z → C → 0` onto a degree `n + 1` Yoneda extension
of `B` by `C` produces an exact sequence `Z → Z_n → ⋯ → Z_0`: exactness at `Z_n, …, Z_1` is
inherited from the extension, since `Z → C` is an epimorphism. -/
private lemma exact_precomp_comp_epi {n : ℕ} {C Z : 𝒜} (p : Z ⟶ C) [Epi p]
    (E' : YonedaExtension B C n) : (E'.Z.precomp (p ≫ E'.f)).Exact := by
  obtain _ | m := n
  · exact exact₁ _
  · exact exact_of_δ₀ ((exact₂_iff_of_epi_fac (u := p) (v := E'.f) rfl
      ((E'.Z.precomp E'.f).map' 1 2)).2
      ((ShortComplex.exact_iff_exact_toComposableArrows _).1 (E'.exact.exact' 0 1 2)))
      E'.exact.δ₀

set_option backward.isDefEq.respectTransparency false in
/-- **Splicing a short exact sequence onto a Yoneda extension**, the construction inverse to
`cut`: a short exact sequence `0 → A → Z → C → 0` and a degree `n + 1` Yoneda
extension `E' : 0 → C → Z_n → ⋯ → Z_0 → B → 0` of `B` by `C` splice to the degree `n + 2`
Yoneda extension `0 → A → Z → Z_n → ⋯ → Z_0 → B → 0` of `B` by `A`, whose map `Z ⟶ Z_n` is
`Z ↠ C ↪ Z_n`. It is exact at `Z` because `C ↪ Z_n` is a monomorphism, and at `Z_n, …, Z_1`
because `Z ↠ C` is an epimorphism. -/
private def splice {n : ℕ} {C Z : 𝒜} {f : A ⟶ Z} {p : Z ⟶ C} {hz : f ≫ p = 0}
    (hS : (ShortComplex.mk f p hz).ShortExact) (E' : YonedaExtension B C n) :
    YonedaExtension B A (n + 1) where
  Z := E'.Z.precomp (p ≫ E'.f)
  f := f
  g := E'.g
  mono_f := hS.mono_f
  exact := by
    have hepi : Epi p := hS.epi_g
    exact exact_of_δ₀ (exact₂_comp_mono (w := E'.f) hS.exact) (exact_precomp_comp_epi p E')
  exact_g := by
    have hepi : Epi p := hS.epi_g
    obtain _ | m := n
    · exact (exact₂_iff_of_epi_fac (u := p) (v := E'.f) rfl E'.g).2 E'.exact_g
    · exact E'.exact_g
  epi_g := E'.epi_g

end

/-! ### The class map of Yoneda extensions -/

section

variable {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜] [HasExt.{w} 𝒜]

/-- **The class of a Yoneda extension.** It is defined by recursion on the degree: in degree `1`
it is the class `CategoryTheory.ShortComplex.ShortExact.extClass` of the short exact sequence
the extension is, and in degree `n + 2` it is the class of the extension cut at its left end
(`cut`) composed with the class of the cutting short exact sequence
(`shortExact_cut`). It is the unique such map: `isExtClassMap_extClassMap` is the pair of
properties and `eq_of_isExtClassMap` their uniqueness. The source's class `δ(E) = f s⁻¹`, for the
quasi-isomorphism `s` from the complex of the extension to `B[0]` and the map `f` to `A[n + 1]`, is
`CategoryTheory.Abelian.YonedaExtension.yonedaClass`; it equals this map up to the sign
`(-1)^{(n + 1)(n + 2)/2}` (`YonedaExtension.yonedaClass_eq_units_smul_extClassMap`). -/
@[stacks 06XU "the class map, which is the source's `δ(E) = f s⁻¹` up to the sign \
`(-1)^{i(i + 1)/2}` (`YonedaExtension.yonedaClass_eq_units_smul_extClassMap`); \
`isExtClassMap_extClassMap` is its two defining properties and `eq_of_isExtClassMap` their \
uniqueness", no_expose, ega "0 12.3.2" "canonical map δ"]
noncomputable def extClassMap {B : 𝒜} :
    ∀ (n : ℕ) {A : 𝒜}, YonedaExtension B A n → Ext.{w} B A (n + 1)
  | 0, _, E => (shortExact_zero E).extClass
  | n + 1, _, E => (extClassMap n (cut E)).comp (shortExact_cut E).extClass rfl

private lemma extClassMap_zero {B A : 𝒜} (E : YonedaExtension B A 0) :
    extClassMap 0 E = (shortExact_zero E).extClass := rfl

private lemma extClassMap_succ {B A : 𝒜} {n : ℕ} (E : YonedaExtension B A (n + 1)) :
    extClassMap (n + 1) E = (extClassMap n (cut E)).comp (shortExact_cut E).extClass rfl := rfl

private lemma extClassMap_ofShortExact {S : ShortComplex 𝒜} (hS : S.ShortExact) :
    extClassMap.{w} 0 (ofShortExact hS) = hS.extClass := rfl

/-- **The class map is natural.** A morphism of Yoneda extensions of the same degree over the
identity of `B`, inducing `u : A₁ ⟶ A₂` on the extended object, carries the class of its source
to the class of its target: `δ(E₁) ∘ u = δ(E₂)`. In particular equivalent Yoneda extensions have
the same class. -/
lemma extClassMap_comp_mk₀ {B : 𝒜} : ∀ (n : ℕ) {A₁ A₂ : 𝒜} (E₁ : YonedaExtension B A₁ n)
    (E₂ : YonedaExtension B A₂ n) (u : A₁ ⟶ A₂) (φ : E₁.Z ⟶ E₂.Z),
      E₁.f ≫ app' φ 0 = u ≫ E₂.f → app' φ n ≫ E₂.g = E₁.g →
        (extClassMap n E₁).comp (Ext.mk₀ u) (add_zero _) = extClassMap n E₂ := by
  intro n
  induction n with
  | zero =>
    intro A₁ A₂ E₁ E₂ u φ w₁ w₂
    have h := ShortComplex.ShortExact.extClass_naturality (shortExact_zero E₁)
      (shortExact_zero E₂)
      { τ₁ := u, τ₂ := app' φ 0, τ₃ := 𝟙 B, comm₁₂ := w₁.symm,
        comm₂₃ := by rw [Category.comp_id]; exact w₂ }
    rw [extClassMap_zero, extClassMap_zero]
    exact h.trans (Ext.mk₀_id_comp _)
  | succ n ih =>
    intro A₁ A₂ E₁ E₂ u φ w₁ w₂
    have hnat := ShortComplex.ShortExact.extClass_naturality (shortExact_cut E₁)
      (shortExact_cut E₂)
      { τ₁ := u, τ₂ := app' φ 0, τ₃ := cokernelMap E₁ E₂ u φ w₁, comm₁₂ := w₁.symm,
        comm₂₃ := (π_comp_cokernelMap E₁ E₂ u φ w₁).symm }
    rw [extClassMap_succ, extClassMap_succ, Ext.comp_assoc_of_third_deg_zero, hnat,
      ← Ext.comp_assoc_of_second_deg_zero,
      ih (cut E₁) (cut E₂) (cokernelMap E₁ E₂ u φ w₁) (δ₀Functor.map φ)
        (cut_f_comp E₁ E₂ u φ w₁) (by rw [cut_g, cut_g, app'_δ₀Functor_map]; exact w₂)]

/-- **The class map is multiplicative for splicing at the left end**, for an arbitrary cut, not
only for the canonical one by the cokernel: any short exact sequence `0 → A → Z_{n + 1} → C → 0`
at the left end of `E`, followed by a degree `n + 1` extension `E'` of `B` by `C`, computes the
class of `E` as `δ(E') ∘ [0 → A → Z_{n + 1} → C → 0]`. -/
lemma extClassMap_succ_of_cut {B A C : 𝒜} {n : ℕ} (E : YonedaExtension B A (n + 1))
    (E' : YonedaExtension B C n) (p : E.Z.left ⟶ C) (h : E.f ≫ p = 0)
    (hS : (ShortComplex.mk E.f p h).ShortExact) (φ : E.Z.δ₀ ≅ E'.Z)
    (w₁ : E.Z.map' 0 1 ≫ app' φ.hom 0 = p ≫ E'.f) (w₂ : app' φ.hom n ≫ E'.g = E.g) :
    extClassMap (n + 1) E = (extClassMap n E').comp hS.extClass rfl := by
  have hπu : cokernel.π E.f ≫ cokernel.desc E.f p h = p := cokernel.π_desc _ _ _
  have hIH : (extClassMap n (cut E)).comp (Ext.mk₀ (cokernel.desc E.f p h)) (add_zero _) =
      extClassMap n E' := by
    refine extClassMap_comp_mk₀ n (cut E) E' (cokernel.desc E.f p h) φ.hom ?_ ?_
    · rw [← cancel_epi (cokernel.π E.f), ← Category.assoc, ← Category.assoc, π_comp_cut_f, hπu]
      exact w₁
    · rw [cut_g]; exact w₂
  have he : (shortExact_cut E).extClass =
      (Ext.mk₀ (cokernel.desc E.f p h)).comp hS.extClass (zero_add 1) := by
    rw [← ShortComplex.ShortExact.extClass_naturality (shortExact_cut E) hS
      { τ₁ := 𝟙 A, τ₂ := 𝟙 E.Z.left, τ₃ := cokernel.desc E.f p h,
        comm₁₂ := by rw [Category.id_comp, Category.comp_id],
        comm₂₃ := by rw [Category.id_comp]; exact hπu.symm }, Ext.comp_mk₀_id]
  rw [extClassMap_succ, he, ← Ext.comp_assoc_of_second_deg_zero, hIH]

set_option backward.isDefEq.respectTransparency false in
/-- **The class of a spliced extension.** Splicing a short exact sequence
`0 → A → Z → C → 0` onto a degree `n + 1` Yoneda extension `E'` of `B` by `C`
(`splice`) multiplies the classes: the canonical cut of the spliced extension is
the given short exact sequence followed by `E'`. -/
private lemma extClassMap_splice {B A C Z : 𝒜} {n : ℕ} {f : A ⟶ Z} {p : Z ⟶ C}
    {hz : f ≫ p = 0} (hS : (ShortComplex.mk f p hz).ShortExact)
    (E' : YonedaExtension B C n) :
    extClassMap.{w} (n + 1) (splice hS E') = (extClassMap.{w} n E').comp hS.extClass rfl :=
  extClassMap_succ_of_cut (splice hS E') E' p hz hS (Iso.refl _) (Category.comp_id _)
    (Category.id_comp _)

/-- **Every class of positive degree is killed by pushing it forward along a monomorphism**:
for `ξ ∈ Ext^{n + 1}_𝒜(B, A)` there is a short exact sequence `0 → A → Z → C → 0` with
`ξ ∘ (A ⟶ Z) = 0` in `Ext^{n + 1}_𝒜(B, Z)`.

This is the source's construction, in the derived category: writing `ξ = f s⁻¹` for a
quasi-isomorphism `s : L^• → B[0]` and a map `f : L^• → A[n + 1]` with `L^j = 0` for `j > 0`, the
map
`f^{- n - 1} : L^{- n - 1} → A` kills the cycles of `L^•` in degree `- n - 1` (they are
boundaries, since `H^{- n - 1}(L^•) = 0` for `n + 1 ≥ 1`), so that `A` maps monomorphically to
the pushout `Z = (L^{-n} ⊕ A)/L^{- n - 1}` of `L^{- n - 1} → L^{-n}` along `f^{- n - 1}`; and
the composite `L^• → A[n + 1] → Z[n + 1]` is null-homotopic, the homotopy being the map
`L^{-n} → Z`, so `ξ ∘ (A ⟶ Z)` vanishes already in the homotopy category.

From this, surjectivity of the class map (`surjective_extClassMap`) follows from
the covariant long exact sequence of `Ext` groups, the splicing construction
`splice` and, in degree `1`, pulling the short exact sequence back
(`exists_shortExact_pullback`). -/
lemma exists_shortExact_comp_mk₀_eq_zero (B A : 𝒜) (n : ℕ) (ξ : Ext.{w} B A (n + 1)) :
    ∃ (Z C : 𝒜) (f : A ⟶ Z) (p : Z ⟶ C) (hz : f ≫ p = 0)
      (_ : (ShortComplex.mk f p hz).ShortExact),
      ξ.comp (Ext.mk₀ f) (add_zero (n + 1)) = 0 := by
  let := HasDerivedCategory.standard 𝒜
  set m : ℤ := -((n + 1 : ℕ) : ℤ)
  have hB : ((CochainComplex.singleFunctor 𝒜 0).obj B).IsStrictlyGE m :=
    CochainComplex.isStrictlyGE_of_ge _ m 0 (by omega)
  let e := (DerivedCategory.singleFunctors 𝒜).shiftIso ((n + 1 : ℕ) : ℤ) m 0 (by omega)
  obtain ⟨L, hL₁, hL₂, s, hs, g, hfac⟩ :=
    DerivedCategory.right_fac_of_isStrictlyLE_of_isStrictlyGE
      (X := (CochainComplex.singleFunctor 𝒜 0).obj B)
      (Y := (CochainComplex.singleFunctor 𝒜 m).obj A) m 0 (ξ.hom ≫ e.hom.app A)
  have hq : QuasiIso s := (DerivedCategory.isIso_Q_map_iff_quasiIso 𝒜 s).1 hs
  have hmono : Mono (L.d m (m + 1)) :=
    mono_d_of_exactAt (L.isZero_of_isStrictlyGE m (m - 1) (by omega))
      ((exactAt_iff_of_quasiIsoAt s m).2 (HomologicalComplex.ExactAt.of_isZero
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 B m (by omega))))
  obtain ⟨Z, ι, hι, ⟨H⟩⟩ := exists_mono_nonempty_homotopy g
  refine ⟨Z, cokernel ι, ι, cokernel.π ι, cokernel.condition ι,
    { exact := ShortComplex.exact_cokernel ι }, ?_⟩
  have hnat : (shiftFunctor (DerivedCategory 𝒜) ((n + 1 : ℕ) : ℤ)).map
        ((DerivedCategory.singleFunctor 𝒜 0).map ι) ≫ e.hom.app Z =
      e.hom.app A ≫ (DerivedCategory.singleFunctor 𝒜 m).map ι := e.hom.naturality ι
  apply Ext.ext
  rw [Ext.comp_hom, Ext.mk₀_hom, Ext.zero_hom, ShiftedHom.comp_mk₀,
    ← cancel_mono (e.hom.app Z), zero_comp, Category.assoc, hnat, ← Category.assoc, hfac,
    show (DerivedCategory.singleFunctor 𝒜 m).map ι =
      DerivedCategory.Q.map ((HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) m).map ι) from rfl,
    Category.assoc, ← Functor.map_comp, Q_map_eq_zero_of_homotopy H, comp_zero]

/-- **The class map is surjective**: every element of `Ext^{n + 1}_𝒜(B, A)` is the class of a
degree `n + 1` Yoneda extension of `B` by `A`. The induction is on the degree: an element `ξ`
of `Ext^{n + 1}_𝒜(B, A)` is killed by a monomorphism `A ⟶ Z`
(`exists_shortExact_comp_mk₀_eq_zero`), hence, by the covariant long exact
sequence of the short exact sequence `S : 0 → A → Z → C → 0`, of the form
`ξ = η ∘ δ(S)` with `η ∈ Ext^n_𝒜(B, C)`. For `n ≥ 1` the inductive hypothesis writes
`η = δ(E')` for a degree `n` extension `E'` of `B` by `C`, and `E'` spliced with `S` is an
extension of class `ξ` (`extClassMap_splice`). For `n = 0`, `η` is a map
`u : B ⟶ C` and the pullback of `S` along `u` is a short exact sequence
`0 → A → Z ×_C B → B → 0` of class `ξ`, by naturality of
`CategoryTheory.ShortComplex.ShortExact.extClass`. -/
@[stacks 06XU "every element of `Ext^{n + 1}` is the class of a degree `n + 1` Yoneda \
extension", ega "0 12.3.2" "surjectivity of δ", sga "7 VII 3.2.5" "partial"]
lemma surjective_extClassMap (B A : 𝒜) (n : ℕ) :
    Function.Surjective (fun E : YonedaExtension B A n => extClassMap.{w} n E) := by
  induction n generalizing A with
  | zero =>
    intro ξ
    obtain ⟨Z, C, f, p, hz, hS, hξ⟩ := exists_shortExact_comp_mk₀_eq_zero B A 0 ξ
    obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ B hS ξ hξ (zero_add 1)
    obtain ⟨u, hu⟩ := (Ext.mk₀_bijective _ _).2 x₃
    obtain ⟨W, f', q, hz', hS', v, hv₁, hv₂⟩ := exists_shortExact_pullback hS u
    refine ⟨ofShortExact hS', ?_⟩
    have hnat := ShortComplex.ShortExact.extClass_naturality hS' hS
      { τ₁ := 𝟙 A, τ₂ := v, τ₃ := u, comm₁₂ := by simpa using hv₁.symm, comm₂₃ := hv₂.symm }
    dsimp only
    rw [extClassMap_ofShortExact, ← Ext.comp_mk₀_id hS'.extClass, hnat, hu]
    exact hx₃
  | succ n ih =>
    intro ξ
    obtain ⟨Z, C, f, p, hz, hS, hξ⟩ := exists_shortExact_comp_mk₀_eq_zero B A (n + 1) ξ
    obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ B hS ξ hξ rfl
    obtain ⟨E', hE'⟩ := ih C x₃
    refine ⟨splice hS E', ?_⟩
    dsimp only at hE' ⊢
    rw [extClassMap_splice, hE']
    exact hx₃

end

end Abelian

end CategoryTheory

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorInjective/DeltaFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
import Mathlib.CategoryTheory.Functor.Derived.RightDerivedTriangulated
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Constructor
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.ENatToNat
public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicObjects
public import Preliminaries.DerivedCategories.DerivedCategory.Basic
public import Preliminaries.DerivedCategories.Embedding.StupidTrunc
import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorsOnDerivedCategories
import Preliminaries.Categories.EssentiallyConstant.IndObject
public import Preliminaries.DerivedCategories.Computing
import Preliminaries.DerivedCategories.DefinedAt
import Preliminaries.DerivedCategories.Shift.ValueShift
import Preliminaries.DerivedCategories.Shift.Situation
import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.DerivedCategories.Triangle.Values
public import Preliminaries.DerivedCategories.Triangle.EssentiallyConstant
public import Preliminaries.DerivedCategories.Triangle.RightDerived
public import Preliminaries.DerivedCategories.Triangle.LeftDerived
import Preliminaries.DerivedCategories.Elementary
public import Preliminaries.DerivedCategories.Functor
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.DerivedCategories.DerivedCategory.TruncGELTSingle
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray

/-!
# The higher right derived functors as a universal δ-functor

Let `F : 𝒜 ⥤ ℬ` be an additive functor between abelian categories, where `𝒜` has enough
injectives. The family `{R ⁱ F, δ}_{i ≥ 0}` is a cohomological `δ`-functor, universal as soon as
every object of `𝒜` embeds into a right acyclic object (the enough-injectives case of
[Stacks, Tag 05TE], via Grothendieck's criterion [Stacks, Tag 010T]). The core of the argument,
`CategoryTheory.Functor.isDeltaFunctor_and_isUniversal_of_deltaFunctorStructure`, is stated for any
`δ`-functor into `D⁺(ℬ)`; the tag itself, for an everywhere defined `RF` and no injectives, is
`CategoryTheory.Functor.isDeltaFunctor_and_isUniversal_of_isRightDerivable` in
`StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedDeltaFunctor`. The file also proves
that right derived functors move cohomology to the right ([Stacks, Tag 05TC]).

## Main results

* `CategoryTheory.Functor.rightDerivedPlus_isDeltaFunctor_and_isUniversal`

## References

* [Stacks, Tag 05TE]
* [Stacks, Tag 010Q] and [Stacks, Tag 010T]
* [Stacks, Tag 05TC]
-/

@[expose] public section

universe v₁ v₂ v₃ w₁ w₂ u₁ u₂ u₃

open CategoryTheory Limits

namespace CategoryTheory.Functor

open _root_.DerivedCategory

-- As in `RightDerivedFunctorInjective.Exactness`, the instance deriving the conclusion of
-- `hasPointwiseRightDerivedFunctorAt_of_injective` from `EnoughInjectives 𝒜` takes precedence.
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Abelian

variable {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜]

/-- The short exact sequence `0 ⟶ X ⟶ Y ⟶ Y/X ⟶ 0` attached to a monomorphism `u : X ⟶ Y`. -/
private noncomputable abbrev cokerSC {X Y : 𝒜} (u : X ⟶ Y) : ShortComplex 𝒜 :=
  ShortComplex.mk u (cokernel.π u) (cokernel.condition u)

private lemma shortExact_cokerSC {X Y : 𝒜} (u : X ⟶ Y) (hu : Mono u) :
    (cokerSC u).ShortExact :=
  have := hu
  { exact := ShortComplex.exact_cokernel u }

/-- The morphism of short exact sequences `cokerSC u ⟶ cokerSC u'` induced by a commutative
square with vertical morphisms `u` and `u'`. -/
private noncomputable def cokerSCMap {X Y X' Y' : 𝒜} (u : X ⟶ Y) (u' : X' ⟶ Y') (a : X ⟶ X')
    (b : Y ⟶ Y') (w : u ≫ b = a ≫ u') : cokerSC u ⟶ cokerSC u' where
  τ₁ := a
  τ₂ := b
  τ₃ := cokernel.map u u' a b w
  comm₁₂ := w.symm
  comm₂₃ := (cokernel.π_desc _ _ _).symm

/-- For a short exact sequence `S : 0 ⟶ A ⟶ B ⟶ C ⟶ 0` and a morphism `u : A ⟶ M`, the morphism
`A ⟶ B ⊞ M` with components `S.f` and `-u`; its cokernel is the pushout of `S.f` along `u`. -/
private noncomputable def toBiprod (S : ShortComplex 𝒜) {M : 𝒜} (u : S.X₁ ⟶ M) :
    S.X₁ ⟶ S.X₂ ⊞ M :=
  biprod.lift S.f (-u)

private lemma toBiprod_fst (S : ShortComplex 𝒜) {M : 𝒜} (u : S.X₁ ⟶ M) :
    toBiprod S u ≫ biprod.fst = S.f :=
  biprod.lift_fst _ _

private lemma toBiprod_snd (S : ShortComplex 𝒜) {M : 𝒜} (u : S.X₁ ⟶ M) :
    toBiprod S u ≫ biprod.snd = -u :=
  biprod.lift_snd _ _

private lemma toBiprod_eq (S : ShortComplex 𝒜) {M : 𝒜} (u : S.X₁ ⟶ M) :
    toBiprod S u = S.f ≫ biprod.inl - u ≫ biprod.inr := by
  rw [toBiprod, biprod.lift_eq, Preadditive.neg_comp, sub_eq_add_neg]

private lemma mono_toBiprod (S : ShortComplex 𝒜) (hS : S.ShortExact) {M : 𝒜} (u : S.X₁ ⟶ M) :
    Mono (toBiprod S u) :=
  have := hS.mono_f
  mono_of_mono_fac (toBiprod_fst S u)

/-- The short complex `0 ⟶ M ⟶ (B ⊞ M)/A ⟶ C ⟶ 0` attached to a short complex
`S : 0 ⟶ A ⟶ B ⟶ C ⟶ 0`, a morphism `u : A ⟶ M` and a morphism `q` out of the pushout
`(B ⊞ M)/A` of `S.f` along `u` with `π ≫ q = pr_B ≫ S.g`. -/
private noncomputable abbrev pushoutSC (S : ShortComplex 𝒜) {M : 𝒜} (u : S.X₁ ⟶ M)
    (q : cokernel (toBiprod S u) ⟶ S.X₃)
    (hq : cokernel.π (toBiprod S u) ≫ q = biprod.fst ≫ S.g) : ShortComplex 𝒜 :=
  ShortComplex.mk (biprod.inr ≫ cokernel.π (toBiprod S u)) q
    (by rw [Category.assoc, hq, ← Category.assoc, biprod.inr_fst, zero_comp])

/-- The morphism `S ⟶ pushoutSC S u q hq` whose first component is `u`, its third the
identity. -/
private noncomputable def toPushoutSC (S : ShortComplex 𝒜) {M : 𝒜} (u : S.X₁ ⟶ M)
    (q : cokernel (toBiprod S u) ⟶ S.X₃)
    (hq : cokernel.π (toBiprod S u) ≫ q = biprod.fst ≫ S.g) : S ⟶ pushoutSC S u q hq where
  τ₁ := u
  τ₂ := biprod.inl ≫ cokernel.π (toBiprod S u)
  τ₃ := 𝟙 S.X₃
  comm₁₂ := by
    have hz : (S.f ≫ biprod.inl - u ≫ biprod.inr) ≫ cokernel.π (toBiprod S u) = 0 := by
      rw [← toBiprod_eq]; exact cokernel.condition _
    rw [Preadditive.sub_comp, sub_eq_zero] at hz
    dsimp [pushoutSC]
    rw [← Category.assoc, ← Category.assoc, hz]
  comm₂₃ := by
    dsimp [pushoutSC]
    rw [Category.assoc, hq, ← Category.assoc, biprod.inl_fst, Category.id_comp,
      Category.comp_id]

/-- The morphism `cokerSC (toBiprod S u) ⟶ S` whose first component is the identity, its second
the projection `pr_B` and its third the morphism `q` out of the pushout. -/
private noncomputable def fromCokerSC (S : ShortComplex 𝒜) {M : 𝒜} (u : S.X₁ ⟶ M)
    (q : cokernel (toBiprod S u) ⟶ S.X₃)
    (hq : cokernel.π (toBiprod S u) ≫ q = biprod.fst ≫ S.g) : cokerSC (toBiprod S u) ⟶ S where
  τ₁ := 𝟙 S.X₁
  τ₂ := biprod.fst
  τ₃ := q
  comm₁₂ := by rw [Category.id_comp]; exact (toBiprod_fst S u).symm
  comm₂₃ := hq.symm

/-- **The pushout of a short exact sequence along a morphism out of its first term.** For
`S : 0 ⟶ A ⟶ B ⟶ C ⟶ 0` short exact and `u : A ⟶ M` arbitrary, the object `P = (B ⊞ M)/A` sits
in a short exact sequence `0 ⟶ M ⟶ P ⟶ C ⟶ 0` whose second morphism `q` satisfies
`π ≫ q = pr_B ≫ S.g`. -/
private lemma exists_shortExact_pushoutSC (S : ShortComplex 𝒜) (hS : S.ShortExact) {M : 𝒜}
    (u : S.X₁ ⟶ M) :
    ∃ (q : cokernel (toBiprod S u) ⟶ S.X₃)
      (hq : cokernel.π (toBiprod S u) ≫ q = biprod.fst ≫ S.g),
      (pushoutSC S u q hq).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  have hv : Mono (toBiprod S u) := mono_toBiprod S hS u
  have hzq : toBiprod S u ≫ (biprod.fst ≫ S.g) = 0 := by
    rw [← Category.assoc, toBiprod_fst, S.zero]
  refine ⟨cokernel.desc _ _ hzq, cokernel.π_desc _ _ _, ?_⟩
  have hm : Mono (biprod.inr ≫ cokernel.π (toBiprod S u)) := by
    rw [Preadditive.mono_iff_cancel_zero]
    intro X x hx
    obtain ⟨a, ha⟩ : ∃ a : X ⟶ S.X₁, a ≫ toBiprod S u = x ≫ biprod.inr :=
      ⟨(ShortComplex.exact_cokernel (toBiprod S u)).lift (x ≫ biprod.inr)
        (by dsimp; rw [Category.assoc]; exact hx),
      (ShortComplex.exact_cokernel (toBiprod S u)).lift_f _ _⟩
    have h2 : a ≫ S.f = 0 := by
      rw [← toBiprod_fst S u, ← Category.assoc, ha, Category.assoc, biprod.inr_fst, comp_zero]
    have h3 : a = 0 := (Preadditive.mono_iff_cancel_zero S.f).1 hS.mono_f _ _ h2
    have h4 : x ≫ (biprod.inr : M ⟶ S.X₂ ⊞ M) = 0 := by rw [← ha, h3, zero_comp]
    exact (Preadditive.mono_iff_cancel_zero (biprod.inr : M ⟶ S.X₂ ⊞ M)).1 inferInstance _ _ h4
  have he : Epi (cokernel.desc _ (biprod.fst ≫ S.g) hzq) := by
    have : Epi (cokernel.π (toBiprod S u) ≫ cokernel.desc _ (biprod.fst ≫ S.g) hzq) := by
      rw [cokernel.π_desc]
      infer_instance
    exact epi_of_epi (cokernel.π (toBiprod S u)) _
  refine { exact := ?_, mono_f := hm, epi_g := he }
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro X x hx
  dsimp [pushoutSC] at hx
  obtain ⟨X', p, hp, y, hy⟩ :=
    surjective_up_to_refinements_of_epi (cokernel.π (toBiprod S u)) x
  have h1 : (y ≫ biprod.fst) ≫ S.g = 0 := by
    have h0 : y ≫ cokernel.π (toBiprod S u) ≫ cokernel.desc _ (biprod.fst ≫ S.g) hzq = 0 := by
      rw [← Category.assoc, ← hy, Category.assoc, hx, comp_zero]
    rw [cokernel.π_desc, ← Category.assoc] at h0
    exact h0
  obtain ⟨a, ha⟩ : ∃ a : X' ⟶ S.X₁, a ≫ S.f = y ≫ biprod.fst :=
    ⟨hS.exact.lift (y ≫ biprod.fst) h1, hS.exact.lift_f _ _⟩
  refine ⟨X', p, hp, (y - a ≫ toBiprod S u) ≫ biprod.snd, ?_⟩
  have hfst : (y - a ≫ toBiprod S u) ≫ biprod.fst = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, toBiprod_fst, ha, sub_self]
  have hsplit : ((y - a ≫ toBiprod S u) ≫ biprod.snd) ≫ biprod.inr
      = y - a ≫ toBiprod S u := by
    refine biprod.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, biprod.inr_fst, comp_zero, hfst]
    · rw [Category.assoc, biprod.inr_snd, Category.comp_id]
  dsimp [pushoutSC]
  rw [← Category.assoc, hsplit, Preadditive.sub_comp, Category.assoc, cokernel.condition,
    comp_zero, sub_zero, hy]

end Abelian

section DeltaFunctor

variable {𝒜 ℬ : Type*} [Category 𝒜] [Abelian 𝒜] [Category ℬ] [Abelian ℬ]

/-- The data of a cohomological `δ`-functor from `𝒜` to `ℬ`, [Stacks, Tag 010Q], restricted to
what the universality argument of [Stacks, Tag 010T] uses: a family of additive functors
`E ⁿ : 𝒜 ⥤ ℬ`, connecting morphisms `δ : E ⁿ(C) ⟶ E ⁿ⁺¹(A)` for every short exact sequence
`0 ⟶ A ⟶ B ⟶ C ⟶ 0` of `𝒜`, exactness of the long sequence at the two spots adjacent to `δ`,
and naturality of `δ` in the short exact sequence. -/
private structure DeltaFunctor (𝒜 ℬ : Type*) [Category 𝒜] [Abelian 𝒜] [Category ℬ]
    [Abelian ℬ] where
  /-- The family of functors `E ⁿ`, `n ≥ 0`. -/
  obj : ℕ → 𝒜 ⥤ ℬ
  /-- Each `E ⁿ` is additive. -/
  additive : ∀ n, (obj n).Additive
  /-- The connecting morphism `δ : E ⁿ(C) ⟶ E ⁿ⁺¹(A)`. -/
  δ : ∀ {S : ShortComplex 𝒜}, S.ShortExact → ∀ n : ℕ, (obj n).obj S.X₃ ⟶ (obj (n + 1)).obj S.X₁
  /-- The long sequence is exact at `E ⁿ(C)`. -/
  exact_δ_left : ∀ {S : ShortComplex 𝒜} (hS : S.ShortExact) (n : ℕ),
    ∃ hz : (obj n).map S.g ≫ δ hS n = 0, (ShortComplex.mk _ _ hz).Exact
  /-- The long sequence is exact at `E ⁿ⁺¹(A)`. -/
  exact_δ_right : ∀ {S : ShortComplex 𝒜} (hS : S.ShortExact) (n : ℕ),
    ∃ hz : δ hS n ≫ (obj (n + 1)).map S.f = 0, (ShortComplex.mk _ _ hz).Exact
  /-- `δ` is natural in the short exact sequence. -/
  δ_naturality : ∀ {S S' : ShortComplex 𝒜} (hS : S.ShortExact) (hS' : S'.ShortExact) (φ : S ⟶ S')
    (n : ℕ), (obj n).map φ.τ₃ ≫ δ hS' n = δ hS n ≫ (obj (n + 1)).map φ.τ₁

/-- An additive functor kills a morphism into a biproduct as soon as it kills both components. -/
private lemma map_biprod_lift_eq_zero {X Y Z : 𝒜} (P : 𝒜 ⥤ ℬ) [P.Additive] (f : X ⟶ Y)
    (g : X ⟶ Z) (hf : P.map f = 0) (hg : P.map g = 0) : P.map (biprod.lift f g) = 0 := by
  rw [biprod.lift_eq, P.map_add, P.map_comp, P.map_comp, hf, hg, zero_comp, zero_comp, add_zero]

/-- If `E ⁿ⁺¹` kills the first morphism of a short exact sequence, its connecting morphism in
degree `n` is an epimorphism. -/
private lemma epi_δ (E : DeltaFunctor 𝒜 ℬ) {S : ShortComplex 𝒜} (hS : S.ShortExact) (n : ℕ)
    (hu : (E.obj (n + 1)).map S.f = 0) : Epi (E.δ hS n) := by
  obtain ⟨hz, hex⟩ := E.exact_δ_right hS n
  exact (ShortComplex.exact_iff_epi _ hu).1 hex

/-- If the connecting morphism of a short exact sequence vanishes in degree `n`, then
`E ⁿ(B) ⟶ E ⁿ(C)` is an epimorphism. -/
private lemma epi_map_g_of_δ_eq_zero (E : DeltaFunctor 𝒜 ℬ) {S : ShortComplex 𝒜}
    (hS : S.ShortExact) (n : ℕ) (hδ : E.δ hS n = 0) : Epi ((E.obj n).map S.g) := by
  obtain ⟨hz, hex⟩ := E.exact_δ_left hS n
  exact (ShortComplex.exact_iff_epi _ hδ).1 hex

/-- **The defining equation propagates along a morphism of short exact sequences.** If
`θ : E ⁿ⁺¹(A') ⟶ G ⁿ⁺¹(A')` satisfies `δ_E ≫ θ = t ≫ δ_G` for the short exact sequence `S'`, and
`φ : S ⟶ S'` is a morphism of short exact sequences, then `E ⁿ⁺¹(φ.τ₁) ≫ θ` satisfies the
corresponding equation for `S`. -/
private lemma key (E G : DeltaFunctor 𝒜 ℬ) {S S' : ShortComplex 𝒜} (hS : S.ShortExact)
    (hS' : S'.ShortExact) (n : ℕ) (t : E.obj n ⟶ G.obj n) (φ : S ⟶ S')
    {θ : (E.obj (n + 1)).obj S'.X₁ ⟶ (G.obj (n + 1)).obj S'.X₁}
    (hθ : E.δ hS' n ≫ θ = t.app S'.X₃ ≫ G.δ hS' n) :
    E.δ hS n ≫ (E.obj (n + 1)).map φ.τ₁ ≫ θ
      = t.app S.X₃ ≫ G.δ hS n ≫ (G.obj (n + 1)).map φ.τ₁ := by
  calc E.δ hS n ≫ (E.obj (n + 1)).map φ.τ₁ ≫ θ
      = ((E.obj n).map φ.τ₃ ≫ E.δ hS' n) ≫ θ := by
        rw [E.δ_naturality hS hS' φ n, Category.assoc]
    _ = (E.obj n).map φ.τ₃ ≫ t.app S'.X₃ ≫ G.δ hS' n := by rw [Category.assoc, hθ]
    _ = (t.app S.X₃ ≫ (G.obj n).map φ.τ₃) ≫ G.δ hS' n := by
        rw [← Category.assoc, t.naturality φ.τ₃]
    _ = t.app S.X₃ ≫ G.δ hS n ≫ (G.obj (n + 1)).map φ.τ₁ := by
        rw [Category.assoc, G.δ_naturality hS hS' φ n]

section Step

/-- The defining equation propagates from `cokerSC u'` to `cokerSC u` along a factorisation
`u ≫ b = u'` of `u'` through `u`. -/
private lemma key_cokerSC_id (E G : DeltaFunctor 𝒜 ℬ) (n : ℕ) (t : E.obj n ⟶ G.obj n)
    {X Y Y' : 𝒜} (u : X ⟶ Y) (u' : X ⟶ Y') (hu : Mono u) (hu' : Mono u') (b : Y ⟶ Y')
    (w : u ≫ b = u') {θ : (E.obj (n + 1)).obj X ⟶ (G.obj (n + 1)).obj X}
    (hθ : E.δ (shortExact_cokerSC u' hu') n ≫ θ
      = t.app (cokernel u') ≫ G.δ (shortExact_cokerSC u' hu') n) :
    E.δ (shortExact_cokerSC u hu) n ≫ θ
      = t.app (cokernel u) ≫ G.δ (shortExact_cokerSC u hu) n := by
  have := key E G (shortExact_cokerSC u hu) (shortExact_cokerSC u' hu') n t
    (cokerSCMap u u' (𝟙 X) b (by rw [w, Category.id_comp])) hθ
  simpa [cokerSCMap] using this

/-- The connecting morphism of an effacing short exact sequence is an epimorphism. -/
private lemma epi_δ_cokerSC (E : DeltaFunctor 𝒜 ℬ) (n : ℕ) (Mo : 𝒜 → 𝒜)
    (uu : ∀ A : 𝒜, A ⟶ Mo A) (hmono : ∀ A, Mono (uu A))
    (hzero : ∀ A, (E.obj (n + 1)).map (uu A) = 0) (A : 𝒜) :
    Epi (E.δ (shortExact_cokerSC (uu A) (hmono A)) n) :=
  epi_δ E _ n (hzero A)

/-- The value at `A` of the extension of `t : E ⁿ ⟶ G ⁿ` to degree `n + 1`: the unique morphism
`E ⁿ⁺¹(A) ⟶ G ⁿ⁺¹(A)` compatible with `t` and the connecting morphisms of the effacing short
exact sequence `0 ⟶ A ⟶ M_A ⟶ M_A/A ⟶ 0`. -/
private noncomputable def stepApp (E G : DeltaFunctor 𝒜 ℬ) (n : ℕ) (Mo : 𝒜 → 𝒜)
    (uu : ∀ A : 𝒜, A ⟶ Mo A) (hmono : ∀ A, Mono (uu A))
    (hzero : ∀ A, (E.obj (n + 1)).map (uu A) = 0)
    (t : E.obj n ⟶ G.obj n) (A : 𝒜) :
    (E.obj (n + 1)).obj A ⟶ (G.obj (n + 1)).obj A :=
  have := epi_δ_cokerSC E n Mo uu hmono hzero A
  (E.exact_δ_left (shortExact_cokerSC (uu A) (hmono A)) n).choose_spec.desc
    (t.app (cokernel (uu A)) ≫ G.δ (shortExact_cokerSC (uu A) (hmono A)) n) (by
      obtain ⟨hz, -⟩ := G.exact_δ_left (shortExact_cokerSC (uu A) (hmono A)) n
      dsimp
      rw [← Category.assoc, t.naturality (cokernel.π (uu A)), Category.assoc]
      exact (by rw [hz, comp_zero] : t.app (Mo A) ≫ ((G.obj n).map (cokernel.π (uu A))
        ≫ G.δ (shortExact_cokerSC (uu A) (hmono A)) n) = 0))

private lemma stepApp_spec (E G : DeltaFunctor 𝒜 ℬ) (n : ℕ) (Mo : 𝒜 → 𝒜)
    (uu : ∀ A : 𝒜, A ⟶ Mo A) (hmono : ∀ A, Mono (uu A))
    (hzero : ∀ A, (E.obj (n + 1)).map (uu A) = 0)
    (t : E.obj n ⟶ G.obj n) (A : 𝒜) :
    E.δ (shortExact_cokerSC (uu A) (hmono A)) n ≫ stepApp E G n Mo uu hmono hzero t A
      = t.app (cokernel (uu A)) ≫ G.δ (shortExact_cokerSC (uu A) (hmono A)) n := by
  have := epi_δ_cokerSC E n Mo uu hmono hzero A
  exact (E.exact_δ_left (shortExact_cokerSC (uu A) (hmono A)) n).choose_spec.g_desc _ _

/-- `stepApp` is natural: it is a morphism of functors `E ⁿ⁺¹ ⟶ G ⁿ⁺¹`. -/
private lemma stepApp_naturality (E G : DeltaFunctor 𝒜 ℬ) (n : ℕ) (Mo : 𝒜 → 𝒜)
    (uu : ∀ A : 𝒜, A ⟶ Mo A) (hmono : ∀ A, Mono (uu A))
    (hzero : ∀ A, (E.obj (n + 1)).map (uu A) = 0)
    (t : E.obj n ⟶ G.obj n) {A A' : 𝒜} (f : A ⟶ A') :
    (E.obj (n + 1)).map f ≫ stepApp E G n Mo uu hmono hzero t A'
      = stepApp E G n Mo uu hmono hzero t A ≫ (G.obj (n + 1)).map f := by
  have := E.additive (n + 1)
  have hwfst : biprod.lift (uu A) (f ≫ uu A') ≫ biprod.fst = uu A := biprod.lift_fst _ _
  have hwsnd : biprod.lift (uu A) (f ≫ uu A') ≫ biprod.snd = f ≫ uu A' := biprod.lift_snd _ _
  have hwmono : Mono (biprod.lift (uu A) (f ≫ uu A')) :=
    have := hmono A
    mono_of_mono_fac hwfst
  have hw0 : (E.obj (n + 1)).map (biprod.lift (uu A) (f ≫ uu A')) = 0 :=
    map_biprod_lift_eq_zero _ _ _ (hzero A) (by rw [Functor.map_comp, hzero A', comp_zero])
  have hWSE : (cokerSC (biprod.lift (uu A) (f ≫ uu A'))).ShortExact :=
    shortExact_cokerSC _ hwmono
  have hepi : Epi (E.δ hWSE n) := epi_δ E hWSE n hw0
  have h1 : E.δ hWSE n ≫ (E.obj (n + 1)).map f ≫ stepApp E G n Mo uu hmono hzero t A'
      = t.app (cokernel (biprod.lift (uu A) (f ≫ uu A'))) ≫ G.δ hWSE n
          ≫ (G.obj (n + 1)).map f :=
    key E G hWSE (shortExact_cokerSC (uu A') (hmono A')) n t
      (cokerSCMap _ _ f biprod.snd (by rw [hwsnd]))
      (stepApp_spec E G n Mo uu hmono hzero t A')
  have h2 : E.δ hWSE n ≫ stepApp E G n Mo uu hmono hzero t A
      = t.app (cokernel (biprod.lift (uu A) (f ≫ uu A'))) ≫ G.δ hWSE n :=
    key_cokerSC_id E G n t _ _ hwmono (hmono A) biprod.fst hwfst
      (stepApp_spec E G n Mo uu hmono hzero t A)
  rw [← cancel_epi (E.δ hWSE n), h1, ← Category.assoc, ← Category.assoc, h2]

/-- The extension of `t : E ⁿ ⟶ G ⁿ` to degree `n + 1`. -/
private noncomputable def step (E G : DeltaFunctor 𝒜 ℬ) (n : ℕ) (Mo : 𝒜 → 𝒜)
    (uu : ∀ A : 𝒜, A ⟶ Mo A) (hmono : ∀ A, Mono (uu A))
    (hzero : ∀ A, (E.obj (n + 1)).map (uu A) = 0)
    (t : E.obj n ⟶ G.obj n) : E.obj (n + 1) ⟶ G.obj (n + 1) where
  app A := stepApp E G n Mo uu hmono hzero t A
  naturality _ _ f := stepApp_naturality E G n Mo uu hmono hzero t f

private lemma step_app (E G : DeltaFunctor 𝒜 ℬ) (n : ℕ) (Mo : 𝒜 → 𝒜)
    (uu : ∀ A : 𝒜, A ⟶ Mo A) (hmono : ∀ A, Mono (uu A))
    (hzero : ∀ A, (E.obj (n + 1)).map (uu A) = 0)
    (t : E.obj n ⟶ G.obj n) (A : 𝒜) :
    (step E G n Mo uu hmono hzero t).app A = stepApp E G n Mo uu hmono hzero t A := rfl

/-- **The extension is compatible with the connecting morphisms of every short exact sequence.** -/
private lemma step_δ (E G : DeltaFunctor 𝒜 ℬ) (n : ℕ) (Mo : 𝒜 → 𝒜)
    (uu : ∀ A : 𝒜, A ⟶ Mo A) (hmono : ∀ A, Mono (uu A))
    (hzero : ∀ A, (E.obj (n + 1)).map (uu A) = 0)
    (t : E.obj n ⟶ G.obj n) {S : ShortComplex 𝒜} (hS : S.ShortExact) :
    t.app S.X₃ ≫ G.δ hS n = E.δ hS n ≫ (step E G n Mo uu hmono hzero t).app S.X₁ := by
  obtain ⟨q, hq, hTSE⟩ := exists_shortExact_pushoutSC S hS (uu S.X₁)
  have hWSE : (cokerSC (toBiprod S (uu S.X₁))).ShortExact :=
    shortExact_cokerSC _ (mono_toBiprod S hS (uu S.X₁))
  -- the connecting morphism of the pushout sequence vanishes, so `E ⁿ(P) ⟶ E ⁿ(C)` is epi
  have hδT : E.δ hTSE n = 0 := by
    have hnat : (E.obj n).map (𝟙 S.X₃) ≫ E.δ hTSE n
        = E.δ hS n ≫ (E.obj (n + 1)).map (uu S.X₁) :=
      E.δ_naturality hS hTSE (toPushoutSC S (uu S.X₁) q hq) n
    rw [CategoryTheory.Functor.map_id, Category.id_comp, hzero S.X₁, comp_zero] at hnat
    exact hnat
  have hepiq : Epi ((E.obj n).map q) := epi_map_g_of_δ_eq_zero E hTSE n hδT
  -- the two morphisms out of the mediating sequence, both with first component the identity
  have h1 : E.δ hWSE n ≫ (step E G n Mo uu hmono hzero t).app S.X₁
      = t.app (cokernel (toBiprod S (uu S.X₁))) ≫ G.δ hWSE n :=
    key_cokerSC_id E G n t _ _ (mono_toBiprod S hS _) (hmono S.X₁) (-biprod.snd)
      (by rw [Preadditive.comp_neg, toBiprod_snd, neg_neg])
      (stepApp_spec E G n Mo uu hmono hzero t S.X₁)
  have hδq : ∀ D : DeltaFunctor 𝒜 ℬ,
      (D.obj n).map q ≫ D.δ hS n = D.δ hWSE n := fun D ↦
    by simpa [fromCokerSC] using D.δ_naturality hWSE hS (fromCokerSC S (uu S.X₁) q hq) n
  rw [← cancel_epi ((E.obj n).map q)]
  calc (E.obj n).map q ≫ t.app S.X₃ ≫ G.δ hS n
      = t.app (cokernel (toBiprod S (uu S.X₁))) ≫ (G.obj n).map q ≫ G.δ hS n := by
        rw [← Category.assoc, ← Category.assoc, t.naturality q]
    _ = t.app (cokernel (toBiprod S (uu S.X₁))) ≫ G.δ hWSE n := by rw [hδq G]
    _ = E.δ hWSE n ≫ (step E G n Mo uu hmono hzero t).app S.X₁ := h1.symm
    _ = (E.obj n).map q ≫ E.δ hS n ≫ (step E G n Mo uu hmono hzero t).app S.X₁ := by
        rw [← hδq E, Category.assoc]

end Step

/-- **An effaceable `δ`-functor is universal**, [Stacks, Tag 010T]. Let `E` and `G` be
cohomological `δ`-functors from `𝒜` to `ℬ` and suppose that for every `n` and every object `A`
of `𝒜` there is a monomorphism `u : A ⟶ M_A` with `E ⁿ⁺¹(u) = 0`. Then every morphism of
functors `E ⁰ ⟶ G ⁰` extends uniquely to a morphism of `δ`-functors `E ⟶ G`. -/
@[sga "3 I 5.2.1" "partial"]
private theorem existsUnique_of_effaceable (E G : DeltaFunctor 𝒜 ℬ) (Mo : ℕ → 𝒜 → 𝒜)
    (uu : ∀ (n : ℕ) (A : 𝒜), A ⟶ Mo n A) (hmono : ∀ n A, Mono (uu n A))
    (hzero : ∀ n A, (E.obj (n + 1)).map (uu n A) = 0) (t₀ : E.obj 0 ⟶ G.obj 0) :
    ∃! t : ∀ n : ℕ, E.obj n ⟶ G.obj n, t 0 = t₀ ∧
      ∀ {S : ShortComplex 𝒜} (hS : S.ShortExact) (n : ℕ),
        (t n).app S.X₃ ≫ G.δ hS n = E.δ hS n ≫ (t (n + 1)).app S.X₁ := by
  refine ⟨fun n => Nat.rec (motive := fun n => E.obj n ⟶ G.obj n) t₀
    (fun n tn => step E G n (Mo n) (uu n) (hmono n) (hzero n) tn) n, ⟨rfl, ?_⟩, ?_⟩
  · intro S hS n
    exact step_δ E G n (Mo n) (uu n) (hmono n) (hzero n) _ hS
  · rintro t' ⟨h0, hcompat⟩
    funext m
    induction m with
    | zero => exact h0
    | succ n ih =>
      change t' (n + 1) = step E G n (Mo n) (uu n) (hmono n) (hzero n)
        (Nat.rec (motive := fun n => E.obj n ⟶ G.obj n) t₀
          (fun n tn => step E G n (Mo n) (uu n) (hmono n) (hzero n) tn) n)
      rw [← ih]
      ext A
      have := epi_δ_cokerSC E n (Mo n) (uu n) (hmono n) (hzero n) A
      rw [← cancel_epi (E.δ (shortExact_cokerSC (uu n A) (hmono n A)) n), step_app,
        stepApp_spec E G n (Mo n) (uu n) (hmono n) (hzero n) (t' n) A]
      exact (hcompat (shortExact_cokerSC (uu n A) (hmono n A)) n).symm

end DeltaFunctor

set_option maxHeartbeats 1600000 in
-- The two `δ`-functor structures compared here are stated with different, definitionally equal,
-- spellings of the functors `R ⁱ F`: `H ⁱ ∘ RF ∘ (·[0])` on this side and `G ⋙ H⁰.shift i` in
-- [Stacks, Tag 05SR], and the shift sequence of `H ⁰` has to be unfolded to identify them.
open ShortComplex Pretriangulated in
/-- **The higher right derived functors form a universal `δ`-functor: the enough-injectives
case** of [Stacks, Tag 05TE]. The tag itself, which assumes only that `RF : D⁺(𝒜) ⥤ D⁺(ℬ)` is
everywhere defined, is
`CategoryTheory.Functor.isDeltaFunctor_and_isUniversal_of_isRightDerivable`; here enough
injectives is assumed instead, a strictly stronger hypothesis under which the hypothesis of part (2)
always holds (an injective object is right acyclic), and `RF` is the chosen
`Functor.rightDerivedFunctorPlus`.
Let `F : 𝒜 ⥤ ℬ` be an additive functor between abelian categories, where `𝒜` has enough
injectives, so that `RF : D⁺(𝒜) ⥤ D⁺(ℬ)` is everywhere defined and `R ⁱ F = H ⁱ ∘ RF ∘ (·[0])`.
Let `h` be a `δ`-functor structure on `A ↦ RF(A[0]) : 𝒜 ⥤ D⁺(ℬ)`, and let `δ` be the connecting
morphism `R ⁱ F(C) ⟶ R ⁱ⁺¹ F(A)` that the homology sequence of its distinguished triangles
attaches to a short exact sequence `0 ⟶ A ⟶ B ⟶ C ⟶ 0` of `𝒜`. Then
1. `{R ⁱ F, δ}_{i ≥ 0}` is a cohomological `δ`-functor from `𝒜` to `ℬ`: the `R ⁱ F` are additive,
   the long sequence `0 ⟶ R ⁰ F(A) ⟶ R ⁰ F(B) ⟶ R ⁰ F(C) ⟶ R ¹ F(A) ⟶ ⋯` is exact, and `δ` is
   natural in the short exact sequence; and
2. if every object of `𝒜` admits a monomorphism into an object right acyclic for `F`, then
   `{R ⁱ F, δ}_{i ≥ 0}` is a universal `δ`-functor: for every `δ`-functor `{G ⁱ, δ_G}_{i ≥ 0}`
   from `𝒜` to `ℬ` and every `t₀ : R ⁰ F ⟶ G ⁰` there is a unique family `t ⁱ : R ⁱ F ⟶ G ⁱ`
   commuting with `δ` and `δ_G` and with `t ⁰ = t₀`. -/
public theorem rightDerivedPlus_isDeltaFunctor_and_isUniversal
    {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] (F : C ⥤ D) [F.Additive] [EnoughInjectives C]
    (h : DeltaFunctorStructure C (DerivedCategory.Plus D)
      (DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus))
    (δ : ∀ {S : ShortComplex C}, S.ShortExact → ∀ i : ℕ,
      (F.rightDerivedPlus i).obj S.X₃ ⟶ (F.rightDerivedPlus (i + 1)).obj S.X₁)
    (hδ : ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ), δ hS i =
      (DerivedCategory.Plus.homologyFunctor D 0).homologySequenceδ
        (Triangle.mk
          ((DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus).map S.f)
          ((DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus).map S.g)
          (h.δ hS)) i (i + 1) rfl) :
    ((∀ i : ℕ, (F.rightDerivedPlus i).Additive) ∧
      (∀ {S : ShortComplex C}, S.ShortExact → Mono ((F.rightDerivedPlus 0).map S.f)) ∧
      (∀ {S : ShortComplex C} (_ : S.ShortExact) (i : ℕ),
        ∃ hz : (F.rightDerivedPlus i).map S.f ≫ (F.rightDerivedPlus i).map S.g = 0,
          (ShortComplex.mk _ _ hz).Exact) ∧
      (∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
        ∃ hz : (F.rightDerivedPlus i).map S.g ≫ δ hS i = 0,
          (ShortComplex.mk _ _ hz).Exact) ∧
      (∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
        ∃ hz : δ hS i ≫ (F.rightDerivedPlus (i + 1)).map S.f = 0,
          (ShortComplex.mk _ _ hz).Exact) ∧
      (∀ {S S' : ShortComplex C} (hS : S.ShortExact) (hS' : S'.ShortExact) (φ : S ⟶ S') (i : ℕ),
        (F.rightDerivedPlus i).map φ.τ₃ ≫ δ hS' i =
          δ hS i ≫ (F.rightDerivedPlus (i + 1)).map φ.τ₁)) ∧
    ((∀ A : C, ∃ (I : C) (u : A ⟶ I), Mono u ∧ F.rightAcyclic I) →
      ∀ (G : ℕ → C ⥤ D) (_ : ∀ i, (G i).Additive)
        (δG : ∀ {S : ShortComplex C}, S.ShortExact → ∀ i : ℕ,
          (G i).obj S.X₃ ⟶ (G (i + 1)).obj S.X₁),
        (∀ {S : ShortComplex C}, S.ShortExact → Mono ((G 0).map S.f)) →
        (∀ {S : ShortComplex C} (_ : S.ShortExact) (i : ℕ),
          ∃ hz : (G i).map S.f ≫ (G i).map S.g = 0, (ShortComplex.mk _ _ hz).Exact) →
        (∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
          ∃ hz : (G i).map S.g ≫ δG hS i = 0, (ShortComplex.mk _ _ hz).Exact) →
        (∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
          ∃ hz : δG hS i ≫ (G (i + 1)).map S.f = 0, (ShortComplex.mk _ _ hz).Exact) →
        (∀ {S S' : ShortComplex C} (hS : S.ShortExact) (hS' : S'.ShortExact) (φ : S ⟶ S')
          (i : ℕ), (G i).map φ.τ₃ ≫ δG hS' i = δG hS i ≫ (G (i + 1)).map φ.τ₁) →
        ∀ t₀ : F.rightDerivedPlus 0 ⟶ G 0,
          ∃! t : ∀ i : ℕ, F.rightDerivedPlus i ⟶ G i,
            t 0 = t₀ ∧ ∀ {S : ShortComplex C} (hS : S.ShortExact) (i : ℕ),
              (t i).app S.X₃ ≫ δG hS i = δ hS i ≫ (t (i + 1)).app S.X₁) := by
  -- Part (1): the `δ`-functor structure, [Stacks, Tag 05SR] applied to `H ⁰`.
  have hH : ∀ A : C, IsZero (((DerivedCategory.Plus.homologyFunctor D 0).shift (-1 : ℤ)).obj
      ((DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus).obj A)) := fun A ↦
    ((isZero_and_preservesFiniteLimits_and_isIso_iff_preservesFiniteLimits F
      F.rightDerivedFunctorPlus F.rightDerivedFunctorPlusUnith).1 (-1) (by norm_num)).obj A
  have part1 := DeltaFunctorStructure.isCohomologicalDeltaFunctor_comp_shift h
    (DerivedCategory.Plus.homologyFunctor D 0) hH δ hδ
  obtain ⟨hadd, hmono0, hex₂, hexl, hexr, hnat⟩ := part1
  refine ⟨⟨hadd, hmono0, hex₂, hexl, hexr, hnat⟩, ?_⟩
  -- Part (2): universality, by Grothendieck's criterion.
  intro heff Gf Gadd δG _ _ Gexl Gexr Gnat t₀
  let E : DeltaFunctor C D :=
    { obj := fun i => F.rightDerivedPlus i
      additive := hadd
      δ := fun hS i => δ hS i
      exact_δ_left := fun hS i => hexl hS i
      exact_δ_right := fun hS i => hexr hS i
      δ_naturality := fun hS hS' φ i => hnat hS hS' φ i }
  let Gd : DeltaFunctor C D :=
    { obj := Gf
      additive := Gadd
      δ := fun hS i => δG hS i
      exact_δ_left := fun hS i => Gexl hS i
      exact_δ_right := fun hS i => Gexr hS i
      δ_naturality := fun hS hS' φ i => Gnat hS hS' φ i }
  choose Mo uu hmono hacyc using heff
  refine existsUnique_of_effaceable E Gd (fun _ A => Mo A) (fun _ A => uu A)
    (fun _ A => hmono A) (fun n A => ?_) t₀
  have h015C := (rightAcyclic_iff_isIso_and_isZero_rightDerivedPlus F (Mo A)).1.mp (hacyc A)
  exact (h015C.2 ((n : ℤ) + 1) (by positivity)).eq_zero_of_tgt _

end CategoryTheory.Functor

/-! ### Right derived functors move to the right -/

namespace DCAG.RightDerivedMovesRight

open CategoryTheory Limits CochainComplex

universe v u v' u'

section IsGE

variable {B : Type u} [Category.{v} B] [Abelian B] [HasDerivedCategory B]

/-- **`IsGE` passes to retracts.** If `X` is a retract of `Y` and `Y` is `≥ n`, then `X` is `≥ n`:
in each degree `< n` the identity of `H ⁱ(X)` factors through `H ⁱ(Y) = 0`. -/
lemma isGE_of_retract {X Y : DerivedCategory B} (i : X ⟶ Y) (p : Y ⟶ X)
    (hip : i ≫ p = 𝟙 X) (n : ℤ) (hY : Y.IsGE n) : X.IsGE n := by
  rw [DerivedCategory.isGE_iff]
  intro j hj
  have hzero : IsZero ((DerivedCategory.homologyFunctor B j).obj Y) :=
    DerivedCategory.isZero_of_isGE Y n j hj
  rw [Limits.IsZero.iff_id_eq_zero]
  have hmap := congrArg (DerivedCategory.homologyFunctor B j).map hip
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at hmap
  rw [← hmap, hzero.eq_of_tgt ((DerivedCategory.homologyFunctor B j).map i) 0, zero_comp]

end IsGE

end DCAG.RightDerivedMovesRight

end

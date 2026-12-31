/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.Order.OrderIsoNat

/-!
# A quotient of `L (R F)` with the same direct image as `F`

Let `L ⊣ R` be an adjunction of abelian categories, `P` a property of objects closed under kernels
and cokernels, and `C` a property that implies `P`, is closed under extensions and under the
quotients that have `P`, and holds for `L (R M)` whenever `M` has `P`. If `F` has `P` and the
subobjects with `P` of the kernel of the counit `L (R F) ⟶ F` satisfy the ascending chain
condition, then there is a subobject `A'` of `L (R F)` with `C` such that the counit induces a
morphism `c` from the quotient to `F` whose image under `R` is an isomorphism.

## Main results

* `CategoryTheory.Adjunction.exists_cokernel_hom_isIso_map`: the existence of `A'` and `c`.

## Tags

adjunction, counit, ascending chain condition
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Limits

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]

section Quotient

variable {A' E F : A} (ε : E ⟶ F) (a : A' ⟶ kernel ε)

/-- The kernel of `ε` modulo `a` is the kernel of the morphism that `ε` induces on the quotient
by `a`. -/
private lemma exact_cokernelDesc :
    (ShortComplex.mk (cokernel.desc a (kernel.ι ε ≫ cokernel.π (a ≫ kernel.ι ε))
        (by rw [← Category.assoc, cokernel.condition]))
      (cokernel.desc (a ≫ kernel.ι ε) ε (by simp)) (by ext; simp)).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro W x hx
  obtain ⟨W', p, hp, y, hy⟩ :=
    surjective_up_to_refinements_of_epi (cokernel.π (a ≫ kernel.ι ε)) x
  have h : y ≫ ε = 0 := by
    rw [← cokernel.π_desc (a ≫ kernel.ι ε) ε (by simp), ← Category.assoc, ← hy, Category.assoc]
    exact (p ≫= hx).trans comp_zero
  exact ⟨W', p, hp, kernel.lift ε y h ≫ cokernel.π a, by simp [hy]⟩

private lemma mono_cokernelDesc [Mono a] :
    Mono (cokernel.desc a (kernel.ι ε ≫ cokernel.π (a ≫ kernel.ι ε))
      (by rw [← Category.assoc, cokernel.condition])) := by
  refine Preadditive.mono_of_cancel_zero _ fun {W} x hx ↦ ?_
  obtain ⟨W', p, hp, y, hy⟩ := surjective_up_to_refinements_of_epi (cokernel.π a) x
  have h : (y ≫ kernel.ι ε) ≫ cokernel.π (a ≫ kernel.ι ε) = 0 := by
    have := p ≫= hx
    rwa [← Category.assoc, hy, Category.assoc, cokernel.π_desc, comp_zero,
      ← Category.assoc] at this
  let S := ShortComplex.mk (a ≫ kernel.ι ε) _ (cokernel.condition (a ≫ kernel.ι ε))
  have hS : S.Exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
  have : Mono S.f := inferInstanceAs (Mono (a ≫ kernel.ι ε))
  have hz : hS.lift _ h ≫ a = y := by
    rw [← cancel_mono (kernel.ι ε), Category.assoc]
    exact hS.lift_f _ h
  rw [← cancel_epi p, hy, ← hz, Category.assoc, cokernel.condition, comp_zero, comp_zero]

end Quotient

private lemma mono_pullback_lift {A' K M : A} (a : A' ⟶ K) [Mono a] (g : M ⟶ cokernel a) :
    Mono (pullback.lift a 0 (by simp) : A' ⟶ pullback (cokernel.π a) (Abelian.image.ι g)) :=
  mono_of_mono_fac (pullback.lift_fst a 0 (by simp))

/-- The preimage in `K` of the image of `g : M ⟶ K / A'` is an extension of this image by `A'`. -/
private lemma shortExact_pullback_image {A' K M : A} (a : A' ⟶ K) [Mono a] (g : M ⟶ cokernel a) :
    (ShortComplex.mk
      (pullback.lift a 0 (by simp) : A' ⟶ pullback (cokernel.π a) (Abelian.image.ι g))
      (pullback.snd _ _) (by simp)).ShortExact where
  exact := by
    have := mono_pullback_lift a g
    refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ fun {W} t ht ↦ ?_)
    have h : (t ≫ pullback.fst _ _) ≫ cokernel.π a = 0 := by
      dsimp at ht
      rw [Category.assoc, pullback.condition, ← Category.assoc, ht, zero_comp]
    let S := ShortComplex.mk a _ (cokernel.condition a)
    have hS : S.Exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
    have : Mono S.f := inferInstanceAs (Mono a)
    refine ⟨hS.lift _ h, pullback.hom_ext ?_ ?_⟩
    · rw [Category.assoc, pullback.lift_fst]
      exact hS.lift_f _ h
    · simpa using ht.symm
  mono_f := mono_pullback_lift a g
  epi_g := inferInstanceAs (Epi (pullback.snd (cokernel.π a) (Abelian.image.ι g)))

variable (P C : ObjectProperty A) [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderKernels]
  [P.IsClosedUnderCokernels]
  [C.IsClosedUnderIsomorphisms] [C.IsClosedUnderExtensions]

omit [P.IsClosedUnderCokernels] [C.IsClosedUnderIsomorphisms] [C.IsClosedUnderExtensions] in
/-- The zero subobject of an object with `P` has `C`, if `C` is nonempty and closed under quotients
with `P`. -/
private lemma prop_coe_bot (hq : ∀ ⦃M N : A⦄ (p : M ⟶ N) [Epi p], C M → P N → C N) {K : A}
    (hK : P K) (hC : ∃ M, C M) : C ((⊥ : Subobject K) : A) := by
  obtain ⟨M, hM⟩ := hC
  have hz : IsZero ((⊥ : Subobject K) : A) := (isZero_zero A).of_iso Subobject.botCoeIsoZero
  have : Epi (0 : M ⟶ ((⊥ : Subobject K) : A)) := ⟨fun _ _ _ ↦ hz.eq_of_src _ _⟩
  exact hq (0 : M ⟶ _) hM
    (P.prop_of_iso ((isZero_kernel_of_mono (𝟙 K)).iso hz) (P.prop_kernel _ hK hK))

/-- If the subobjects of `K` with `P` satisfy the ascending chain condition, there is a
subobject `a` of `K` with `C` such that every morphism from an object with `C` to `K / a` is
zero. -/
lemma exists_mono_forall_hom_cokernel_eq_zero (hCP : C ≤ P)
    (hq : ∀ ⦃M N : A⦄ (p : M ⟶ N) [Epi p], C M → P N → C N) {K : A} (hK : P K)
    (hC : ∃ M, C M)
    (hacc : ∀ G : ℕ → Subobject K, (∀ n, P (G n : A)) → Monotone G →
      ∃ n, ∀ m, n ≤ m → G m = G n) :
    ∃ (A' : A) (a : A' ⟶ K), Mono a ∧ C A' ∧ ∀ (M : A) (g : M ⟶ cokernel a), C M → g = 0 := by
  have hwf : WellFoundedGT {B : Subobject K // C (B : A)} := by
    rw [wellFoundedGT_iff_monotone_chain_condition]
    intro G
    obtain ⟨n, hn⟩ := hacc (fun n ↦ (G n).1) (fun n ↦ hCP _ (G n).2) fun i j h ↦ G.monotone h
    exact ⟨n, fun m hm ↦ Subtype.ext (hn m hm).symm⟩
  obtain ⟨⟨B, hB⟩, -, hmax⟩ := WellFounded.has_min
    (wellFounded_gt (α := {B : Subobject K // C (B : A)})) Set.univ
      ⟨⟨⊥, prop_coe_bot P C hq hK hC⟩, trivial⟩
  refine ⟨B, B.arrow, inferInstance, hB, fun M g hM ↦ ?_⟩
  have hI : C (Abelian.image g) :=
    hq (Abelian.factorThruImage g) hM
      (P.prop_kernel _ (P.prop_cokernel _ (hCP _ hB) hK) (P.prop_cokernel _ (hCP _ hM)
        (P.prop_cokernel _ (hCP _ hB) hK)))
  have hS := shortExact_pullback_image B.arrow g
  let j := pullback.fst (cokernel.π B.arrow) (Abelian.image.ι g)
  have hQ : C ((Subobject.mk j : Subobject K) : A) :=
    C.prop_of_iso (Subobject.underlyingIso j).symm (C.prop_X₂_of_shortExact hS hB hI)
  have hle : B ≤ Subobject.mk j :=
    Subobject.le_mk_of_comm (pullback.lift B.arrow 0 (by simp)) (by simp [j])
  have heq : Subobject.mk j ≤ B := by
    by_contra hlt
    exact hmax ⟨_, hQ⟩ trivial (lt_of_le_not_ge hle hlt)
  have hj : j ≫ cokernel.π B.arrow = 0 := by
    rw [← Subobject.ofMkLE_arrow heq, Category.assoc, cokernel.condition, comp_zero]
  have hι : Abelian.image.ι g = 0 := by
    have : Epi (pullback.snd (cokernel.π B.arrow) (Abelian.image.ι g)) := hS.epi_g
    rw [← cancel_epi (pullback.snd (cokernel.π B.arrow) (Abelian.image.ι g)),
      ← pullback.condition, comp_zero]
    exact hj
  rw [← Abelian.image.fac g, hι, comp_zero]

variable {B : Type u₂} [Category.{v₂} B] [Abelian B] {L : B ⥤ A} {R : A ⥤ B}

/-- If the right adjoint `R` kills the kernel of `ε` modulo `a`, then the image under `R` of the
morphism that `ε` induces on the quotient by `a` is a monomorphism. -/
private lemma Adjunction.mono_map_cokernelDesc (adj : L ⊣ R) {A' E F : A} (ε : E ⟶ F)
    (a : A' ⟶ kernel ε) [Mono a] (hRD : IsZero (R.obj (cokernel a))) :
    Mono (R.map (cokernel.desc (a ≫ kernel.ι ε) ε (by simp))) := by
  have := adj.isLeftAdjoint
  have := adj.isRightAdjoint
  have : L.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_isLeftAdjoint L
  have : R.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_isRightAdjoint R
  refine Preadditive.mono_of_cancel_zero _ fun {W} t ht ↦ ?_
  have := mono_cokernelDesc ε a
  have hzero' (N : A) : (adj.homEquiv W N).symm 0 = 0 := by
    rw [adj.homEquiv_counit, L.map_zero, zero_comp]
  have ht' : (adj.homEquiv _ _).symm t ≫ cokernel.desc (a ≫ kernel.ι ε) ε (by simp) = 0 := by
    rw [← adj.homEquiv_naturality_right_symm, ht, hzero']
  let x := (exact_cokernelDesc ε a).lift _ ht'
  have hx : x = 0 := (adj.homEquiv _ _).injective (hRD.eq_of_tgt _ _)
  apply (adj.homEquiv _ _).symm.injective
  rw [← (exact_cokernelDesc ε a).lift_f _ ht', hzero']
  exact (congrArg (· ≫ _) hx).trans zero_comp

/-- Let `L ⊣ R` be an adjunction of abelian categories, `P` closed under kernels and cokernels,
and `C ≤ P` closed under extensions and under quotients with `P`, with `C (L (R M))` for all `M`
with `P`. If `F` has `P` and the subobjects with `P` of the kernel of the counit of `F` satisfy
the ascending chain condition, then `L (R F)` has a subobject `A'` with `C` such that the counit
induces a morphism `c` from the quotient to `F` for which `R.map c` is an isomorphism. -/
theorem Adjunction.exists_cokernel_hom_isIso_map (adj : L ⊣ R) (hCP : C ≤ P)
    (hq : ∀ ⦃M N : A⦄ (p : M ⟶ N) [Epi p], C M → P N → C N)
    (hLR : ∀ M, P M → C (L.obj (R.obj M))) {F : A} (hF : P F)
    (hacc : ∀ G : ℕ → Subobject (kernel (adj.counit.app F)), (∀ n, P (G n : A)) → Monotone G →
      ∃ n, ∀ m, n ≤ m → G m = G n) :
    ∃ (A' : A) (i : A' ⟶ L.obj (R.obj F)) (c : cokernel i ⟶ F),
      Mono i ∧ C A' ∧ cokernel.π i ≫ c = adj.counit.app F ∧ IsIso (R.map c) := by
  have := adj.isLeftAdjoint
  have := adj.isRightAdjoint
  have : L.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_isLeftAdjoint L
  have : R.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_isRightAdjoint R
  let ε := adj.counit.app F
  have hK : P (kernel ε) := P.prop_kernel _ (hCP _ (hLR F hF)) hF
  obtain ⟨A', a, ha, hA', hzero⟩ :=
    exists_mono_forall_hom_cokernel_eq_zero P C hCP hq hK ⟨_, hLR F hF⟩ hacc
  have hD : P (cokernel a) := P.prop_cokernel _ (hCP _ hA') hK
  have hRD : IsZero (R.obj (cokernel a)) := by
    rw [IsZero.iff_id_eq_zero, ← adj.right_triangle_components,
      hzero _ (adj.counit.app (cokernel a)) (hLR _ hD), R.map_zero, comp_zero]
  let c : cokernel (a ≫ kernel.ι ε) ⟶ F := cokernel.desc _ ε (by simp)
  have hc : cokernel.π (a ≫ kernel.ι ε) ≫ c = ε := cokernel.π_desc _ _ _
  refine ⟨A', a ≫ kernel.ι ε, c, inferInstance, hA', hc, ?_⟩
  have : Mono (R.map c) := adj.mono_map_cokernelDesc ε a hRD
  have : IsSplitEpi (R.map c) :=
    ⟨⟨adj.unit.app _ ≫ R.map (cokernel.π _), by
      rw [Category.assoc, ← R.map_comp, hc, adj.right_triangle_components]⟩⟩
  exact isIso_of_mono_of_isSplitEpi _

end CategoryTheory

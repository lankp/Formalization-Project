/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ToricSchemes.MonoidSubalgebra
public import SchemeTheory.ToricSchemes.Translation
import Preliminaries.CommutativeAlgebra.MonoidAlgebra.UniqueFactorization

/-!
# Stable affine open subschemes of a toric variety

A nonempty open subscheme of a toric variety that is stable under the torus contains the torus.
If it is affine, its ring is $k[σ^∨ ∩ M]$ for a unique strongly convex rational cone `σ`.

## Main results

* `DCAG.Toric.top_le_preimage_of_isStable`: a nonempty stable open subscheme contains the
  torus.
* `DCAG.Toric.existsUnique_isRationalCone`: the ring of a stable affine open subscheme.

## Tags

toric variety, affine toric variety, rational cone
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u

namespace DCAG.Toric

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

/-- A nonempty open subset of the spectrum of $k[M]$ that is its own inverse image under all
rescalings of the characters is everything. -/
theorem eq_top_of_forall_rescale_preimage_eq [Infinite k] [Module.Free ℤ M] [Module.Finite ℤ M]
    {V : (Spec (.of (AddMonoidAlgebra k M))).Opens}
    (hV : ∀ t : Multiplicative M →* k,
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.rescale t).toRingHom) ⁻¹ᵁ V = V)
    (hne : V ≠ ⊥) : V = ⊤ := by
  have := AddMonoidAlgebra.isDomain k M
  let C : Set (PrimeSpectrum (AddMonoidAlgebra k M)) := (V.1)ᶜ
  have hC : PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal C : Set _) = C := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
    exact V.isOpen.isClosed_compl.closure_eq
  let J : Submodule k (AddMonoidAlgebra k M) :=
    (PrimeSpectrum.vanishingIdeal C).restrictScalars k
  have hJ (t : Multiplicative M →* k) : ∀ f ∈ J, AddMonoidAlgebra.rescale t f ∈ J := by
    intro f hf
    refine (PrimeSpectrum.mem_vanishingIdeal _ _).2 fun x hx ↦ ?_
    refine (PrimeSpectrum.mem_vanishingIdeal _ _).1 hf
      (PrimeSpectrum.comap (AddMonoidAlgebra.rescale t).toRingHom x) fun hx' ↦ hx ?_
    rw [← hV t]
    exact hx'
  obtain ⟨x, hx⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty V).1 hne
  have h1 : ∃ f ∈ J, f ≠ 0 := by
    by_contra! H
    have h2 : (PrimeSpectrum.vanishingIdeal C : Ideal _) = ⊥ := eq_bot_iff.2 fun f hf ↦ H f hf
    have h3 : (x : PrimeSpectrum (AddMonoidAlgebra k M)) ∈ C := by
      rw [← hC, h2, PrimeSpectrum.zeroLocus_bot]
      trivial
    exact h3 hx
  obtain ⟨f, hf, hf0⟩ := h1
  obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.2
    fun h ↦ hf0 (AddMonoidAlgebra.coeff_injective h)
  have h2 := AddMonoidAlgebra.single_mem_of_forall_rescale_mem hJ hf hm
  have h3 : (1 : AddMonoidAlgebra k M) ∈ PrimeSpectrum.vanishingIdeal C := by
    have := (PrimeSpectrum.vanishingIdeal C).mul_mem_left (AddMonoidAlgebra.single (-m) (1 : k)) h2
    simpa [AddMonoidAlgebra.single_mul_single, ← AddMonoidAlgebra.one_def] using this
  refine TopologicalSpace.Opens.ext (Set.compl_empty_iff.1 ?_)
  refine hC.symm.trans ?_
  rw [(Ideal.eq_top_iff_one _).2 h3]
  exact PrimeSpectrum.zeroLocus_univ

variable {Z : Over (Spec (.of k))} [ModObj (splitTorus k M) Z]

/-- A nonempty open subscheme of a toric variety that is its own inverse image under the
translations by the points of the torus contains the torus. -/
theorem top_le_preimage_of_forall_translate_preimage [Infinite k] [Module.Free ℤ M]
    [Module.Finite ℤ M] (i : splitTorus k M ⟶ Z) [IsToricVariety i] {W : Z.left.Opens}
    (hW : ∀ p : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M,
      (ModObj.translate Z p).left ⁻¹ᵁ W = W) (hne : W ≠ ⊥) :
    ⊤ ≤ i.left ⁻¹ᵁ W := by
  have := AddMonoidAlgebra.isDomain k M
  refine (eq_top_of_forall_rescale_preimage_eq (V := i.left ⁻¹ᵁ W) (fun t ↦ ?_) ?_).ge
  · have h1 := congrArg (fun f ↦ f ⁻¹ᵁ W) (spec_rescale_comp i t)
    exact h1.trans (congrArg (i.left ⁻¹ᵁ ·) (hW (torusPoint t)))
  · have h1 : (i.left.opensRange : Set Z.left).Nonempty :=
      ⟨_, (Classical.arbitrary (Spec (.of (AddMonoidAlgebra k M))) : splitTorus k M |>.left), rfl⟩
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := nonempty_preirreducible_inter i.left.opensRange.isOpen W.isOpen h1
      ((TopologicalSpace.Opens.ne_bot_iff_nonempty W).1 hne)
    exact (TopologicalSpace.Opens.ne_bot_iff_nonempty _).2 ⟨x, hx⟩

/-- A nonempty open subscheme of a toric variety that is stable under the torus contains the
torus. -/
theorem top_le_preimage_of_isStable [Infinite k] [Module.Free ℤ M] [Module.Finite ℤ M]
    (i : splitTorus k M ⟶ Z) [IsToricVariety i] {W : Z.left.Opens}
    (hW : IsStable (splitTorus k M) W) (hne : W ≠ ⊥) :
    ⊤ ≤ i.left ⁻¹ᵁ W :=
  top_le_preimage_of_forall_translate_preimage i hW.translate_preimage hne

/-- The functions on an open subscheme `W` that contains the torus, as a subalgebra of $k[M]$. -/
noncomputable def functionSubalgebra (i : splitTorus k M ⟶ Z) (W : Z.left.Opens)
    (h : ⊤ ≤ i.left ⁻¹ᵁ W) : Subalgebra k (AddMonoidAlgebra k M) where
  toSubsemiring := (restrictTorus i W h).range.toSubsemiring
  algebraMap_mem' a := ⟨_, congr($(Scheme.Hom.appLE_comp_appSpec_eq
    (A := .of (AddMonoidAlgebra k M)) i.left h Z.hom (Over.w i)) a)⟩

/-- The functions on an affine open subscheme that contains the torus form an algebra of finite
type. -/
theorem finiteType_functionSubalgebra (i : splitTorus k M ⟶ Z) [IsToricVariety i]
    {W : Z.left.Opens} (hW : IsAffineOpen W) (h : ⊤ ≤ i.left ⁻¹ᵁ W) :
    Algebra.FiniteType k (functionSubalgebra i W h) := by
  let g : .of k ⟶ Γ(Z.left, W) := (Scheme.ΓSpecIso (.of k)).inv ≫ Z.hom.appLE ⊤ W le_top
  have hg : g.hom.FiniteType :=
    (Z.hom.finiteType_appLE (isAffineOpen_top _) hW le_top).comp
      (.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2)
  let : Algebra k Γ(Z.left, W) := g.hom.toAlgebra
  have : Algebra.FiniteType k Γ(Z.left, W) := hg
  let φ : Γ(Z.left, W) →ₐ[k] functionSubalgebra i W h :=
    { (restrictTorus i W h).rangeRestrict with
      commutes' a := Subtype.ext congr($(Scheme.Hom.appLE_comp_appSpec_eq
        (A := .of (AddMonoidAlgebra k M)) i.left h Z.hom (Over.w i)) a) }
  exact .of_surjective φ (restrictTorus i W h).rangeRestrict_surjective

/-- **The ring of a stable affine open subscheme.**  Let `W` be an affine open subscheme of a toric
variety that is stable under the torus and contains it.  Then the functions on `W` are determined
by their restriction to the torus, and the ring of these restrictions is $k[σ^∨ ∩ M]$ for a unique
strongly convex rational cone `σ`. -/
theorem existsUnique_isRationalCone [Infinite k] [Module.Free ℤ M] [Module.Finite ℤ M]
    (i : splitTorus k M ⟶ Z) [IsToricVariety i] {W : Z.left.Opens} (hW : IsAffineOpen W)
    (hs : IsStable (splitTorus k M) W) (hT : ⊤ ≤ i.left ⁻¹ᵁ W) :
    Function.Injective (restrictTorus i W hT) ∧
    ∃! σ : PointedCone ℝ (ℝ ⊗[ℤ] Module.Dual ℤ M), IsRationalCone σ ∧
      (restrictTorus i W hT).range = (monoidSubalgebra k (dualMonoid σ)).toSubring := by
  have := AddMonoidAlgebra.isDomain k M
  let j : Spec (.of (AddMonoidAlgebra k M)) ⟶ Z.left := i.left
  have : IsOpenImmersion j := IsToricVariety.toIsOpenImmersion (i := i)
  have hinj : Function.Injective (restrictTorus i W hT) :=
    Scheme.Hom.appSpec_injective j hT
  refine ⟨hinj, ?_⟩
  let A := functionSubalgebra i W hT
  have : Nonempty W := ⟨⟨_, hT (x := Classical.arbitrary (Spec (.of (AddMonoidAlgebra k M))))
    trivial⟩⟩
  have : IsIntegrallyClosed Γ(Z.left, W) :=
    (isNormal_iff_forall_affineOpen_normal Z.left).1 inferInstance ⟨W, hW⟩ this
  have : IsIntegrallyClosed A :=
    .of_equiv (RingEquiv.ofBijective ((restrictTorus i W hT).codRestrict A fun _ ↦ ⟨_, rfl⟩)
      ⟨fun _ _ h ↦ hinj congr(($h).1), (restrictTorus i W hT).rangeRestrict_surjective⟩)
  have := finiteType_functionSubalgebra i hW hT
  obtain ⟨σ, h1, h2⟩ := existsUnique_isRationalCone_eq_monoidSubalgebra (A := A) ℝ
    (fun t f hf ↦ rescale_mem_range_restrictTorus i hs hT t hf)
    (fun u ↦ by
      obtain ⟨b, hb, hb0, h⟩ := Scheme.Hom.exists_mul_mem_range_appSpec j hT hW
        (AddMonoidAlgebra.single u 1)
      exact ⟨b, hb, hb0, h⟩)
  have key (τ : PointedCone ℝ (ℝ ⊗[ℤ] Module.Dual ℤ M)) :
      (restrictTorus i W hT).range = (monoidSubalgebra k (dualMonoid τ)).toSubring ↔
        A = monoidSubalgebra k (dualMonoid τ) :=
    ⟨fun h ↦ SetLike.ext fun x ↦ (SetLike.ext_iff.1 h x), fun h ↦ SetLike.ext fun x ↦
      (SetLike.ext_iff.1 h x)⟩
  exact ⟨σ, ⟨h1.1, (key σ).2 h1.2⟩, fun τ hτ ↦ h2 τ ⟨hτ.1, (key τ).1 hτ.2⟩⟩

end DCAG.Toric

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Module/TwoTermComplex/Noetherian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.RingTheory.Flat.EquationalCriterion
import Preliminaries.CommutativeAlgebra.Flat.Prod
public import Preliminaries.MoreOnAlgebra.TwoTermComplex.Basic

/-!
# A finite projective model of a two-term complex of flat modules

Let `R` be a Noetherian ring and `d : C₀ ⟶ C₁` a map of flat `R`-modules with finite kernel and
cokernel. A finite family `c` in `C₁` that generates the cokernel gives a map `φ₁ : R^n ⟶ C₁` such
that `R^n × C₀ ⟶ C₁`, `(k, x) ↦ φ₁ k - d x`, is surjective. Let `K₀` be its kernel. The square from
`K₀ ⟶ R^n` to `d` is a comparison square, and `K₀` is finite projective.

## Main definitions

* `DCAG.TwoTermComplex.FinsuppModel.K₀`, `δ`, `φ₀`, `φ₁`: the model given by a family in `C₁`.

## Main results

* `DCAG.TwoTermComplex.FinsuppModel.isComparisonSquare`: the model is a comparison square.
* `DCAG.TwoTermComplex.FinsuppModel.projective_K₀`: the module `K₀` is projective.
* `DCAG.TwoTermComplex.flat_ker_of_surjective`: the kernel of a surjection of flat modules is flat.

## References

* D. Mumford, *Abelian varieties*, §5, Lemma 1
-/

@[expose] public section

open TensorProduct

universe u

namespace DCAG.TwoTermComplex

variable {R : Type u} [CommRing R]

/-- The kernel of a surjection of flat modules is flat. -/
theorem flat_ker_of_surjective {E P : Type u} [AddCommGroup E] [AddCommGroup P] [Module R E]
    [Module R P] [Module.Flat R E] [Module.Flat R P] (π : E →ₗ[R] P)
    (hπ : Function.Surjective π) : Module.Flat R (LinearMap.ker π) := by
  rw [Module.Flat.iff_rTensor_preserves_injective_linearMap]
  intro N N' _ _ _ _ f hf
  have h1 : Function.Injective ((LinearMap.ker π).subtype.lTensor N) :=
    LinearMap.lTensor_injective_of_exact_of_flat π hπ _ (LinearMap.ker π).subtype_injective
      (LinearMap.exact_subtype_ker_map π) N
  have h2 : Function.Injective (f.rTensor E) :=
    Module.Flat.rTensor_preserves_injective_linearMap f hf
  have hcomm : ((LinearMap.ker π).subtype.lTensor N') ∘ₗ (f.rTensor (LinearMap.ker π)) =
      (f.rTensor E) ∘ₗ ((LinearMap.ker π).subtype.lTensor N) := by
    rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
  have h3 : Function.Injective
      (((LinearMap.ker π).subtype.lTensor N') ∘ₗ (f.rTensor (LinearMap.ker π))) := by
    rw [hcomm]
    exact h2.comp h1
  exact Function.Injective.of_comp h3

namespace FinsuppModel

variable {C₀ C₁ : Type u} [AddCommGroup C₀] [AddCommGroup C₁] [Module R C₀] [Module R C₁]
  (d : C₀ →ₗ[R] C₁) {n : ℕ} (c : Fin n → C₁)

/-- The map `R^n ⟶ C₁` that sends the basis to the family `c`. -/
noncomputable abbrev φ₁ : (Fin n →₀ R) →ₗ[R] C₁ := Finsupp.linearCombination R c

/-- The map `R^n × C₀ ⟶ C₁`, `(k, x) ↦ φ₁ k - d x`. -/
noncomputable abbrev π : ((Fin n →₀ R) × C₀) →ₗ[R] C₁ := (φ₁ c).coprod (-d)

/-- The kernel `K₀` of `π`, which is the fibre product of `φ₁` and `d`. -/
noncomputable abbrev K₀ : Submodule R ((Fin n →₀ R) × C₀) := LinearMap.ker (π d c)

/-- The map `K₀ ⟶ R^n` of the model. -/
noncomputable abbrev δ : K₀ d c →ₗ[R] (Fin n →₀ R) :=
  LinearMap.fst R _ _ ∘ₗ (K₀ d c).subtype

/-- The map `K₀ ⟶ C₀` of the model. -/
noncomputable abbrev φ₀ : K₀ d c →ₗ[R] C₀ := LinearMap.snd R _ _ ∘ₗ (K₀ d c).subtype

/-- The map `(δ, φ₀) : K₀ ⟶ R^n × C₀` is the inclusion of `K₀`. -/
theorem prod_δ_φ₀ : (δ d c).prod (φ₀ d c) = (K₀ d c).subtype := by
  ext x <;> rfl

/-- An element `(k, x)` of `K₀` satisfies `φ₁ k = d x`. -/
private theorem φ₁_eq_of_mem_K₀ {x : (Fin n →₀ R) × C₀} (hx : x ∈ K₀ d c) :
    φ₁ c x.1 = d x.2 :=
  sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hx)

/-- If `π` is surjective, the model is a comparison square. -/
theorem isComparisonSquare (hsurj : Function.Surjective (π d c)) :
    IsComparisonSquare (δ d c) d (φ₀ d c) (φ₁ c) where
  comm := by
    ext ⟨⟨k, x⟩, hx⟩
    exact φ₁_eq_of_mem_K₀ d c hx
  injective := prod_δ_φ₀ d c ▸ Subtype.val_injective
  exact := prod_δ_φ₀ d c ▸ LinearMap.exact_subtype_ker_map _
  surjective := hsurj

/-- If the family `c` generates `C₁` modulo the range of `d`, then `π` is surjective. -/
theorem surjective_π (hc : Submodule.span R (Set.range c) ⊔ LinearMap.range d = ⊤) :
    Function.Surjective (π d c) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← hc]
  refine sup_le ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨(Finsupp.single i 1, 0), by simp⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨(0, -x), by simp⟩

/-- If `R` is Noetherian and the kernel of `d` is finite, then `K₀` is finite. -/
theorem finite_K₀ [IsNoetherianRing R] (hker : Module.Finite R (LinearMap.ker d)) :
    Module.Finite R (K₀ d c) := by
  have hmap : ((⊤ : Submodule R (K₀ d c)).map (δ d c)).FG := IsNoetherian.noetherian _
  have hinf : ((⊤ : Submodule R (K₀ d c)) ⊓ LinearMap.ker (δ d c)).FG := by
    rw [top_inf_eq]
    have e : LinearMap.ker (δ d c) ≃ₗ[R] LinearMap.ker d :=
      LinearEquiv.ofBijective ((φ₀ d c).restrict fun x hx ↦ by
          obtain ⟨⟨⟨k, y⟩, hky⟩, rfl⟩ : ∃ z : K₀ d c, z = x := ⟨x, rfl⟩
          simp only [LinearMap.mem_ker] at hx ⊢
          have hk : k = 0 := hx
          simpa [hk] using (φ₁_eq_of_mem_K₀ d c hky).symm)
        ⟨fun x y hxy ↦ by
          refine Subtype.ext (Subtype.ext ?_)
          have h1 : (x : K₀ d c).1.1 = 0 := LinearMap.mem_ker.mp x.2
          have h2 : (y : K₀ d c).1.1 = 0 := LinearMap.mem_ker.mp y.2
          have h3 : (x : K₀ d c).1.2 = (y : K₀ d c).1.2 := congrArg Subtype.val hxy
          exact Prod.ext (h1.trans h2.symm) h3,
        fun y ↦ ⟨⟨⟨(0, y), by simp [LinearMap.mem_ker.mp y.2]⟩, rfl⟩, rfl⟩⟩
    have : Module.Finite R (LinearMap.ker (δ d c)) := Module.Finite.equiv e.symm
    exact (Submodule.fg_top _).mp (Module.finite_def.mp this)
  exact Module.finite_def.mpr (Submodule.fg_of_fg_map_of_fg_inf_ker (δ d c) hmap hinf)

/-- If `C₀` and `C₁` are flat and `π` is surjective, then `K₀` is flat. -/
theorem flat_K₀ [Module.Flat R C₀] [Module.Flat R C₁] (hsurj : Function.Surjective (π d c)) :
    Module.Flat R (K₀ d c) :=
  have : Module.Flat R ((Fin n →₀ R) × C₀) := Module.Flat.prod
  flat_ker_of_surjective (π d c) hsurj

/-- If `R` is Noetherian, `C₀` and `C₁` are flat, the kernel of `d` is finite and `π` is surjective,
then `K₀` is projective. -/
theorem projective_K₀ [IsNoetherianRing R] [Module.Flat R C₀] [Module.Flat R C₁]
    (hsurj : Function.Surjective (π d c)) (hker : Module.Finite R (LinearMap.ker d)) :
    Module.Projective R (K₀ d c) :=
  have := finite_K₀ d c hker
  have := flat_K₀ d c hsurj
  have := Module.finitePresentation_of_finite R (K₀ d c)
  Module.Flat.projective_of_finitePresentation

end FinsuppModel

/-- If the cokernel of `d` is finite, there is a finite family `c` in `C₁` for which `π` is
surjective. -/
theorem exists_finsuppModel {C₀ C₁ : Type u} [AddCommGroup C₀] [AddCommGroup C₁] [Module R C₀]
    [Module R C₁] (d : C₀ →ₗ[R] C₁) (hcoker : Module.Finite R (C₁ ⧸ LinearMap.range d)) :
    ∃ (n : ℕ) (c : Fin n → C₁), Function.Surjective (FinsuppModel.π d c) := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := C₁ ⧸ LinearMap.range d)
  choose c hc using fun i ↦ Submodule.Quotient.mk_surjective (LinearMap.range d) (s i)
  refine ⟨n, c, FinsuppModel.surjective_π d c ?_⟩
  rw [eq_top_iff]
  intro y _
  have hy : Submodule.Quotient.mk (p := LinearMap.range d) y ∈ Submodule.span R (Set.range s) :=
    hs ▸ Submodule.mem_top
  have : Submodule.span R (Set.range s) =
      (Submodule.span R (Set.range c)).map (LinearMap.range d).mkQ := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 2
    funext i
    exact (hc i).symm
  rw [this] at hy
  obtain ⟨z, hz, hzy⟩ := hy
  have hmem : y - z ∈ LinearMap.range d := by
    rw [← Submodule.Quotient.eq]
    exact hzy.symm
  rw [← add_sub_cancel z y]
  exact Submodule.add_mem_sup hz hmem

end DCAG.TwoTermComplex

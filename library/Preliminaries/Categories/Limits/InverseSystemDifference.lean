/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/InverseSystem/EventuallyConstantDifference.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# The difference map of an inverse system

Let `F` be an inverse system `⋯ ⟶ X₂ ⟶ X₁ ⟶ X₀` in a preadditive category, with transition maps
`fₙ`.  Its difference map is the endomorphism `(xₙ) ↦ (xₙ - fₙ(xₙ₊₁))` of `∏ Xₙ`.  Its kernel is
`lim Xₙ`, its cokernel is `R¹ lim Xₙ`.

## Main definitions

* `CategoryTheory.Limits.inverseSystemLimitKernelForkIsLimit`: the limit is the kernel of the
  difference map.

## Main results

* `CategoryTheory.Limits.isSplitEpi_of_comp_eq_sub`: the difference map is a split epimorphism if
  almost all transition maps are.
* `CategoryTheory.Limits.map_inverseSystemDifference_comp_piComparison`: an additive functor sends
  the difference map to that of the image.

## References

* [Stacks Project, Tag 0BKX](https://stacks.math.columbia.edu/tag/0BKX)
-/

@[expose] public section

namespace CategoryTheory.Limits

variable {D : Type*} [Category* D] [Preadditive D]

section Tower

variable {X : ℕ → D} {f : ∀ n, X (n + 1) ⟶ X n} (N : ℕ) (hf : ∀ n, N ≤ n → IsSplitEpi (f n))
include hf

/-- Let `⋯ ⟶ X₁ ⟶ X₀` be an inverse system in which almost all transition maps `fₙ` are split
epimorphisms.  For every family `pₙ : P ⟶ Xₙ` there is a family `gₙ : P ⟶ Xₙ` with
`gₙ - gₙ₊₁ ≫ fₙ = pₙ`. -/
theorem exists_sub_comp_eq {P : D} (p : ∀ n, P ⟶ X n) :
    ∃ g : ∀ n, P ⟶ X n, ∀ n, g n - g (n + 1) ≫ f n = p n := by
  induction N generalizing X with
  | zero =>
    have (n : ℕ) : IsSplitEpi (f n) := hf n n.zero_le
    exact ⟨Nat.rec 0 fun n g ↦ (g - p n) ≫ section_ (f n), fun n ↦ by simp⟩
  | succ N ih =>
    obtain ⟨g, hg⟩ := ih (X := fun n ↦ X (n + 1)) (f := fun n ↦ f (n + 1))
      (fun n hn ↦ hf (n + 1) (by lia)) fun n ↦ p (n + 1)
    refine ⟨Nat.rec (p 0 + g 0 ≫ f 0) fun n _ ↦ g n, fun n ↦ ?_⟩
    cases n with
    | zero => simp
    | succ n => exact hg n

/-- If almost all transition maps of an inverse system are split epimorphisms, then so is its
difference map `d` on the product `P` of its objects. -/
theorem isSplitEpi_of_comp_eq_sub {P : D} {p : ∀ n, P ⟶ X n} (hP : IsLimit (Fan.mk P p))
    {d : P ⟶ P} (hd : ∀ n, d ≫ p n = p n - p (n + 1) ≫ f n) : IsSplitEpi d := by
  obtain ⟨g, hg⟩ := exists_sub_comp_eq N hf p
  have hs (n : ℕ) : Fan.IsLimit.lift hP g ≫ p n = g n := Fan.IsLimit.fac hP g n
  refine ⟨⟨Fan.IsLimit.lift hP g, Fan.IsLimit.hom_ext hP _ _ fun n ↦ ?_⟩⟩
  change (_ ≫ d) ≫ p n = 𝟙 P ≫ p n
  rw [Category.assoc, hd, Preadditive.comp_sub, ← Category.assoc, hs, hs, hg, Category.id_comp]

omit hf in
/-- Let `H` be an additive functor that preserves the product of an inverse system.  If almost all
transition maps become split epimorphisms under `H`, then so does the difference map. -/
theorem isSplitEpi_map_inverseSystemDifference [HasProduct X] {B : Type*} [Category* B]
    [Preadditive B] (H : D ⥤ B) [H.Additive] [PreservesLimit (Discrete.functor X) H]
    (hf : ∀ n, N ≤ n → IsSplitEpi (H.map (f n))) :
    IsSplitEpi (H.map (Pi.lift fun n ↦ Pi.π X n - Pi.π X (n + 1) ≫ f n)) :=
  isSplitEpi_of_comp_eq_sub (X := fun n ↦ H.obj (X n)) N hf
    (isLimitFanMkObjOfIsLimit H _ _ (productIsProduct X)) fun n ↦ by
      rw [← H.map_comp, Pi.lift_comp_π, H.map_sub, H.map_comp]

end Tower

variable (F : ℕᵒᵖ ⥤ D) [HasProduct fun n : ℕ ↦ F.obj ⟨n⟩]

/-- If almost all transition maps of an inverse system are isomorphisms, then the cokernel of its
difference map vanishes. -/
theorem isZero_cokernel_inverseSystemDifference (N : ℕ)
    (hF : ∀ n, N ≤ n → IsIso (F.map (homOfLE (Nat.le_succ n)).op))
    [HasCokernel (Pi.lift fun n : ℕ ↦ Pi.π (fun n : ℕ ↦ F.obj ⟨n⟩) n -
      Pi.π (fun n : ℕ ↦ F.obj ⟨n⟩) (n + 1) ≫ F.map (homOfLE (Nat.le_succ n)).op)] :
    IsZero (cokernel (Pi.lift fun n : ℕ ↦ Pi.π (fun n : ℕ ↦ F.obj ⟨n⟩) n -
      Pi.π (fun n : ℕ ↦ F.obj ⟨n⟩) (n + 1) ≫ F.map (homOfLE (Nat.le_succ n)).op)) :=
  have := isSplitEpi_of_comp_eq_sub (X := fun n ↦ F.obj ⟨n⟩)
    (f := fun n ↦ F.map (homOfLE (Nat.le_succ n)).op) N
    (fun n hn ↦ have := hF n hn; inferInstance) (productIsProduct _) fun n ↦ Pi.lift_comp_π _ n
  isZero_cokernel_of_epi _

/-- An additive functor sends the difference map of an inverse system to that of the image, up to
the comparison of the products. -/
theorem map_inverseSystemDifference_comp_piComparison {B : Type*} [Category* B] [Preadditive B]
    (H : D ⥤ B) [H.Additive] [HasProduct fun n : ℕ ↦ H.obj (F.obj ⟨n⟩)] :
    H.map (Pi.lift fun n : ℕ ↦ Pi.π (fun n : ℕ ↦ F.obj ⟨n⟩) n -
        Pi.π (fun n : ℕ ↦ F.obj ⟨n⟩) (n + 1) ≫ F.map (homOfLE (Nat.le_succ n)).op) ≫
          piComparison H (fun n : ℕ ↦ F.obj ⟨n⟩) =
      piComparison H (fun n : ℕ ↦ F.obj ⟨n⟩) ≫
        Pi.lift fun n : ℕ ↦ Pi.π (fun n : ℕ ↦ H.obj (F.obj ⟨n⟩)) n -
          Pi.π (fun n : ℕ ↦ H.obj (F.obj ⟨n⟩)) (n + 1) ≫
            H.map (F.map (homOfLE (Nat.le_succ n)).op) :=
  Pi.hom_ext _ _ fun n ↦ by
    rw [Category.assoc, Category.assoc, piComparison_comp_π, ← H.map_comp, Pi.lift_comp_π,
      Pi.lift_comp_π, Preadditive.comp_sub, piComparison_comp_π, piComparison_comp_π_assoc,
      H.map_sub, H.map_comp]

variable [HasLimit F]

/-- The projections of the limit of an inverse system give a morphism to the product, whose
composite with the difference map vanishes. -/
noncomputable def inverseSystemLimitKernelFork :
    KernelFork (Pi.lift fun n : ℕ ↦ Pi.π (fun n : ℕ ↦ F.obj ⟨n⟩) n -
      Pi.π (fun n : ℕ ↦ F.obj ⟨n⟩) (n + 1) ≫ F.map (homOfLE (Nat.le_succ n)).op) :=
  KernelFork.ofι (Pi.lift fun n : ℕ ↦ limit.π F ⟨n⟩)
    (Pi.hom_ext _ _ fun n ↦ by simp [Preadditive.comp_sub, limit.w])

/-- The limit of an inverse system is the kernel of its difference map. -/
noncomputable def inverseSystemLimitKernelForkIsLimit :
    IsLimit (inverseSystemLimitKernelFork F) :=
  have hw {W : D} (g : W ⟶ ∏ᶜ fun n : ℕ ↦ F.obj ⟨n⟩)
      (hg : g ≫ (Pi.lift fun n : ℕ ↦ Pi.π (fun n : ℕ ↦ F.obj ⟨n⟩) n -
        Pi.π (fun n : ℕ ↦ F.obj ⟨n⟩) (n + 1) ≫ F.map (homOfLE (Nat.le_succ n)).op) = 0) (n : ℕ) :
      g ≫ Pi.π (fun n : ℕ ↦ F.obj ⟨n⟩) n =
        (g ≫ Pi.π (fun n : ℕ ↦ F.obj ⟨n⟩) (n + 1)) ≫ F.map (homOfLE (Nat.le_succ n)).op := by
    simpa [Preadditive.comp_sub, sub_eq_zero] using hg =≫ Pi.π (fun n : ℕ ↦ F.obj ⟨n⟩) n
  KernelFork.IsLimit.ofι _ (inverseSystemLimitKernelFork F).condition
    (fun g hg ↦ limit.lift F ⟨_, NatTrans.ofOpSequence (fun n ↦ g ≫ Pi.π _ n) fun n ↦
      (Category.id_comp _).trans (hw g hg n)⟩)
    (fun g hg ↦ Pi.hom_ext _ _ fun n ↦ by simp [inverseSystemLimitKernelFork])
    fun {W} g hg (m : W ⟶ limit F) hm ↦ limit.hom_ext fun ⟨n⟩ ↦ by
      have h : m ≫ (Pi.lift fun n : ℕ ↦ limit.π F ⟨n⟩) = g := hm
      simp [← h]

end CategoryTheory.Limits

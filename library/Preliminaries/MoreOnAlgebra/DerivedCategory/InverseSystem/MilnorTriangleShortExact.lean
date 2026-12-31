/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/InverseSystem/MilnorTriangleShortExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Preliminaries.Categories.Limits.InverseSystemDifference
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DerivedCategory.Products
public import Preliminaries.DerivedCategories.HomotopyLimit

/-!
# The Milnor sequence of a derived limit

Let `A` be an abelian category with exact countable products and let `(Kₙ)` be an inverse system in
`D(A)`.  A derived limit is an object `K` with a distinguished triangle `K ⟶ ∏ Kₙ ⟶ ∏ Kₙ ⟶ K⟦1⟧`, in
which the second map is `(xₙ) ↦ (xₙ - fₙ(xₙ₊₁))`.  Its cohomology gives the Milnor sequence
`0 ⟶ R¹lim Hʳ⁻¹(Kₙ) ⟶ Hʳ(K) ⟶ lim Hʳ(Kₙ) ⟶ 0`, in which `R¹lim` is the cokernel of the second map on
the product.

## Main results

* `DerivedCategory.exists_milnor_shortExact_of_distTriang`: the Milnor sequence of a given triangle.

## Implementation notes

`DerivedCategory.isDerivedLimit_homology_shortExact` is the same for a triangle that is not given.

## References

* [Stacks Project, Tag 07KY](https://stacks.math.columbia.edu/tag/07KY)
* [Stacks Project, Tag 07KZ](https://stacks.math.columbia.edu/tag/07KZ)
-/

@[expose] public noncomputable section

universe w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A]
  [HasProductsOfShape ℕ A] [HasExactLimitsOfShape (Discrete ℕ) A]
  [HasLimitsOfShape ℕᵒᵖ A] [HasDerivedCategory.{w} A]

omit [HasProductsOfShape ℕ A] [HasExactLimitsOfShape (Discrete ℕ) A] [HasLimitsOfShape ℕᵒᵖ A]
  [HasDerivedCategory.{w} A] in
/-- Let `P ⟶ P ⟶ L ⟶ P' ⟶ P'` be exact, with the first map `d` and the last map `d'`. Then
`0 ⟶ coker d ⟶ L ⟶ ker d' ⟶ 0` is exact. -/
private theorem exists_cokernel_kernel_shortExact {P L P' : A} {d : P ⟶ P} {c : P ⟶ L}
    {a : L ⟶ P'} {d' : P' ⟶ P'} {hdc : d ≫ c = 0} {hca : c ≫ a = 0} {had : a ≫ d' = 0}
    (h₁ : (ShortComplex.mk d c hdc).Exact) (h₂ : (ShortComplex.mk c a hca).Exact)
    (h₃ : (ShortComplex.mk a d' had).Exact) {s : KernelFork d'} (hs : IsLimit s) :
    ∃ (i : cokernel d ⟶ L) (q : L ⟶ s.pt) (w : i ≫ q = 0), cokernel.π d ≫ i = c ∧
      q ≫ s.ι = a ∧ (ShortComplex.mk i q w).ShortExact := by
  let i := cokernel.desc d c hdc
  let e : kernel d' ≅ s.pt := (kernelIsKernel d').conePointUniqueUpToIso hs
  let q := kernel.lift d' a had ≫ e.hom
  have hi : cokernel.π d ≫ i = c := cokernel.π_desc _ _ _
  have hq : q ≫ s.ι = a := by
    rw [Category.assoc]
    exact (congrArg _ (IsLimit.conePointUniqueUpToIso_hom_comp _ hs .zero)).trans
      (kernel.lift_ι _ _ _)
  have : Mono s.ι := mono_of_isLimit_fork hs
  have : Mono i := h₁.mono_cokernelDesc
  have : Epi (kernel.lift d' a had) := h₃.epi_kernelLift
  have w : i ≫ q = 0 := by
    rw [← cancel_epi (cokernel.π d), ← cancel_mono s.ι]
    simp only [Category.assoc, hq, reassoc_of% hi, hca, zero_comp, comp_zero]
  have hia : i ≫ a = 0 := by rw [← hq, reassoc_of% w, zero_comp]
  let φ : ShortComplex.mk c a hca ⟶ ShortComplex.mk i a hia :=
    { τ₁ := cokernel.π d, τ₂ := 𝟙 _, τ₃ := 𝟙 _ }
  let ψ : ShortComplex.mk i q w ⟶ ShortComplex.mk i a hia := { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := s.ι }
  exact ⟨i, q, w, hi, hq,
    { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).mpr
        ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp h₂)
      mono_f := inferInstance
      epi_g := epi_comp _ _ }⟩

omit [HasProductsOfShape ℕ A] [HasExactLimitsOfShape (Discrete ℕ) A] [HasLimitsOfShape ℕᵒᵖ A]
  [HasDerivedCategory.{w} A] in
/-- The statement of `exists_cokernel_kernel_shortExact` for endomorphisms `δ₁` and `δ₀` that are
isomorphic to the first and the last map of the exact sequence. -/
private theorem exists_cokernel_kernel_shortExact_of_iso {Q P L Q' P' : A} {d : Q ⟶ Q} {c : Q ⟶ L}
    {a : L ⟶ Q'} {d' : Q' ⟶ Q'} {hdc : d ≫ c = 0} {hca : c ≫ a = 0} {had : a ≫ d' = 0}
    (h₁ : (ShortComplex.mk d c hdc).Exact) (h₂ : (ShortComplex.mk c a hca).Exact)
    (h₃ : (ShortComplex.mk a d' had).Exact) (e₁ : Q ≅ P) {δ₁ : P ⟶ P}
    (hd₁ : d ≫ e₁.hom = e₁.hom ≫ δ₁) (e₀ : Q' ≅ P') {δ₀ : P' ⟶ P'}
    (hd₀ : d' ≫ e₀.hom = e₀.hom ≫ δ₀) {s : KernelFork δ₀} (hs : IsLimit s) :
    ∃ (i : cokernel δ₁ ⟶ L) (q : L ⟶ s.pt) (w : i ≫ q = 0), cokernel.π δ₁ ≫ i = e₁.inv ≫ c ∧
      q ≫ s.ι = a ≫ e₀.hom ∧ (ShortComplex.mk i q w).ShortExact := by
  have hc : δ₁ ≫ e₁.inv ≫ c = 0 := by
    rw [← cancel_epi e₁.hom, ← reassoc_of% hd₁, Iso.hom_inv_id_assoc, hdc, comp_zero]
  have hca' : (e₁.inv ≫ c) ≫ a ≫ e₀.hom = 0 := by
    rw [Category.assoc, reassoc_of% hca, zero_comp, comp_zero]
  have ha : (a ≫ e₀.hom) ≫ δ₀ = 0 := by rw [Category.assoc, ← hd₀, reassoc_of% had, zero_comp]
  exact exists_cokernel_kernel_shortExact
    (ShortComplex.exact_of_iso (S₁ := .mk d c hdc) (S₂ := .mk δ₁ _ hc)
      (ShortComplex.isoMk e₁ e₁ (Iso.refl _) hd₁.symm (by simp)) h₁)
    (ShortComplex.exact_of_iso (S₁ := .mk c a hca) (S₂ := .mk _ _ hca')
      (ShortComplex.isoMk e₁ (Iso.refl _) e₀ (by simp) (by simp)) h₂)
    (ShortComplex.exact_of_iso (S₁ := .mk a d' had) (S₂ := .mk _ δ₀ ha)
      (ShortComplex.isoMk (Iso.refl _) e₀ e₀ (by simp) hd₀.symm) h₃) hs

/-- The Milnor sequence of a triangle `K ⟶ ∏ Kₙ ⟶ ∏ Kₙ ⟶ K⟦1⟧`. Its first map is given by the
connecting morphism of the triangle, and the second map by the maps `K ⟶ Kₙ`. -/
theorem exists_milnor_shortExact_of_distTriang
    (F : ℕᵒᵖ ⥤ DerivedCategory A) [HasProduct fun n : ℕ ↦ F.obj ⟨n⟩]
    (K : DerivedCategory A) (a : K ⟶ ∏ᶜ fun n : ℕ ↦ F.obj ⟨n⟩)
    (b : (∏ᶜ fun n : ℕ ↦ F.obj ⟨n⟩) ⟶ K⟦(1 : ℤ)⟧)
    (hT : Triangle.mk a (Pi.lift fun n : ℕ ↦
        Pi.π (fun n : ℕ ↦ F.obj ⟨n⟩) n -
          Pi.π (fun n : ℕ ↦ F.obj ⟨n⟩) (n + 1) ≫
            F.map (homOfLE (Nat.le_succ n)).op) b ∈ distTriang (DerivedCategory A))
    (r : ℤ) :
    let X : ℕ → DerivedCategory A := fun n ↦ F.obj (Opposite.op n)
    let d : (∏ᶜ X) ⟶ ∏ᶜ X := Pi.lift fun n : ℕ ↦
      Pi.π X n - Pi.π X (n + 1) ≫ F.map (homOfLE (Nat.le_succ n)).op
    let T := Triangle.mk a d b
    let H := DerivedCategory.homologyFunctor A r
    let H₁ := DerivedCategory.homologyFunctor A (r - 1)
    let homologySystem : ℕᵒᵖ ⥤ A := F ⋙ H
    let shiftedHomologySystem : ℕᵒᵖ ⥤ A := F ⋙ H₁
    let P : A := ∏ᶜ fun n : ℕ ↦ shiftedHomologySystem.obj (Opposite.op n)
    let δ : P ⟶ P := Pi.lift fun n : ℕ ↦
      Pi.π (fun n : ℕ ↦ shiftedHomologySystem.obj (Opposite.op n)) n -
        Pi.π (fun n : ℕ ↦ shiftedHomologySystem.obj (Opposite.op n)) (n + 1) ≫
          shiftedHomologySystem.map (homOfLE (Nat.le_succ n)).op
    ∃ (e : H₁.obj (∏ᶜ X) ≅ P)
      (i : cokernel δ ⟶ H.obj K) (q : H.obj K ⟶ limit homologySystem)
      (w : i ≫ q = 0),
      e.hom = piComparison H₁ X ∧
        cokernel.π δ ≫ i = e.inv ≫ DerivedCategory.HomologySequence.δ T (r - 1) r ∧
          (∀ n : ℕ, q ≫ limit.π homologySystem (Opposite.op n) =
            H.map a ≫ H.map (Pi.π X n)) ∧
            (ShortComplex.mk i q w).ShortExact := by
  intro X d T H H₁ homologySystem shiftedHomologySystem P δ₁
  have := DerivedCategory.hasProductsOfShape (A := A) (I := ℕ)
  have := DerivedCategory.isIso_piComparison_homologyFunctor X (r - 1)
  have := DerivedCategory.isIso_piComparison_homologyFunctor X r
  let e₁ := asIso (piComparison H₁ X)
  let e₀ := asIso (piComparison H X)
  obtain ⟨i, q, w, hi, hq, h⟩ := exists_cokernel_kernel_shortExact_of_iso
    (HomologySequence.exact₃ T hT (r - 1) r) (HomologySequence.exact₁ T hT (r - 1) r)
    (HomologySequence.exact₂ T hT r)
    e₁ (CategoryTheory.Limits.map_inverseSystemDifference_comp_piComparison F H₁)
    e₀ (CategoryTheory.Limits.map_inverseSystemDifference_comp_piComparison F H)
    (inverseSystemLimitKernelForkIsLimit (F ⋙ H))
  refine ⟨e₁, i, q, w, rfl, hi, fun n ↦ ?_, h⟩
  exact (congrArg (q ≫ ·) (Pi.lift_comp_π _ n)).symm.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ Pi.π (fun n ↦ H.obj (X n)) n) hq).trans ((Category.assoc _ _ _).trans
      (congrArg (H.map a ≫ ·) (piComparison_comp_π H X n)))))

end DerivedCategory

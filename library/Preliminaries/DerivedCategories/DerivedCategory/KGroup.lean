/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/KGroup.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.DerivedCategories.DerivedCategory.TruncGELTSingle
public import Preliminaries.DerivedCategories.KGroup.Defs
public import Preliminaries.HomologicalAlgebra.Abelian.GrothendieckGroup
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak

/-!
# The `K`-group of a bounded derived category

Let `A` be an abelian category, `B` a weak Serre subcategory and `D^b_B(A)` the category of the
bounded objects of `D(A)` with cohomology in `B`.

## Main results

* `DerivedCategory.exists_addEquiv_K0_symm_eq_finsum_of_isWeakSerreClass`: `[X] ↦ [X[0]]` is an
  isomorphism `K₀(B) ≃+ K₀(D^b_B(A))`, with inverse `[X] ↦ ∑ (-1)ⁱ [Hⁱ(X)]`.

## References

* [Stacks project, Tag 0FCP](https://stacks.math.columbia.edu/tag/0FCP)
* [Stacks project, Tag 0FCS](https://stacks.math.columbia.edu/tag/0FCS)
* [Stacks project, Tag 0FCN](https://stacks.math.columbia.edu/tag/0FCN)
-/

@[expose] public section

open CategoryTheory Limits ObjectProperty Pretriangulated Triangulated ZeroObject

universe w v u

section Quot

variable {X : Type*} {s : Set (FreeAbelianGroup X)}

/-- If `[x₂] - [x₁] - [x₃]` belongs to `s`, then `[x₂] = [x₁] + [x₃]` in the quotient of the free
abelian group by `s`. -/
private lemma quot_eq_add {x₁ x₂ x₃ : X}
    (h : FreeAbelianGroup.of x₂ - FreeAbelianGroup.of x₁ - FreeAbelianGroup.of x₃ ∈ s) :
    (QuotientAddGroup.mk (FreeAbelianGroup.of x₂) :
        FreeAbelianGroup X ⧸ AddSubgroup.closure s) =
      QuotientAddGroup.mk (FreeAbelianGroup.of x₁) +
        QuotientAddGroup.mk (FreeAbelianGroup.of x₃) := by
  have h0 : (QuotientAddGroup.mk' (AddSubgroup.closure s))
      (FreeAbelianGroup.of x₂ - FreeAbelianGroup.of x₁ - FreeAbelianGroup.of x₃) = 0 := by
    rw [QuotientAddGroup.mk'_apply]
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure h)
  rw [map_sub, map_sub, sub_sub, sub_eq_zero] at h0
  simpa only [QuotientAddGroup.mk'_apply] using h0

/-- A function that is zero on `s` gives a homomorphism on the quotient of the free abelian group by
`s`. -/
private def liftCls {M : Type*} [AddCommGroup M] (s : Set (FreeAbelianGroup X)) (f : X → M)
    (hf : ∀ x ∈ s, FreeAbelianGroup.lift f x = 0) :
    (FreeAbelianGroup X ⧸ AddSubgroup.closure s) →+ M :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift f) (fun x hx ↦ by
    have h : AddSubgroup.closure s ≤ (FreeAbelianGroup.lift f).ker := by
      rw [AddSubgroup.closure_le]
      intro y hy
      exact AddMonoidHom.mem_ker.mpr (hf y hy)
    exact AddMonoidHom.mem_ker.mp (h hx))

private lemma liftCls_cls {M : Type*} [AddCommGroup M] (s : Set (FreeAbelianGroup X)) (f : X → M)
    (hf : ∀ x ∈ s, FreeAbelianGroup.lift f x = 0) (x : X) :
    liftCls s f hf (QuotientAddGroup.mk (FreeAbelianGroup.of x)) = f x := by
  change FreeAbelianGroup.lift f (FreeAbelianGroup.of x) = f x
  simp

end Quot

section Abelian

variable {E : Type u} [Category.{v} E] [Abelian E]

private lemma mk_kernel_eq_mk_image_of_exact {W₁ W₂ W₃ : E} {f : W₁ ⟶ W₂} {g : W₂ ⟶ W₃}
    {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).Exact) :
    KZero.mk _ (kernel g) = KZero.mk _ (Abelian.image f) :=
  (KZero.mk_eq_of_iso (IsLimit.conePointUniqueUpToIso h.isLimitImage (kernelIsKernel g))).symm

/-- If `W₁ ⟶ W₂ ⟶ W₃` is exact, then the class of `W₂` is the sum of those of the images of the two
morphisms. -/
private lemma mk_eq_add_image_image_of_exact {W₁ W₂ W₃ : E} {f : W₁ ⟶ W₂} {g : W₂ ⟶ W₃}
    {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).Exact) :
    KZero.mk _ W₂ = KZero.mk _ (Abelian.image f) + KZero.mk _ (Abelian.image g) := by
  rw [KZero.mk_eq_kernel_add_image g, mk_kernel_eq_mk_image_of_exact h]

/-- If `W₁ ⟶ W₂ ⟶ W₃ ⟶ W₄` is exact, then `[W₂] - [W₁] - [W₃]` is `-[K] - [I]` for the kernel `K` of
the first morphism and the image `I` of the last. -/
private lemma mk_sub_sub_eq {W₁ W₂ W₃ W₄ : E} {f : W₁ ⟶ W₂} {g : W₂ ⟶ W₃} {h : W₃ ⟶ W₄}
    {w₁ : f ≫ g = 0} {w₂ : g ≫ h = 0} (hf : (ShortComplex.mk f g w₁).Exact)
    (hg : (ShortComplex.mk g h w₂).Exact) :
    KZero.mk _ W₂ - KZero.mk _ W₁ - KZero.mk _ W₃ =
      -KZero.mk _ (kernel f) - KZero.mk _ (Abelian.image h) := by
  rw [mk_eq_add_image_image_of_exact hf, KZero.mk_eq_kernel_add_image f,
    mk_eq_add_image_image_of_exact hg]
  abel

private lemma mk_image_eq_zero {X Y : E} (f : X ⟶ Y) (hX : IsZero X) :
    KZero.mk _ (Abelian.image f) = 0 :=
  KZero.mk_eq_zero_of_isZero (IsZero.of_epi (Abelian.factorThruImage f) hX)

private lemma mk_kernel_eq_zero {X Y : E} (f : X ⟶ Y) (hX : IsZero X) :
    KZero.mk _ (kernel f) = 0 :=
  KZero.mk_eq_zero_of_isZero (IsZero.of_mono (kernel.ι f) hX)

end Abelian

section Pretriang

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]

/-- The class of an object in `K₀(C)`, for `C` pretriangulated. -/
private abbrev clsT (X : C) : Pretriangulated.K0 C := QuotientAddGroup.mk (FreeAbelianGroup.of X)

private lemma clsT_eq_add {T : Triangle C} (hT : T ∈ distTriang C) :
    clsT T.obj₂ = clsT T.obj₁ + clsT T.obj₃ :=
  quot_eq_add ⟨T, hT, rfl⟩

private lemma clsT_zero_eq_zero : clsT (0 : C) = 0 := by
  have h : clsT (0 : C) = clsT (0 : C) + clsT (0 : C) :=
    clsT_eq_add (contractible_distinguished (0 : C))
  exact left_eq_add.mp h

private lemma clsT_eq_of_iso {X Y : C} (e : X ≅ Y) : clsT X = clsT Y := by
  have h : clsT Y = clsT X + clsT (0 : C) :=
    clsT_eq_add (T := Triangle.mk e.hom (0 : Y ⟶ 0) 0)
      ((Triangle.distinguished_iff_of_isZero₃ _ (isZero_zero C)).2 (by dsimp; infer_instance))
  rw [h, clsT_zero_eq_zero, add_zero]

private lemma clsT_eq_zero_of_isZero {X : C} (hX : IsZero X) : clsT X = 0 := by
  rw [clsT_eq_of_iso hX.isoZero, clsT_zero_eq_zero]

/-- In `K₀(C)`, `[X⟦1⟧] = -[X]`. -/
private lemma clsT_shift_one (X : C) : clsT (X⟦(1 : ℤ)⟧) = -clsT X := by
  have h : clsT (0 : C) = clsT X + clsT (X⟦(1 : ℤ)⟧) :=
    clsT_eq_add (contractible_distinguished₂ X)
  rw [clsT_zero_eq_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- `[X⟦n⟧] = (-1)ⁿ [X]` in `K₀(C)`. -/
private lemma clsT_shift (X : C) (n : ℤ) : clsT (X⟦n⟧) = (n.negOnePow : ℤ) • clsT X := by
  induction n using Int.induction_on with
  | zero =>
    rw [Int.negOnePow_zero, Units.val_one, one_smul]
    exact clsT_eq_of_iso ((shiftFunctorZero C ℤ).app X)
  | succ n ih =>
    rw [clsT_eq_of_iso ((shiftFunctorAdd C (n : ℤ) 1).app X), Functor.comp_obj,
      clsT_shift_one, ih, Int.negOnePow_succ, Units.val_neg, neg_smul]
  | pred n ih =>
    rw [clsT_eq_of_iso ((shiftFunctorAdd' C (-(n : ℤ) - 1) 1 (-(n : ℤ)) (by lia)).app X),
      Functor.comp_obj, clsT_shift_one, neg_eq_iff_eq_neg] at ih
    rw [ih, Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one,
      mul_neg_one, neg_smul]

/-- A homomorphism to `K₀(C)` whose image contains the class of every object is surjective. -/
private lemma surjective_of_clsT_mem_range {M : Type*} [AddCommGroup M] (f : M →+ K0 C)
    (h : ∀ X : C, clsT X ∈ AddMonoidHom.range f) : Function.Surjective f := by
  intro z
  rw [← AddMonoidHom.mem_range]
  induction z using QuotientAddGroup.induction_on with
  | H w =>
    induction w using FreeAbelianGroup.induction_on with
    | zero => exact zero_mem _
    | of X => exact h X
    | neg X => exact neg_mem (h X)
    | add x y hx hy => exact add_mem hx hy

end Pretriang

/-- If `F i = g (i + 1) - g i` and `g a = g (b + 1) = 0`, then the sum of `F` over `[a, b]` is zero.
-/
private lemma sum_Icc_eq_zero_of_telescope {M : Type*} [AddCommGroup M] (F g : ℤ → M) (a b : ℤ)
    (hab : a ≤ b + 1) (h : ∀ i : ℤ, F i = g (i + 1) - g i) (ha : g a = 0) (hb : g (b + 1) = 0) :
    ∑ i ∈ Finset.Icc a b, F i = 0 := by
  suffices hsum : ∀ c : ℤ, a - 1 ≤ c → ∑ i ∈ Finset.Icc a c, F i = g (c + 1) - g a by
    rw [hsum b (by lia), ha, hb, sub_zero]
  intro c hc
  induction c, hc using Int.leInduction with
  | base =>
    rw [Finset.Icc_eq_empty (by lia), Finset.sum_empty, show a - 1 + 1 = a from by lia,
      sub_self]
  | succ c hc ih =>
    have hins : Finset.Icc a (c + 1) = insert (c + 1) (Finset.Icc a c) := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_Icc]
      lia
    rw [hins, Finset.sum_insert (by simp only [Finset.mem_Icc]; lia), ih, h (c + 1)]
    abel

/-- If `F₂ i - F₁ i - F₃ i = g (i + 1) - g i` and `g a = g (b + 1) = 0`, then the sum of `F₂` over
`[a, b]` is the sum of those of `F₁` and `F₃`. -/
private lemma sum_Icc_eq_add_of_telescope {M : Type*} [AddCommGroup M] (F₁ F₂ F₃ g : ℤ → M)
    (a b : ℤ) (hab : a ≤ b + 1) (h : ∀ i : ℤ, F₂ i - F₁ i - F₃ i = g (i + 1) - g i)
    (ha : g a = 0) (hb : g (b + 1) = 0) :
    ∑ i ∈ Finset.Icc a b, F₂ i = ∑ i ∈ Finset.Icc a b, F₁ i + ∑ i ∈ Finset.Icc a b, F₃ i := by
  have H := sum_Icc_eq_zero_of_telescope _ g a b hab h ha hb
  simp only [Finset.sum_sub_distrib] at H
  rwa [sub_sub, sub_eq_zero] at H

section Derived

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

open DerivedCategory

/-- The `i`-th homology object of an object of the derived category. -/
private noncomputable abbrev Hobj (i : ℤ) (X : DerivedCategory A) : A :=
  (DerivedCategory.homologyFunctor A i).obj X

private lemma isZero_Hobj_of_bounds {X : DerivedCategory A} {n m : ℤ}
    (hn : TStructure.t.IsGE X n) (hm : TStructure.t.IsLE X m) (i : ℤ) (hi : i < n ∨ m < i) :
    IsZero (Hobj i X) := by
  have := hn
  have := hm
  rcases hi with hi | hi
  · exact DerivedCategory.isZero_of_isGE X n i hi
  · exact DerivedCategory.isZero_of_isLE X m i hi

/-- The cohomology of three bounded objects of `D(A)` is zero outside a common interval `[a, b]`. -/
private lemma exists_interval_isZero_Hobj {X₁ X₂ X₃ : DerivedCategory A}
    (h₁ : TStructure.t.bounded X₁) (h₂ : TStructure.t.bounded X₂) (h₃ : TStructure.t.bounded X₃) :
    ∃ a b : ℤ, a ≤ b + 1 ∧ (∀ i : ℤ, (i < a ∨ b < i) → IsZero (Hobj i X₁)) ∧
      (∀ i : ℤ, (i < a ∨ b < i) → IsZero (Hobj i X₂)) ∧
      (∀ i : ℤ, (i < a ∨ b < i) → IsZero (Hobj i X₃)) := by
  obtain ⟨⟨a₁, h₁⟩, ⟨b₁, h₁'⟩⟩ := h₁
  obtain ⟨⟨a₂, h₂⟩, ⟨b₂, h₂'⟩⟩ := h₂
  obtain ⟨⟨a₃, h₃⟩, ⟨b₃, h₃'⟩⟩ := h₃
  obtain ⟨a, ha₁, ha₂, ha₃⟩ : ∃ a : ℤ, a ≤ a₁ ∧ a ≤ a₂ ∧ a ≤ a₃ :=
    ⟨min a₁ (min a₂ a₃), by lia, by lia, by lia⟩
  obtain ⟨b, hb₁, hb₂, hb₃, hab⟩ : ∃ b : ℤ, b₁ ≤ b ∧ b₂ ≤ b ∧ b₃ ≤ b ∧ a ≤ b + 1 :=
    ⟨max (max b₁ (max b₂ b₃)) a, by lia, by lia, by lia, by lia⟩
  exact ⟨a, b, hab,
    fun i hi ↦ isZero_Hobj_of_bounds (TStructure.t.isGE_of_ge _ a a₁ ha₁)
      (TStructure.t.isLE_of_le _ b₁ b hb₁) i hi,
    fun i hi ↦ isZero_Hobj_of_bounds (TStructure.t.isGE_of_ge _ a a₂ ha₂)
      (TStructure.t.isLE_of_le _ b₂ b hb₂) i hi,
    fun i hi ↦ isZero_Hobj_of_bounds (TStructure.t.isGE_of_ge _ a a₃ ha₃)
      (TStructure.t.isLE_of_le _ b₃ b hb₃) i hi⟩

end Derived

section WeakSerre

variable {A : Type u} [Category.{v} A] [Abelian A] (B : ObjectProperty A) [B.IsWeakSerreClass]

/-- A short complex in a weak Serre subcategory is exact if its image in the ambient category is. -/
private lemma exact_of_exact_map_ι (S : ShortComplex B.FullSubcategory) (h : (S.map B.ι).Exact) :
    S.Exact := by
  have := B.preservesFiniteLimits_ι_of_isWeakSerreClass
  have := B.preservesFiniteColimits_ι_of_isWeakSerreClass
  rwa [← ShortComplex.exact_map_iff_of_faithful S B.ι]

/-- A short complex in a weak Serre subcategory is exact if the morphisms of the ambient category
form an exact one. -/
private lemma exact_of_exact_hom {X Y Z : B.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z)
    (w : f ≫ g = 0)
    (h : (ShortComplex.mk f.hom g.hom (by rw [← FullSubcategory.comp_hom, w]; rfl)).Exact) :
    (ShortComplex.mk f g w).Exact :=
  exact_of_exact_map_ι B _ h

/-- A short exact sequence of a weak Serre subcategory is one of the ambient category. -/
private lemma shortExact_map_ι {S : ShortComplex B.FullSubcategory} (hS : S.ShortExact) :
    (S.map B.ι).ShortExact := by
  have := B.preservesFiniteLimits_ι_of_isWeakSerreClass
  have := B.preservesFiniteColimits_ι_of_isWeakSerreClass
  exact hS.map_of_exact B.ι

omit [B.IsWeakSerreClass] in
private lemma isZero_of_isZero_obj {X : B.FullSubcategory} (h : IsZero X.obj) : IsZero X :=
  (IsZero.iff_id_eq_zero X).2 (B.ι.map_injective (h.eq_of_src _ _))

end WeakSerre
section Euler

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- If `f` is zero outside `[a, b]`, then the sum of `(-1)ⁱ • f i` over `ℤ` is that over `[a, b]`.
-/
private lemma finsum_negOnePow_smul_eq_sum {M : Type*} [AddCommGroup M] (f : ℤ → M) (a b : ℤ)
    (h : ∀ i : ℤ, (i < a ∨ b < i) → f i = 0) :
    ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • f i = ∑ i ∈ Finset.Icc a b, (i.negOnePow : ℤ) • f i := by
  refine finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_
  simp only [Function.mem_support] at hi
  simp only [Finset.coe_Icc, Set.mem_Icc]
  by_contra hia
  exact hi (by rw [h i (by lia), smul_zero])

end Euler

section Bounded

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

open DerivedCategory

/-- The class of a zero object lies in the image of every homomorphism to `K₀`. -/
private lemma clsT_mem_range_of_isZero_obj {P : ObjectProperty (DerivedCategory A)}
    [P.IsTriangulated] {M : Type*} [AddCommGroup M] {f : M →+ K0 P.FullSubcategory}
    {X : P.FullSubcategory} (h : IsZero X.obj) : clsT X ∈ AddMonoidHom.range f :=
  ⟨0, by rw [map_zero, clsT_eq_zero_of_isZero ((IsZero.iff_id_eq_zero X).2
    (P.ι.map_injective (h.eq_of_src _ _)))]⟩

/-- Let `P` be a triangulated subcategory of `D(A)`. For a distinguished triangle of `D(A)` with
objects in `P`, the class of the second object in `K₀(P)` is the sum of those of the first and the
third. -/
private lemma clsT_eq_add_of_distTriang_ι {P : ObjectProperty (DerivedCategory A)}
    [P.IsTriangulated] {X Y Z : P.FullSubcategory} (u : X.obj ⟶ Y.obj) (v : Y.obj ⟶ Z.obj)
    (w : Z.obj ⟶ (X.obj)⟦(1 : ℤ)⟧) (hT : Triangle.mk u v w ∈ distTriang (DerivedCategory A)) :
    clsT Y = clsT X + clsT Z := by
  obtain ⟨Z', p, q, hZ'⟩ :=
    Pretriangulated.distinguished_cocone_triangle (ObjectProperty.homMk u : X ⟶ Y)
  have hadd : clsT Y = clsT X + clsT Z' := clsT_eq_add hZ'
  rw [hadd]
  refine congrArg _ (clsT_eq_of_iso (ObjectProperty.isoMk _ ?_))
  have hdist : P.ι.mapTriangle.obj (Triangle.mk (ObjectProperty.homMk u) p q) ∈
      distTriang (DerivedCategory A) := hZ'
  exact Triangle.π₃.mapIso (Pretriangulated.isoTriangleOfIso₁₂ _ _ hdist hT
    (Iso.refl _) (Iso.refl _) ((Category.comp_id _).trans (Category.id_comp u).symm))

end Bounded

section Db

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  (B : ObjectProperty A) [B.IsWeakSerreClass]

open DerivedCategory

/-- The bounded objects of `D(A)` with cohomology in `B`. -/
private abbrev Db : ObjectProperty (DerivedCategory A) :=
  (DerivedCategory.TStructure.t (C := A)).bounded ⊓ fun X ↦ ∀ n : ℤ, B (Hobj n X)

variable [hDb : ObjectProperty.IsTriangulated
  ((DerivedCategory.TStructure.t (C := A)).bounded ⊓
    fun X ↦ ∀ n : ℤ, B ((DerivedCategory.homologyFunctor A n).obj X))]

/-- The functor `Hⁱ : D^b_B(A) ⥤ B`. -/
private noncomputable abbrev homologyFunctorB (i : ℤ) :
    (Db B).FullSubcategory ⥤ B.FullSubcategory :=
  B.lift ((Db B).ι ⋙ DerivedCategory.homologyFunctor A i) (fun X ↦ X.property.2 i)

omit [B.IsWeakSerreClass] hDb in
private lemma isZero_homologyFunctorB_obj {i : ℤ} {X : (Db B).FullSubcategory}
    (h : IsZero (Hobj i X.obj)) : IsZero ((homologyFunctorB B i).obj X) :=
  isZero_of_isZero_obj B h

/-- The class `∑ (-1)ⁱ [Hⁱ(X)]` in `K₀(B)` of an object `X` of `D^b_B(A)`. -/
private noncomputable def eulerCharB (X : (Db B).FullSubcategory) : KZero B.FullSubcategory :=
  ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • KZero.mk _ ((homologyFunctorB B i).obj X)

omit hDb in
private lemma eulerCharB_eq_sum (X : (Db B).FullSubcategory) (a b : ℤ)
    (h : ∀ i : ℤ, (i < a ∨ b < i) → IsZero (Hobj i X.obj)) :
    eulerCharB B X =
      ∑ i ∈ Finset.Icc a b, (i.negOnePow : ℤ) • KZero.mk _ ((homologyFunctorB B i).obj X) :=
  finsum_negOnePow_smul_eq_sum _ a b fun i hi ↦
    KZero.mk_eq_zero_of_isZero (isZero_homologyFunctorB_obj B (h i hi))

/-- The connecting morphism `Hⁱ(T.obj₃) ⟶ Hʲ(T.obj₁)` in `B`, for `j = i + 1`. -/
private noncomputable abbrev connectingB (T : Triangle (Db B).FullSubcategory) (i j : ℤ)
    (h : i + 1 = j) : (homologyFunctorB B i).obj T.obj₃ ⟶ (homologyFunctorB B j).obj T.obj₁ :=
  ObjectProperty.homMk
    (DerivedCategory.HomologySequence.δ ((Db B).ι.mapTriangle.obj T) i j h)

/-- The class in `K₀(B)` of the kernel of `Hⁱ(T.obj₁) ⟶ Hⁱ(T.obj₂)`. -/
private noncomputable abbrev kernelClassB (T : Triangle (Db B).FullSubcategory) (i : ℤ) :
    KZero B.FullSubcategory :=
  KZero.mk _ (kernel ((homologyFunctorB B i).map T.mor₁))

/-- The kernel of `Hʲ(T.obj₁) ⟶ Hʲ(T.obj₂)` and the image of the connecting morphism have the same
class. -/
private lemma kernelClassB_eq_mk_image {T : Triangle (Db B).FullSubcategory}
    (hT : T ∈ distTriang (Db B).FullSubcategory) (i j : ℤ) (h : i + 1 = j) :
    kernelClassB B T j = KZero.mk _ (Abelian.image (connectingB B T i j h)) :=
  mk_kernel_eq_mk_image_of_exact (exact_of_exact_hom B (connectingB B T i j h)
    ((homologyFunctorB B j).map T.mor₁)
    (ObjectProperty.hom_ext B (DerivedCategory.HomologySequence.δ_comp _ hT i j h))
    (DerivedCategory.HomologySequence.exact₁ _ hT i j h))

/-- For a distinguished triangle `T`, `[Hⁱ(T.obj₂)] - [Hⁱ(T.obj₁)] - [Hⁱ(T.obj₃)]` is minus the sum
of the classes of the kernels of the first morphism on `Hⁱ` and `Hⁱ⁺¹`. -/
private lemma mk_homologyFunctorB_sub_sub_eq {T : Triangle (Db B).FullSubcategory}
    (hT : T ∈ distTriang (Db B).FullSubcategory) (i : ℤ) :
    KZero.mk _ ((homologyFunctorB B i).obj T.obj₂) -
        KZero.mk _ ((homologyFunctorB B i).obj T.obj₁) -
        KZero.mk _ ((homologyFunctorB B i).obj T.obj₃) =
      -kernelClassB B T i - kernelClassB B T (i + 1) := by
  rw [kernelClassB_eq_mk_image B hT i (i + 1) rfl]
  exact mk_sub_sub_eq
    (exact_of_exact_hom B ((homologyFunctorB B i).map T.mor₁) ((homologyFunctorB B i).map T.mor₂)
      (by rw [← Functor.map_comp, comp_distTriang_mor_zero₁₂ T hT, Functor.map_zero])
      (DerivedCategory.HomologySequence.exact₂ _ hT i))
    (exact_of_exact_hom B ((homologyFunctorB B i).map T.mor₂) (connectingB B T i (i + 1) rfl)
      (ObjectProperty.hom_ext B (DerivedCategory.HomologySequence.comp_δ _ hT i (i + 1) rfl))
      (DerivedCategory.HomologySequence.exact₃ _ hT i (i + 1) rfl))

/-- Let `T` be a distinguished triangle with `Hᵇ⁺¹(T.obj₁) = 0` and `Hᵃ⁻¹(T.obj₃) = 0`. The
alternating sum of the classes of the cohomology of `T.obj₂` over `[a, b]` is the sum of those of
`T.obj₁` and `T.obj₃`. -/
private lemma sum_Icc_eq_of_distTriangB {T : Triangle (Db B).FullSubcategory}
    (hT : T ∈ distTriang (Db B).FullSubcategory) (a b : ℤ) (hab : a ≤ b + 1)
    (h₁ : IsZero (Hobj (b + 1) T.obj₁.obj)) (h₃ : IsZero (Hobj (a - 1) T.obj₃.obj)) :
    ∑ i ∈ Finset.Icc a b, (i.negOnePow : ℤ) • KZero.mk _ ((homologyFunctorB B i).obj T.obj₂) =
      (∑ i ∈ Finset.Icc a b,
          (i.negOnePow : ℤ) • KZero.mk _ ((homologyFunctorB B i).obj T.obj₁)) +
        ∑ i ∈ Finset.Icc a b,
          (i.negOnePow : ℤ) • KZero.mk _ ((homologyFunctorB B i).obj T.obj₃) := by
  refine sum_Icc_eq_add_of_telescope _ _ _ (fun i ↦ (i.negOnePow : ℤ) • kernelClassB B T i) a b hab
    (fun i ↦ ?_) ?_ ?_
  · rw [← smul_sub, ← smul_sub, mk_homologyFunctorB_sub_sub_eq B hT i]
    simp only [Int.negOnePow_succ, Units.val_neg, neg_smul, smul_neg, smul_sub]
    abel
  · rw [kernelClassB_eq_mk_image B hT (a - 1) a (by lia),
      mk_image_eq_zero _ (isZero_homologyFunctorB_obj B h₃), smul_zero]
  · exact (congrArg _ (mk_kernel_eq_zero _ (isZero_homologyFunctorB_obj B h₁))).trans (smul_zero _)

/-- The object `X[0]` of `D^b_B(A)` for an object `X` of `B`. -/
private noncomputable abbrev sngB (X : B.FullSubcategory) : (Db B).FullSubcategory :=
  ⟨(DerivedCategory.singleFunctor A 0).obj X.obj,
    ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩, fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · exact B.prop_of_iso
          ((DerivedCategory.singleFunctorCompHomologyFunctorIso A 0).app X.obj).symm X.property
      · refine B.prop_of_isZero (isZero_Hobj_of_bounds (n := 0) (m := 0) inferInstance
          inferInstance n ?_)
        rcases hn.lt_or_gt with h | h
        · exact Or.inl h
        · exact Or.inr h⟩

private lemma clsT_sngB_eq_add {S : ShortComplex B.FullSubcategory} (hS : S.ShortExact) :
    clsT (sngB B S.X₂) = clsT (sngB B S.X₁) + clsT (sngB B S.X₃) :=
  clsT_eq_add_of_distTriang_ι ((DerivedCategory.singleFunctor A 0).map S.f.hom)
    ((DerivedCategory.singleFunctor A 0).map S.g.hom) (shortExact_map_ι B hS).singleδ
    (shortExact_map_ι B hS).singleTriangle_distinguished

/-- The homomorphism `K₀(B) ⟶ K₀(D^b_B(A))` with `[X] ↦ [X[0]]`. -/
private noncomputable def toK0B :
    KZero B.FullSubcategory →+ Pretriangulated.K0 (Db B).FullSubcategory :=
  KZero.lift (fun X ↦ clsT (sngB B X)) fun _ hS ↦ clsT_sngB_eq_add B hS

private lemma toK0B_mk (X : B.FullSubcategory) : toK0B B (KZero.mk _ X) = clsT (sngB B X) :=
  KZero.lift_mk _ _ _

omit hDb in
/-- The class `∑ (-1)ⁱ [Hⁱ(X[0])]` is `[X]`. -/
private lemma eulerCharB_sng (X : B.FullSubcategory) : eulerCharB B (sngB B X) = KZero.mk _ X := by
  have hge : TStructure.t.IsGE (sngB B X).obj 0 := inferInstance
  have hle : TStructure.t.IsLE (sngB B X).obj 0 := inferInstance
  rw [eulerCharB_eq_sum B _ 0 0 (fun i hi ↦ isZero_Hobj_of_bounds hge hle i hi)]
  simp only [Finset.Icc_self, Finset.sum_singleton, Int.negOnePow_zero, Units.val_one, one_smul]
  exact KZero.mk_eq_of_iso (ObjectProperty.isoMk _
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso A 0).app X.obj))

/-- The homomorphism `K₀(D^b_B(A)) ⟶ K₀(B)` with `[X] ↦ ∑ (-1)ⁱ [Hⁱ(X)]`. -/
private noncomputable def ofK0B :
    Pretriangulated.K0 (Db B).FullSubcategory →+ KZero B.FullSubcategory :=
  liftCls _ (fun X ↦ eulerCharB B X) (by
    rintro x ⟨T, hT, rfl⟩
    simp only [map_sub, FreeAbelianGroup.lift_apply_of]
    obtain ⟨a, b, hab, H₁, H₂, H₃⟩ :=
      exists_interval_isZero_Hobj T.obj₁.property.1 T.obj₂.property.1 T.obj₃.property.1
    rw [eulerCharB_eq_sum B _ a b H₂, eulerCharB_eq_sum B _ a b H₁, eulerCharB_eq_sum B _ a b H₃,
      sum_Icc_eq_of_distTriangB B hT a b hab (H₁ (b + 1) (Or.inr (by lia)))
        (H₃ (a - 1) (Or.inl (by lia)))]
    abel)

private lemma ofK0B_clsT (X : (Db B).FullSubcategory) : ofK0B B (clsT X) = eulerCharB B X :=
  liftCls_cls _ _ _ _

private lemma ofK0B_comp_toK0B (y : KZero B.FullSubcategory) : ofK0B B (toK0B B y) = y :=
  DFunLike.congr_fun (KZero.hom_ext (F := (ofK0B B).comp (toK0B B)) (F' := AddMonoidHom.id _)
    fun X ↦ by rw [AddMonoidHom.comp_apply, toK0B_mk, ofK0B_clsT, eulerCharB_sng,
      AddMonoidHom.id_apply]) y

/-- The class of an object of `D^b_B(A)` with cohomology in one degree lies in the image of `K₀(B)`.
-/
private lemma clsT_mem_rangeB_of_isGE_of_isLE (X : (Db B).FullSubcategory) (a : ℤ)
    (hge : TStructure.t.IsGE X.obj a) (hle : TStructure.t.IsLE X.obj a) :
    clsT X ∈ AddMonoidHom.range (toK0B B) := by
  have h1 : TStructure.t.IsGE ((X.obj)⟦a⟧) 0 := TStructure.t.isGE_shift X.obj a a 0 (by lia)
  have h2 : TStructure.t.IsLE ((X.obj)⟦a⟧) 0 := TStructure.t.isLE_shift X.obj a a 0 (by lia)
  obtain ⟨Y, ⟨e⟩⟩ :=
    DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE ((X.obj)⟦a⟧) 0
  have hY : B Y := B.prop_of_iso
    ((((DerivedCategory.homologyFunctor A 0).shiftIso a 0 a (by lia)).app X.obj).symm ≪≫
      (DerivedCategory.homologyFunctor A 0).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso A 0).app Y) (X.property.2 a)
  have e' : (X⟦a⟧ : (Db B).FullSubcategory) ≅ sngB B ⟨Y, hY⟩ :=
    ObjectProperty.isoMk _ (((Db B).ι.commShiftIso a).app X ≪≫ e)
  refine AddMonoidHom.mem_range.2 ⟨(a.negOnePow : ℤ) • KZero.mk _ (⟨Y, hY⟩ : B.FullSubcategory), ?_⟩
  rw [map_zsmul, toK0B_mk, ← clsT_eq_of_iso e', clsT_shift, smul_smul, ← Units.val_mul,
    Int.units_mul_self, Units.val_one, one_smul]

omit hDb in
/-- The cohomology of `τ^{≤ a} X` lies in `B` for `X` in `D^b_B(A)`. -/
private lemma prop_homology_truncLE (X : (Db B).FullSubcategory) (a n : ℤ) :
    B (Hobj n ((TStructure.t.truncLE a).obj X.obj)) := by
  rcases le_or_gt n a with hn | hn
  · have := isIso_homologyMap_truncLEι_app a n hn X.obj
    exact B.prop_of_iso (asIso ((DerivedCategory.homologyFunctor A n).map
      ((TStructure.t.truncLEι a).app X.obj))).symm (X.property.2 n)
  · exact B.prop_of_isZero (DerivedCategory.isZero_of_isLE _ a n hn)

omit hDb in
/-- The cohomology of `τ^{> a} X` lies in `B` for `X` in `D^b_B(A)`. -/
private lemma prop_homology_truncGT (X : (Db B).FullSubcategory) (a n : ℤ) :
    B (Hobj n ((TStructure.t.truncGT a).obj X.obj)) := by
  rcases le_or_gt n a with hn | hn
  · exact B.prop_of_isZero (DerivedCategory.isZero_of_isGE _ (a + 1) n (by lia))
  · have : IsIso ((DerivedCategory.homologyFunctor A n).map
        ((TStructure.t.truncGTπ a).app X.obj)) :=
      isIso_homologyMap_truncGEπ_app (a + 1) n (by lia) X.obj
    exact B.prop_of_iso (asIso ((DerivedCategory.homologyFunctor A n).map
      ((TStructure.t.truncGTπ a).app X.obj))) (X.property.2 n)

/-- The class of an object of `D^b_B(A)` with cohomology in `[a, b]` lies in the image of `K₀(B)`.
-/
private lemma clsT_mem_rangeB_aux (n : ℕ) : ∀ (X : (Db B).FullSubcategory) (a b : ℤ),
    TStructure.t.IsGE X.obj a → TStructure.t.IsLE X.obj b → b < a + n →
    clsT X ∈ AddMonoidHom.range (toK0B B) := by
  induction n with
  | zero =>
    intro X a b hge hle hn
    exact clsT_mem_range_of_isZero_obj (TStructure.t.isZero X.obj b a (by lia))
  | succ n ih =>
    intro X a b hge hle hn
    by_cases hab : a ≤ b
    · have hLge : TStructure.t.IsGE ((TStructure.t.truncLE a).obj X.obj) a :=
        TStructure.t.isGE_of_iso
          ((TStructure.t.truncLEIsoTruncLT a (a + 1) rfl).app X.obj).symm a
      have hRle : TStructure.t.IsLE ((TStructure.t.truncGT a).obj X.obj) b :=
        TStructure.t.isLE_of_iso
          ((TStructure.t.truncGTIsoTruncGE a (a + 1) rfl).app X.obj).symm b
      have hsum : clsT X =
          clsT (⟨(TStructure.t.truncLE a).obj X.obj, ⟨⟨a, hLge⟩, ⟨a, inferInstance⟩⟩,
            prop_homology_truncLE B X a⟩ : (Db B).FullSubcategory) +
          clsT (⟨(TStructure.t.truncGT a).obj X.obj, ⟨⟨a + 1, inferInstance⟩, ⟨b, hRle⟩⟩,
            prop_homology_truncGT B X a⟩ : (Db B).FullSubcategory) :=
        clsT_eq_add_of_distTriang_ι ((TStructure.t.truncLEι a).app X.obj)
          ((TStructure.t.truncGTπ a).app X.obj) ((TStructure.t.truncGTδLE a).app X.obj)
          (TStructure.t.triangleLEGT_distinguished a X.obj)
      rw [hsum]
      exact add_mem (clsT_mem_rangeB_of_isGE_of_isLE B _ a hLge inferInstance)
        (ih _ (a + 1) b inferInstance hRle (by lia))
    · exact clsT_mem_range_of_isZero_obj (TStructure.t.isZero X.obj b a (by lia))

private lemma surjective_toK0B : Function.Surjective ⇑(toK0B B) :=
  surjective_of_clsT_mem_range _ fun X ↦ by
    obtain ⟨a, ha⟩ := X.property.1.1
    obtain ⟨b, hb⟩ := X.property.1.2
    exact clsT_mem_rangeB_aux B (b + 1 - a).toNat X a b ha hb (by lia)

end Db

open DerivedCategory in
/-- Let `B` be a weak Serre subcategory of an abelian category `A` and `D^b_B(A)` the category of
the bounded objects of `D(A)` with cohomology in `B`. There is an isomorphism `K₀(B) ≃+
K₀(D^b_B(A))` with `[X] ↦ [X[0]]`, whose inverse is `[Y] ↦ ∑ (-1)ⁱ [Hⁱ(Y)]`. -/
@[stacks 0FCS "isomorphism `[B] ↦ [B[0]]` with inverse `[X] ↦ ∑ (-1)ⁱ [Hⁱ(X)]`"]
theorem DerivedCategory.exists_addEquiv_K0_symm_eq_finsum_of_isWeakSerreClass
    {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
    (B : ObjectProperty A) [B.IsWeakSerreClass]
    {P : ObjectProperty (DerivedCategory A)}
    (hP : P = (DerivedCategory.TStructure.t (C := A)).bounded ⊓
      fun X ↦ ∀ n : ℤ, B ((DerivedCategory.homologyFunctor A n).obj X))
    [P.IsTriangulated] :
    ∃ e : KZero B.FullSubcategory ≃+ Pretriangulated.K0 P.FullSubcategory,
      (∀ X : B.FullSubcategory, ∃ Y : P.FullSubcategory,
          Nonempty (P.ι.obj Y ≅ (DerivedCategory.singleFunctor A 0).obj (B.ι.obj X))) ∧
        (∀ (X : B.FullSubcategory) (Y : P.FullSubcategory),
          (P.ι.obj Y ≅ (DerivedCategory.singleFunctor A 0).obj (B.ι.obj X)) →
            e (KZero.mk B.FullSubcategory X) =
              QuotientAddGroup.mk (FreeAbelianGroup.of Y)) ∧
        ∀ Y : P.FullSubcategory,
          e.symm (QuotientAddGroup.mk (FreeAbelianGroup.of Y)) =
            ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • KZero.mk B.FullSubcategory
              ⟨(DerivedCategory.homologyFunctor A i).obj Y.obj, (hP.le _ Y.property).2 i⟩ := by
  subst hP
  let e := AddEquiv.ofBijective (toK0B B)
    ⟨Function.LeftInverse.injective (ofK0B_comp_toK0B B), surjective_toK0B B⟩
  refine ⟨e, fun X ↦ ⟨sngB B X, ⟨Iso.refl _⟩⟩,
    fun X Y i ↦ (toK0B_mk B X).trans (clsT_eq_of_iso (ObjectProperty.isoMk _ i)).symm,
    fun Y ↦ ?_⟩
  obtain ⟨y, hy⟩ := surjective_toK0B B (clsT Y)
  calc e.symm (clsT Y) = e.symm (e y) := congrArg e.symm hy.symm
    _ = ofK0B B (toK0B B y) := by rw [AddEquiv.symm_apply_apply, ofK0B_comp_toK0B]
    _ = eulerCharB B Y := by rw [hy, ofK0B_clsT]

end

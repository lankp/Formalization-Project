/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Morphisms into a bounded object with acyclic cohomology

Let `U` be an object of an abelian category and `E` a bounded object of the derived category with
`Extⁿ(U, Hⁱ(E)) = 0` for all `i` and all `n > 0`.  Then `Hom(U[0], E[j]) ≅ Hom(U, Hʲ(E))` for every
`j`.

## Main definitions

* `DerivedCategory.IsHomAcyclic`: the objects `M` with `Extⁿ(U, M) = 0` for all `n > 0`.

## Main results

* `DerivedCategory.nonempty_hom_shift_equiv`: the isomorphism above.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Lemma 4.1.
-/

@[expose] public section

open CategoryTheory Limits Pretriangulated Triangulated

universe w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The objects `M` with `Extⁿ(U, M) = 0` for all `n > 0`, expressed by morphisms of the derived
category. -/
def IsHomAcyclic (U : C) : ObjectProperty C := fun M ↦
  ∀ (n : ℤ), 0 < n → ∀ f : (singleFunctor C 0).obj U ⟶ ((singleFunctor C 0).obj M)⟦n⟧, f = 0

instance (U : C) : (IsHomAcyclic U).IsClosedUnderIsomorphisms where
  of_iso e h n hn f := by
    have := h n hn (f ≫ ((singleFunctor C 0).map e.inv)⟦n⟧')
    have h2 := congr($this ≫ ((singleFunctor C 0).map e.hom)⟦n⟧')
    simpa [← Functor.map_comp] using h2

private theorem isHomAcyclic_of_isZero (U : C) {M : C} (hM : IsZero M) : IsHomAcyclic U M :=
  fun n _ _ ↦ ((shiftFunctor _ n).map_isZero ((singleFunctor C 0).map_isZero hM)).eq_of_tgt _ _

variable (U : C)

/-- Let `g : E ⟶ E'` be a morphism that is an isomorphism on `H⁰` and for which composition with `g`
is a bijection `Hom(U[0], E) → Hom(U[0], E')`.  Then `H⁰` is bijective on `Hom(U[0], E)` exactly
when it is on `Hom(U[0], E')`. -/
theorem bijective_homologyMap_of_bijective_comp {E E' : DerivedCategory C} (g : E ⟶ E')
    [IsIso ((homologyFunctor C 0).map g)]
    (hg : Function.Bijective fun f : (singleFunctor C 0).obj U ⟶ E ↦ f ≫ g) :
    (Function.Bijective fun f : (singleFunctor C 0).obj U ⟶ E ↦ (homologyFunctor C 0).map f) ↔
      Function.Bijective fun f : (singleFunctor C 0).obj U ⟶ E' ↦ (homologyFunctor C 0).map f := by
  have h : (fun f : (singleFunctor C 0).obj U ⟶ E' ↦ (homologyFunctor C 0).map f) ∘
      (fun f : (singleFunctor C 0).obj U ⟶ E ↦ f ≫ g) =
      (fun f ↦ f ≫ (homologyFunctor C 0).map g) ∘
        fun f : (singleFunctor C 0).obj U ⟶ E ↦ (homologyFunctor C 0).map f := by
    ext f
    simp
  have h' : Function.Bijective fun f : (homologyFunctor C 0).obj ((singleFunctor C 0).obj U) ⟶
      (homologyFunctor C 0).obj E ↦ f ≫ (homologyFunctor C 0).map g :=
    (Iso.homToEquiv (asIso ((homologyFunctor C 0).map g))).bijective
  rw [← Function.Bijective.of_comp_iff _ hg, h, Function.Bijective.of_comp_iff' h']

private theorem bijective_homologyMap_single_zero (M : C) :
    Function.Bijective fun f : (singleFunctor C 0).obj U ⟶ (singleFunctor C 0).obj M ↦
      (homologyFunctor C 0).map f := by
  have h (f : U ⟶ M) : (homologyFunctor C 0).map ((singleFunctor C 0).map f) =
      (singleFunctorCompHomologyFunctorIso C 0).hom.app U ≫ f ≫
        (singleFunctorCompHomologyFunctorIso C 0).inv.app M := by
    have := (singleFunctorCompHomologyFunctorIso C 0).hom.naturality f
    rw [← reassoc_of% this]
    simp
  constructor
  · intro f f' hf
    obtain ⟨f, rfl⟩ := (singleFunctor C 0).map_surjective f
    obtain ⟨f', rfl⟩ := (singleFunctor C 0).map_surjective f'
    dsimp at hf
    rw [h, h, cancel_epi, cancel_mono] at hf
    rw [hf]
  · intro g
    exact ⟨(singleFunctor C 0).map ((singleFunctorCompHomologyFunctorIso C 0).inv.app U ≫ g ≫
      (singleFunctorCompHomologyFunctorIso C 0).hom.app M), by dsimp; rw [h]; simp⟩

section Triangle

variable {T : Triangle (DerivedCategory C)} (hT : T ∈ distTriang (DerivedCategory C))

include hT

/-- In a distinguished triangle `X ⟶ E ⟶ Y ⟶ X[1]` with `Hom(A, Y) = 0` and `Hom(A, Y[-1]) = 0`,
composition with the first map is a bijection `Hom(A, X) → Hom(A, E)`. -/
theorem bijective_comp_mor₁ {A : DerivedCategory C} (h₃ : ∀ f : A ⟶ T.obj₃, f = 0)
    (h₃' : ∀ f : A ⟶ T.obj₃⟦(-1 : ℤ)⟧, f = 0) :
    Function.Bijective fun f : A ⟶ T.obj₁ ↦ f ≫ T.mor₁ := by
  constructor
  · refine (injective_iff_map_eq_zero (Preadditive.rightComp A T.mor₁)).2 fun f hf ↦ ?_
    obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) f hf
    exact (congrArg (· ≫ _) (h₃' g)).trans zero_comp
  · intro g
    obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₂ _ hT g (h₃ _)
    exact ⟨f, hf.symm⟩

/-- In a distinguished triangle `X ⟶ E ⟶ Y ⟶ X[1]` with `Hom(A, X) = 0` and `Hom(A, X[1]) = 0`,
composition with the second map is a bijection `Hom(A, E) → Hom(A, Y)`. -/
theorem bijective_comp_mor₂ {A : DerivedCategory C} (h₁ : ∀ f : A ⟶ T.obj₁, f = 0)
    (h₁' : ∀ f : A ⟶ T.obj₁⟦(1 : ℤ)⟧, f = 0) :
    Function.Bijective fun f : A ⟶ T.obj₂ ↦ f ≫ T.mor₂ := by
  constructor
  · refine (injective_iff_map_eq_zero (Preadditive.rightComp A T.mor₂)).2 fun f hf ↦ ?_
    obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₂ _ hT f hf
    exact (congrArg (· ≫ _) (h₁ g)).trans zero_comp
  · intro g
    obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₃ _ hT g (h₁' _)
    exact ⟨f, hf.symm⟩

/-- In a distinguished triangle, the first map is an isomorphism on `Hⁿ` if the third object has no
cohomology in the degrees `n - 1` and `n`.  AxiomMath has this as `isIso_homologyMap_mor₁_of_isZero`
(`StacksFrontier.Algebra.Homology.DerivedCategory.AdjunctionUnitTruncations`), which the modules on
Mathlib alone cannot import. -/
theorem isIso_homologyMap_mor₁ (n : ℤ) (h : IsZero ((homologyFunctor C (n - 1)).obj T.obj₃))
    (h' : IsZero ((homologyFunctor C n).obj T.obj₃)) : IsIso ((homologyFunctor C n).map T.mor₁) :=
  have := (HomologySequence.epi_homologyMap_mor₁_iff _ hT n).2 (h'.eq_of_tgt _ _)
  have := (HomologySequence.mono_homologyMap_mor₁_iff _ hT (n - 1) n).2 (h.eq_of_src _ _)
  isIso_of_mono_of_epi _

/-- In a distinguished triangle, the second map is an isomorphism on `Hⁿ` if the first object has no
cohomology in the degrees `n` and `n + 1`.  AxiomMath has this as `isIso_homologyMap_mor₂_of_isZero`
(`StacksFrontier.Algebra.Homology.DerivedCategory.AdjunctionUnitTruncations`), which the modules on
Mathlib alone cannot import. -/
theorem isIso_homologyMap_mor₂ (n : ℤ) (h : IsZero ((homologyFunctor C n).obj T.obj₁))
    (h' : IsZero ((homologyFunctor C (n + 1)).obj T.obj₁)) :
    IsIso ((homologyFunctor C n).map T.mor₂) :=
  have := (HomologySequence.mono_homologyMap_mor₂_iff _ hT n).2 (h.eq_of_src _ _)
  have := (HomologySequence.epi_homologyMap_mor₂_iff _ hT n (n + 1)).2 (h'.eq_of_tgt _ _)
  isIso_of_mono_of_epi _

/-! Let `X ⟶ E ⟶ Y ⟶ X[1]` be a distinguished triangle with `X` in `D^{≤ b-1}` and `Y` in `D^{≥ b}`.
-/

private theorem isIso_homologyMap_mor₁_of_lt {b : ℤ} (h₃ : T.obj₃.IsGE b) {i : ℤ} (hi : i < b) :
    IsIso ((homologyFunctor C i).map T.mor₁) :=
  isIso_homologyMap_mor₁ hT i (T.obj₃.isZero_of_isGE b _ (by lia)) (T.obj₃.isZero_of_isGE b _ hi)

private theorem isIso_homologyMap_mor₂_of_le {b : ℤ} (h₁ : T.obj₁.IsLE (b - 1)) {i : ℤ}
    (hi : b ≤ i) : IsIso ((homologyFunctor C i).map T.mor₂) :=
  isIso_homologyMap_mor₂ hT i (T.obj₁.isZero_of_isLE (b - 1) _ (by lia))
    (T.obj₁.isZero_of_isLE (b - 1) _ (by lia))

private theorem isGE_obj₁ {a b : ℤ} (h₁ : T.obj₁.IsLE (b - 1)) (h₃ : T.obj₃.IsGE b)
    (h₂ : T.obj₂.IsGE a) : T.obj₁.IsGE a :=
  (T.obj₁.isGE_iff a).2 fun i hi ↦ by
    obtain hi' | hi' := lt_or_ge i b
    · have := isIso_homologyMap_mor₁_of_lt hT h₃ hi'
      exact (T.obj₂.isZero_of_isGE a i hi).of_iso (asIso ((homologyFunctor C i).map T.mor₁))
    · exact T.obj₁.isZero_of_isLE (b - 1) i (by lia)

private theorem isLE_obj₃ {b : ℤ} (h₁ : T.obj₁.IsLE (b - 1)) (h₂ : T.obj₂.IsLE b) :
    T.obj₃.IsLE b :=
  (T.obj₃.isLE_iff b).2 fun i hi ↦
    have := isIso_homologyMap_mor₂_of_le hT h₁ hi.le
    (T.obj₂.isZero_of_isLE b i hi).of_iso (asIso ((homologyFunctor C i).map T.mor₂)).symm

private theorem isHomAcyclic_homology_obj₁ {b : ℤ} (h₁ : T.obj₁.IsLE (b - 1))
    (h₃ : T.obj₃.IsGE b) (h : ∀ i, IsHomAcyclic U ((homologyFunctor C i).obj T.obj₂)) (i : ℤ) :
    IsHomAcyclic U ((homologyFunctor C i).obj T.obj₁) := by
  obtain hi' | hi' := lt_or_ge i b
  · have := isIso_homologyMap_mor₁_of_lt hT h₃ hi'
    exact (IsHomAcyclic U).prop_of_iso (asIso ((homologyFunctor C i).map T.mor₁)).symm (h i)
  · exact isHomAcyclic_of_isZero U (T.obj₁.isZero_of_isLE (b - 1) i (by lia))

/-- If `0 < b`, bijectivity of `H⁰` on `Hom(U[0], X)` gives it on `Hom(U[0], E)`. -/
private theorem bijective_homologyMap_obj₂_of_pos {b : ℤ} (hb : 0 < b) (h₃ : T.obj₃.IsGE b)
    (h : Function.Bijective
      fun f : (singleFunctor C 0).obj U ⟶ T.obj₁ ↦ (homologyFunctor C 0).map f) :
    Function.Bijective
      fun f : (singleFunctor C 0).obj U ⟶ T.obj₂ ↦ (homologyFunctor C 0).map f := by
  have := isIso_homologyMap_mor₁_of_lt hT h₃ hb
  refine (bijective_homologyMap_of_bijective_comp U T.mor₁ (bijective_comp_mor₁ hT ?_ ?_)).1 h
  · exact fun f ↦ TStructure.t.zero_of_isLE_of_isGE f 0 b hb inferInstance
      (inferInstanceAs (TStructure.t.IsGE T.obj₃ b))
  · have : TStructure.t.IsGE (T.obj₃⟦(-1 : ℤ)⟧) (b + 1) :=
      TStructure.t.isGE_shift T.obj₃ b (-1) (b + 1)
    exact fun f ↦ TStructure.t.zero_of_isLE_of_isGE f 0 (b + 1) (by lia) inferInstance this

/-- If `b ≤ 0` and `H⁰` is bijective on `Hom(U[0], X)` and `Hom(U[0], X[1])`, then bijectivity on
`Hom(U[0], Y)` gives it on `Hom(U[0], E)`. -/
private theorem bijective_homologyMap_obj₂_of_nonpos {b : ℤ} (hb : b ≤ 0)
    (h₁ : T.obj₁.IsLE (b - 1))
    (h : Function.Bijective
      fun f : (singleFunctor C 0).obj U ⟶ T.obj₁ ↦ (homologyFunctor C 0).map f)
    (h' : Function.Bijective
      fun f : (singleFunctor C 0).obj U ⟶ T.obj₁⟦(1 : ℤ)⟧ ↦ (homologyFunctor C 0).map f)
    (h₃ : Function.Bijective
      fun f : (singleFunctor C 0).obj U ⟶ T.obj₃ ↦ (homologyFunctor C 0).map f) :
    Function.Bijective
      fun f : (singleFunctor C 0).obj U ⟶ T.obj₂ ↦ (homologyFunctor C 0).map f := by
  have := isIso_homologyMap_mor₂_of_le hT h₁ hb
  have : TStructure.t.IsLE (T.obj₁⟦(1 : ℤ)⟧) (b - 2) :=
    TStructure.t.isLE_shift T.obj₁ (b - 1) 1 (b - 2)
  exact (bijective_homologyMap_of_bijective_comp U T.mor₂ (bijective_comp_mor₂ hT
    (fun _ ↦ h.1 ((T.obj₁.isZero_of_isLE (b - 1) _ (by lia)).eq_of_tgt _ _))
    fun _ ↦ h'.1 ((isZero_of_isLE (T.obj₁⟦(1 : ℤ)⟧) (b - 2) 0 (by lia)).eq_of_tgt _ _))).2 h₃

end Triangle

private theorem bijective_homologyMap_of_forall_eq_zero (Z : DerivedCategory C)
    (h₀ : ∀ f : (singleFunctor C 0).obj U ⟶ Z, f = 0)
    (hZ : IsZero ((homologyFunctor C 0).obj Z)) :
    Function.Bijective fun f : (singleFunctor C 0).obj U ⟶ Z ↦ (homologyFunctor C 0).map f :=
  ⟨fun f g _ ↦ (h₀ f).trans (h₀ g).symm, fun _ ↦ ⟨0, hZ.eq_of_tgt _ _⟩⟩

/-- If `Y` is concentrated in one degree `b ≤ 0` and `Extⁿ(U, H^b(Y)) = 0` for `n > 0`, then `H⁰` is
bijective on `Hom(U[0], Y)`. -/
private theorem bijective_homologyMap_of_isGE_of_isLE (Y : DerivedCategory C) {b : ℤ} (hb : b ≤ 0)
    [Y.IsGE b] [Y.IsLE b] (h : IsHomAcyclic U ((homologyFunctor C b).obj Y)) :
    Function.Bijective fun f : (singleFunctor C 0).obj U ⟶ Y ↦ (homologyFunctor C 0).map f := by
  obtain ⟨M, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE Y b
  have hM : IsHomAcyclic U M := (IsHomAcyclic U).prop_of_iso
    ((homologyFunctor C b).mapIso e ≪≫ (singleFunctorCompHomologyFunctorIso C b).app M) h
  obtain rfl | hb := eq_or_lt_of_le hb
  · exact (bijective_homologyMap_of_bijective_comp U e.hom (Iso.homToEquiv e).bijective).2
      (bijective_homologyMap_single_zero U M)
  · refine bijective_homologyMap_of_forall_eq_zero U Y (fun f ↦ ?_) (Y.isZero_of_isLE b 0 hb)
    let e' : Y ≅ ((singleFunctor C 0).obj M)⟦-b⟧ :=
      e ≪≫ (((singleFunctors C).shiftIso (-b) b 0 (by lia)).app M).symm
    rw [← cancel_mono e'.hom, zero_comp]
    exact hM (-b) (by lia) _

/-- Let `E` be an object of `D^{[a, b]}` whose cohomology objects `M` satisfy `Extⁿ(U, M) = 0` for
`n > 0`.  Then `H⁰` is a bijection from `Hom(U[0], E)` to the morphisms `H⁰(U[0]) ⟶ H⁰(E)`.  The
proof is by induction on the length of `[a, b]`, with the triangle `τ^{≤ b-1} E ⟶ E ⟶ H^b(E)[-b]`.
-/
theorem bijective_homologyMap_of_isHomAcyclic (n : ℕ) (a b : ℤ) (hab : b < a + n)
    (E : DerivedCategory C) [hEa : E.IsGE a] [hEb : E.IsLE b]
    (h : ∀ i, IsHomAcyclic U ((homologyFunctor C i).obj E)) :
    Function.Bijective fun f : (singleFunctor C 0).obj U ⟶ E ↦ (homologyFunctor C 0).map f := by
  induction n generalizing a b E with
  | zero =>
    have hE : IsZero E := TStructure.t.isZero E b a (by simpa using hab)
    exact bijective_homologyMap_of_forall_eq_zero U E (fun f ↦ hE.eq_of_tgt _ _)
      ((homologyFunctor C 0).map_isZero hE)
  | succ n ih =>
    obtain ⟨X, Y, hX, hY, f, g, k, hT⟩ := TStructure.t.exists_triangle E (b - 1) b (by simp)
    have hX : X.IsLE (b - 1) := ⟨hX⟩
    have hY : Y.IsGE b := ⟨hY⟩
    have : X.IsGE a := isGE_obj₁ hT hX hY hEa
    have : Y.IsLE b := isLE_obj₃ hT hX hEb
    have hXh (i : ℤ) : IsHomAcyclic U ((homologyFunctor C i).obj X) :=
      isHomAcyclic_homology_obj₁ U hT hX hY h i
    have hX₀ := ih a (b - 1) (by push_cast at hab; lia) X hXh
    obtain hb | hb := lt_or_ge 0 b
    · exact bijective_homologyMap_obj₂_of_pos U hT hb hY hX₀
    · have : TStructure.t.IsLE (X⟦(1 : ℤ)⟧) (b - 2) := TStructure.t.isLE_shift X (b - 1) 1 (b - 2)
      have : TStructure.t.IsGE (X⟦(1 : ℤ)⟧) (a - 1) := TStructure.t.isGE_shift X a 1 (a - 1)
      have : IsIso ((homologyFunctor C b).map g) := isIso_homologyMap_mor₂_of_le hT hX le_rfl
      exact bijective_homologyMap_obj₂_of_nonpos U hT hb hX hX₀
        (ih (a - 1) (b - 2) (by push_cast at hab; lia) (X⟦(1 : ℤ)⟧) fun i ↦
          (IsHomAcyclic U).prop_of_iso
            (((homologyFunctor C 0).shiftIso 1 i (i + 1) (by lia)).app X).symm (hXh (i + 1)))
        (bijective_homologyMap_of_isGE_of_isLE U Y hb
          ((IsHomAcyclic U).prop_of_iso (asIso ((homologyFunctor C b).map g)) (h b)))

/-- Let `E` be a bounded object of the derived category whose cohomology objects `M` satisfy
`Extⁿ(U, M) = 0` for `n > 0`.  Then `Hom(U[0], E[j]) ≅ Hom(U, Hʲ(E))` for every `j`. -/
theorem nonempty_hom_shift_equiv (E : DerivedCategory C) (a b : ℤ) [E.IsGE a] [E.IsLE b]
    (h : ∀ i, IsHomAcyclic U ((homologyFunctor C i).obj E)) (j : ℤ) :
    Nonempty (((singleFunctor C 0).obj U ⟶ E⟦j⟧) ≃+ (U ⟶ (homologyFunctor C j).obj E)) := by
  have : TStructure.t.IsLE (E⟦j⟧) (b - j) := TStructure.t.isLE_shift E b j (b - j)
  have : TStructure.t.IsGE (E⟦j⟧) (a - j) := TStructure.t.isGE_shift E a j (a - j)
  have hb := bijective_homologyMap_of_isHomAcyclic U (b - a + 1).toNat (a - j) (b - j)
    (by lia) (E⟦j⟧) fun i ↦ (IsHomAcyclic U).prop_of_iso
      (((homologyFunctor C 0).shiftIso j i (i + j) (by lia)).app E).symm (h (i + j))
  refine ⟨(AddEquiv.ofBijective ((homologyFunctor C 0).mapAddHom) hb).trans ?_⟩
  exact
    { ((singleFunctorCompHomologyFunctorIso C 0).app U).homCongr
        (((homologyFunctor C 0).shiftIso j 0 j (by lia)).app E) with
      map_add' := fun f g ↦
        (congrArg (_ ≫ ·) (Preadditive.add_comp _ _ _ f g _)).trans
          (Preadditive.comp_add _ _ _ _ _ _) }

end DerivedCategory

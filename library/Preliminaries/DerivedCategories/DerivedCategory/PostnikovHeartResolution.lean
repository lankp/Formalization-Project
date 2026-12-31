/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/PostnikovHeartResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.SequentialPostnikovSystems
public import Preliminaries.CohomologyOnSites.DerivedTensor.ShiftedDegreeZero
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Preliminaries.DerivedCategories.DerivedCategory.TruncGELTSingle

/-!
# The Postnikov system of a resolution

Let `C` be an abelian category and `⋯ ⟶ X₂ ⟶ X₁ ⟶ X₀` a complex in `D(C)` whose terms have
cohomology only in degree `0`. Suppose that `⋯ ⟶ H⁰(X₁) ⟶ H⁰(X₀) ⟶ O ⟶ 0` is exact, and let
`Y₀, Y₁, …` be a sequential Postnikov system of the complex.

## Main results

* `CategoryTheory.Triangulated.SequentialPostnikovSystem.isZero_homology_shift_obj`: `Yₙ⟦n⟧` has
  cohomology only in degrees `-n` and `0`.
* `CategoryTheory.Triangulated.SequentialPostnikovSystem.nonempty_homology_obj_iso`: `Hⁿ(Yₙ) ≅ O`
  for `n ≥ 1`.
* `CategoryTheory.Triangulated.SequentialPostnikovSystem.exists_distTriang_shift_obj`: for `n ≥ 1`
  there is a distinguished triangle `W ⟶ Yₙ⟦n⟧ ⟶ O[0] ⟶ W⟦1⟧` with `W` in degree `-n`.

## References

* [Stacks Project, Section 0G07](https://stacks.math.columbia.edu/tag/0G07)
* [Stacks Project, Tag 0D8Z](https://stacks.math.columbia.edu/tag/0D8Z)
-/

@[expose] public noncomputable section

open CategoryTheory Limits Pretriangulated

universe w v u

namespace CategoryTheory.Triangulated.SequentialPostnikovSystem

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {X : ℕ → DerivedCategory C} {d : ∀ n, X (n + 1) ⟶ X n}
  (P : SequentialPostnikovSystem X d)

/-- The distinguished triangle `Yₙ₊₁ ⟶ Xₙ₊₁ ⟶ Yₙ ⟶ Yₙ₊₁⟦1⟧` of the system. -/
abbrev triangle (n : ℕ) : Triangle (DerivedCategory C) :=
  Triangle.mk (P.π (n + 1)) (P.p n) (P.δ n)

omit [HasDerivedCategory.{w} C] in
/-- Let `Y ⟶ Xn` be the kernel of `Xn ⟶ Xm` and `Z ⟶ Xn ⟶ Xm` exact. Then `Z ⟶ Y` is an epimorphism.
-/
private theorem epi_of_factor {Z Y Xn Xm : C} (a : Y ⟶ Xn) (b : Xn ⟶ Xm) (hab : a ≫ b = 0)
    [Mono a] (h₁ : (ShortComplex.mk a b hab).Exact) (dn : Z ⟶ Xn) (hdb : dn ≫ b = 0)
    (h₂ : (ShortComplex.mk dn b hdb).Exact) (q : Z ⟶ Y) (hq : q ≫ a = dn) : Epi q := by
  have : Epi (kernel.lift b a hab) := h₁.epi_kernelLift
  have : Mono (kernel.lift b a hab) := mono_of_mono_fac (kernel.lift_ι b a hab)
  have : IsIso (kernel.lift b a hab) := isIso_of_mono_of_epi _
  have hl : kernel.lift b dn hdb = q ≫ kernel.lift b a hab := by
    ext
    rw [kernel.lift_ι, Category.assoc, kernel.lift_ι, hq]
  have : Epi (kernel.lift b dn hdb) := h₂.epi_kernelLift
  rw [show q = kernel.lift b dn hdb ≫ inv (kernel.lift b a hab) by simp [hl]]
  infer_instance

omit [HasDerivedCategory.{w} C] in
/-- The functor `H⁰` carries a complex to a complex. -/
theorem _root_.CategoryTheory.Triangulated.homologyMap_comp_eq_zero [HasDerivedCategory.{w} C]
    {X : ℕ → DerivedCategory C} {d : ∀ n, X (n + 1) ⟶ X n} (hd : ∀ n, d (n + 1) ≫ d n = 0)
    (n : ℕ) :
    (DerivedCategory.homologyFunctor C 0).map (d (n + 1)) ≫
      (DerivedCategory.homologyFunctor C 0).map (d n) = 0 := by
  rw [← Functor.map_comp, hd, Functor.map_zero]

/-- The composition `H⁰(Yₙ₊₁) ⟶ H⁰(Xₙ₊₁) ⟶ H⁰(Xₙ)` is zero. -/
theorem homologyMap_π_comp_eq_zero (n : ℕ) :
    (DerivedCategory.homologyFunctor C 0).map (P.π (n + 1)) ≫
      (DerivedCategory.homologyFunctor C 0).map (d n) = 0 := by
  rw [← Functor.map_comp, ← P.p_comp_π, ← Category.assoc,
    show P.π (n + 1) ≫ P.p n = 0 from comp_distTriang_mor_zero₁₂ _ (P.distinguished n),
    zero_comp, Functor.map_zero]

/-- If `Hⁱ(X₀) = 0`, then `Hⁱ(Y₀) = 0`. -/
private theorem isZero_homology_obj_zero_of_isZero (i : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor C i).obj (X 0))) :
    IsZero ((DerivedCategory.homologyFunctor C i).obj (P.obj 0)) :=
  h.of_iso ((DerivedCategory.homologyFunctor C i).mapIso (asIso (P.π 0)))

/-- If `Hⁱ⁻¹(Yₙ) = 0` and `Hⁱ(Xₙ₊₁) = 0`, then `Hⁱ(Yₙ₊₁) = 0`. -/
private theorem isZero_homology_obj_succ_of_isZero (n : ℕ) (i : ℤ)
    (h₁ : IsZero ((DerivedCategory.homologyFunctor C (i - 1)).obj (P.obj n)))
    (h₂ : IsZero ((DerivedCategory.homologyFunctor C i).obj (X (n + 1)))) :
    IsZero ((DerivedCategory.homologyFunctor C i).obj (P.obj (n + 1))) :=
  (DerivedCategory.HomologySequence.exact₁ (P.triangle n) (P.distinguished n) (i - 1) i
    (by lia)).isZero_of_both_isZero h₁ h₂

/-- If `Hⁿ⁺ⁱ(Yₙ) = 0`, then `Hⁱ(Yₙ⟦n⟧) = 0`. -/
private theorem isZero_homology_shift_obj_of_isZero (n : ℕ) (i : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor C ((n : ℤ) + i)).obj (P.obj n))) :
    IsZero ((DerivedCategory.homologyFunctor C i).obj ((P.obj n)⟦(n : ℤ)⟧)) :=
  h.of_iso ((DCAG.HomologyShift.homologyShiftIso C (n : ℤ) i ((n : ℤ) + i) rfl).app (P.obj n))

/-- Let `n > 0` and let `Z` have cohomology only in degrees `-n` and `0`. Then there is a
distinguished triangle `W ⟶ Z ⟶ H⁰(Z)[0] ⟶ W⟦1⟧` with `W` in degree `-n`. -/
private theorem exists_distTriang_single (Z : DerivedCategory C) (n : ℤ) (hn : 0 < n) [Z.IsLE 0]
    [Z.IsGE (-n)] (hZ : ∀ i : ℤ, -n < i → i < 0 →
      IsZero ((DerivedCategory.homologyFunctor C i).obj Z)) :
    ∃ T : Triangle (DerivedCategory C), T ∈ distTriang _ ∧ Nonempty (T.obj₂ ≅ Z) ∧
      T.obj₁.IsLE (-n) ∧ T.obj₁.IsGE (-n) ∧ Nonempty (T.obj₃ ≅
        (DerivedCategory.singleFunctor C 0).obj ((DerivedCategory.homologyFunctor C 0).obj Z)) := by
  let t := DerivedCategory.TStructure.t (C := C)
  let T := (t.triangleLEGE (-n) (-n + 1) rfl).obj Z
  have hT : T ∈ distTriang _ := t.triangleLEGE_distinguished _ _ rfl Z
  have : T.obj₃.IsGE (-n + 1) := inferInstanceAs (t.IsGE ((t.truncGE (-n + 1)).obj Z) (-n + 1))
  have hi (i : ℤ) (hi : -n < i) : IsIso ((DerivedCategory.homologyFunctor C i).map T.mor₂) :=
    DerivedCategory.isIso_homologyMap_truncGEπ_app (-n + 1) i (by lia) Z
  have : T.obj₃.IsGE 0 := (DerivedCategory.isGE_iff _ _).2 fun i h ↦ by
    by_cases h' : -n < i
    · have := hi i h'
      exact (hZ i h' h).of_iso (asIso ((DerivedCategory.homologyFunctor C i).map T.mor₂)).symm
    · exact DerivedCategory.isZero_of_isGE _ (-n + 1) i (by lia)
  have : T.obj₃.IsLE 0 := (DerivedCategory.isLE_iff _ _).2 fun i h ↦ by
    have := hi i (by lia)
    exact (DerivedCategory.isZero_of_isLE Z 0 i h).of_iso
      (asIso ((DerivedCategory.homologyFunctor C i).map T.mor₂)).symm
  obtain ⟨Y, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE T.obj₃ 0
  have := hi 0 (by lia)
  let e' := ((DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).app Y).symm ≪≫
    (DerivedCategory.homologyFunctor C 0).mapIso e.symm ≪≫
      (asIso ((DerivedCategory.homologyFunctor C 0).map T.mor₂)).symm
  refine ⟨T, hT, ⟨Iso.refl _⟩, inferInstanceAs (t.IsLE ((t.truncLE (-n)).obj Z) (-n)),
    (DerivedCategory.isGE_iff _ _).2 fun i h ↦ ?_,
    ⟨e ≪≫ (DerivedCategory.singleFunctor C 0).mapIso e'⟩⟩
  exact (DerivedCategory.HomologySequence.exact₁ T hT (i - 1) i (by lia)).isZero_of_both_isZero
    (DerivedCategory.isZero_of_isGE _ 0 (i - 1) (by lia))
    (DerivedCategory.isZero_of_isGE Z (-n) i h)

section Bounds

/-- If every `Xₙ` has cohomology only in degrees `≤ m`, then `Yₙ` has cohomology only in degrees `≤
m + n`. -/
theorem isZero_homology_obj_of_lt_of_isLE (m : ℤ)
    (hX : ∀ (n : ℕ) (i : ℤ), m < i → IsZero ((DerivedCategory.homologyFunctor C i).obj (X n)))
    (n : ℕ) (i : ℤ) (hi : m + n < i) :
    IsZero ((DerivedCategory.homologyFunctor C i).obj (P.obj n)) := by
  induction n generalizing i with
  | zero => exact P.isZero_homology_obj_zero_of_isZero i (hX 0 i (by lia))
  | succ n ih =>
    exact P.isZero_homology_obj_succ_of_isZero n i (ih (i - 1) (by lia)) (hX (n + 1) i (by lia))

/-- If every `Xₙ` has cohomology only in degrees `≥ a`, then so has every `Yₙ`. -/
theorem isZero_homology_obj_of_lt_of_isGE (a : ℤ)
    (hX : ∀ (n : ℕ) (i : ℤ), i < a → IsZero ((DerivedCategory.homologyFunctor C i).obj (X n)))
    (n : ℕ) (i : ℤ) (hi : i < a) :
    IsZero ((DerivedCategory.homologyFunctor C i).obj (P.obj n)) := by
  induction n generalizing i with
  | zero => exact P.isZero_homology_obj_zero_of_isZero i (hX 0 i hi)
  | succ n ih =>
    exact P.isZero_homology_obj_succ_of_isZero n i (ih (i - 1) (by lia)) (hX (n + 1) i hi)

end Bounds

section Vanishing

variable (hX : ∀ (n : ℕ) (i : ℤ), i ≠ 0 →
  IsZero ((DerivedCategory.homologyFunctor C i).obj (X n)))
include hX

/-- The cohomology of `Yₙ` is zero in negative degrees. -/
theorem isZero_homology_obj_of_lt_zero (n : ℕ) (i : ℤ) (hi : i < 0) :
    IsZero ((DerivedCategory.homologyFunctor C i).obj (P.obj n)) :=
  P.isZero_homology_obj_of_lt_of_isGE 0 (fun n i hi ↦ hX n i (by lia)) n i hi

/-- The cohomology of `Yₙ` is zero in degrees `> n`. -/
theorem isZero_homology_obj_of_lt (n : ℕ) (i : ℤ) (hi : (n : ℤ) < i) :
    IsZero ((DerivedCategory.homologyFunctor C i).obj (P.obj n)) :=
  P.isZero_homology_obj_of_lt_of_isLE 0 (fun n i hi ↦ hX n i (by lia)) n i (by lia)

/-- The morphism `H⁰(Yₙ) ⟶ H⁰(Xₙ)` is a monomorphism. -/
theorem mono_homologyMap_π (n : ℕ) :
    Mono ((DerivedCategory.homologyFunctor C 0).map (P.π n)) := by
  cases n with
  | zero => infer_instance
  | succ n =>
    exact (DerivedCategory.HomologySequence.exact₁ (P.triangle n) (P.distinguished n)
      (-1) 0 (by lia)).mono_g
        ((P.isZero_homology_obj_of_lt_zero hX n (-1) (by lia)).eq_of_src _ _)

/-- The sequence `H⁰(Yₙ₊₁) ⟶ H⁰(Xₙ₊₁) ⟶ H⁰(Xₙ)` is exact. -/
theorem exact_homologyMap_π (n : ℕ) :
    (ShortComplex.mk ((DerivedCategory.homologyFunctor C 0).map (P.π (n + 1)))
      ((DerivedCategory.homologyFunctor C 0).map (d n))
      (P.homologyMap_π_comp_eq_zero n)).Exact := by
  have := P.mono_homologyMap_π hX n
  let φ : ShortComplex.mk ((DerivedCategory.homologyFunctor C 0).map (P.π (n + 1)))
      ((DerivedCategory.homologyFunctor C 0).map (P.p n))
      (by rw [← Functor.map_comp,
        show P.π (n + 1) ≫ P.p n = 0 from comp_distTriang_mor_zero₁₂ _ (P.distinguished n),
        Functor.map_zero]) ⟶
      ShortComplex.mk ((DerivedCategory.homologyFunctor C 0).map (P.π (n + 1)))
        ((DerivedCategory.homologyFunctor C 0).map (d n))
        (P.homologyMap_π_comp_eq_zero n) :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := (DerivedCategory.homologyFunctor C 0).map (P.π n)
      comm₁₂ := by simp
      comm₂₃ := by
        dsimp
        rw [Category.id_comp, ← Functor.map_comp, P.p_comp_π] }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1
    (DerivedCategory.HomologySequence.exact₂ (P.triangle n) (P.distinguished n) 0)

variable (hd : ∀ n, d (n + 1) ≫ d n = 0)
  (hexact : ∀ n, (ShortComplex.mk ((DerivedCategory.homologyFunctor C 0).map (d (n + 1)))
    ((DerivedCategory.homologyFunctor C 0).map (d n))
    (homologyMap_comp_eq_zero hd n)).Exact)
include hexact

/-- The morphism `H⁰(Xₙ₊₂) ⟶ H⁰(Yₙ₊₁)` is an epimorphism. -/
theorem epi_homologyMap_p (n : ℕ) :
    Epi ((DerivedCategory.homologyFunctor C 0).map (P.p (n + 1))) := by
  have := P.mono_homologyMap_π hX (n + 1)
  exact epi_of_factor _ _ _ (P.exact_homologyMap_π hX n) _ _ (hexact n) _
    (by rw [← Functor.map_comp, P.p_comp_π])

/-- The cohomology of `Yₙ` is zero in degrees `i` with `0 < i < n`. -/
theorem isZero_homology_obj_of_pos_of_lt (n : ℕ) (i : ℤ) (hi₀ : 0 < i) (hi : i < n) :
    IsZero ((DerivedCategory.homologyFunctor C i).obj (P.obj n)) := by
  induction n generalizing i with
  | zero => lia
  | succ n ih =>
    rcases eq_or_lt_of_le (show (1 : ℤ) ≤ i by lia) with rfl | hi₁
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
      have := P.epi_homologyMap_p hX hd hexact n
      have h₃ := DerivedCategory.HomologySequence.exact₃ (P.triangle (n + 1))
        (P.distinguished (n + 1)) 0 1 (by lia)
      exact (DerivedCategory.HomologySequence.exact₁ (P.triangle (n + 1))
        (P.distinguished (n + 1)) 0 1 (by lia)).isZero_X₂ (h₃.epi_f_iff.1 this)
        ((hX (n + 2) 1 (by lia)).eq_of_tgt _ _)
    · exact P.isZero_homology_obj_succ_of_isZero n i (ih (i - 1) (by lia) (by lia))
        (hX (n + 1) i (by lia))

omit hexact in
/-- The morphism `Hⁿ(Yₙ) ⟶ Hⁿ⁺¹(Yₙ₊₁)` is an isomorphism for `n ≥ 1`. -/
theorem isIso_homologySequenceδ (n : ℕ) (hn : 1 ≤ n) :
    IsIso (DerivedCategory.HomologySequence.δ (P.triangle n) (n : ℤ) ((n + 1 : ℕ) : ℤ)
      (by lia)) := by
  have : Mono (DerivedCategory.HomologySequence.δ (P.triangle n) (n : ℤ) ((n + 1 : ℕ) : ℤ)
      (by lia)) :=
    (DerivedCategory.HomologySequence.exact₃ (P.triangle n) (P.distinguished n) (n : ℤ)
      ((n + 1 : ℕ) : ℤ) (Nat.cast_succ n).symm).mono_g ((hX (n + 1) n (by lia)).eq_of_src _ _)
  have : Epi (DerivedCategory.HomologySequence.δ (P.triangle n) (n : ℤ) ((n + 1 : ℕ) : ℤ)
      (by lia)) :=
    (DerivedCategory.HomologySequence.exact₁ (P.triangle n) (P.distinguished n) (n : ℤ)
      ((n + 1 : ℕ) : ℤ) (Nat.cast_succ n).symm).epi_f
        ((hX (n + 1) ((n + 1 : ℕ) : ℤ) (by lia)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end Vanishing

section Top

variable (hX : ∀ (n : ℕ) (i : ℤ), i ≠ 0 →
  IsZero ((DerivedCategory.homologyFunctor C i).obj (X n)))
  {O : C} (ε : (DerivedCategory.homologyFunctor C 0).obj (X 0) ⟶ O)
  (hε : (DerivedCategory.homologyFunctor C 0).map (d 0) ≫ ε = 0)
  (hεexact : (ShortComplex.mk _ _ hε).Exact) [Epi ε]
include hX hεexact

/-- The object `H¹(Y₁)` is isomorphic to `O`. -/
private theorem nonempty_homology_obj_one_iso :
    Nonempty ((DerivedCategory.homologyFunctor C 1).obj (P.obj 1) ≅ O) := by
  have h₃ := DerivedCategory.HomologySequence.exact₃ (P.triangle 0) (P.distinguished 0) 0 1
    (by lia)
  have : Epi (DerivedCategory.HomologySequence.δ (P.triangle 0) 0 1 (by lia)) :=
    (DerivedCategory.HomologySequence.exact₁ (P.triangle 0) (P.distinguished 0) 0 1
      (by lia)).epi_f ((hX 1 1 (by lia)).eq_of_tgt _ _)
  have hcomp : (DerivedCategory.homologyFunctor C 0).map (P.p 0) ≫
      (DerivedCategory.homologyFunctor C 0).map (P.π 0) ≫ ε = 0 := by
    rw [← Category.assoc, ← Functor.map_comp, P.p_comp_π, hε]
  let φ : ShortComplex.mk ((DerivedCategory.homologyFunctor C 0).map (P.p 0))
      ((DerivedCategory.homologyFunctor C 0).map (P.π 0) ≫ ε) hcomp ⟶ ShortComplex.mk _ _ hε :=
    { τ₁ := 𝟙 _, τ₂ := (DerivedCategory.homologyFunctor C 0).map (P.π 0), τ₃ := 𝟙 _
      comm₁₂ := by
        dsimp
        rw [Category.id_comp, ← Functor.map_comp, P.p_comp_π]
      comm₂₃ := by simp }
  have : Epi ((DerivedCategory.homologyFunctor C 0).map (P.π 0) ≫ ε) := epi_comp _ _
  exact ⟨IsColimit.coconePointUniqueUpToIso h₃.gIsCokernel
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 hεexact).gIsCokernel⟩

/-- For `n ≥ 1`, the object `Hⁿ(Yₙ)` is isomorphic to `O`. -/
theorem nonempty_homology_obj_iso (n : ℕ) (hn : 1 ≤ n) :
    Nonempty ((DerivedCategory.homologyFunctor C n).obj (P.obj n) ≅ O) := by
  induction n with
  | zero => lia
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · exact P.nonempty_homology_obj_one_iso hX ε hε hεexact
    · obtain ⟨e⟩ := ih hn'
      have := P.isIso_homologySequenceδ hX n hn'
      exact ⟨(asIso (DerivedCategory.HomologySequence.δ (P.triangle n) (n : ℤ)
        ((n + 1 : ℕ) : ℤ) (Nat.cast_succ n).symm)).symm ≪≫ e⟩

end Top

section Triangle

variable (hX : ∀ (n : ℕ) (i : ℤ), i ≠ 0 →
  IsZero ((DerivedCategory.homologyFunctor C i).obj (X n)))
  (hd : ∀ n, d (n + 1) ≫ d n = 0)
  (hexact : ∀ n, (ShortComplex.mk ((DerivedCategory.homologyFunctor C 0).map (d (n + 1)))
    ((DerivedCategory.homologyFunctor C 0).map (d n))
    (homologyMap_comp_eq_zero hd n)).Exact)
include hX hexact

/-- The isomorphism `Hⁱ(Yₙ⟦n⟧) ≅ Hⁿ⁺ⁱ(Yₙ)`. -/
abbrev homologyShiftObjIso (n : ℕ) (i j : ℤ) (h : (n : ℤ) + i = j) :
    (DerivedCategory.homologyFunctor C i).obj ((P.obj n)⟦(n : ℤ)⟧) ≅
      (DerivedCategory.homologyFunctor C j).obj (P.obj n) :=
  (DCAG.HomologyShift.homologyShiftIso C (n : ℤ) i j h).app (P.obj n)

/-- The object `Yₙ⟦n⟧` has cohomology only in degrees `-n` and `0`. -/
theorem isZero_homology_shift_obj (n : ℕ) (i : ℤ) (hi : i ≠ 0) (hi' : i ≠ -(n : ℤ)) :
    IsZero ((DerivedCategory.homologyFunctor C i).obj ((P.obj n)⟦(n : ℤ)⟧)) := by
  refine P.isZero_homology_shift_obj_of_isZero n i ?_
  rcases lt_trichotomy ((n : ℤ) + i) 0 with h | h | h
  · exact P.isZero_homology_obj_of_lt_zero hX n _ h
  · lia
  · rcases lt_or_gt_of_ne (show (n : ℤ) + i ≠ n by lia) with h' | h'
    · exact P.isZero_homology_obj_of_pos_of_lt hX hd hexact n _ h h'
    · exact P.isZero_homology_obj_of_lt hX n _ h'

/-- The object `Yₙ⟦n⟧` lies in `D^{≤ 0}`. -/
theorem isLE_shift_obj (n : ℕ) : ((P.obj n)⟦(n : ℤ)⟧).IsLE 0 := by
  rw [DerivedCategory.isLE_iff]
  intro i hi
  exact P.isZero_homology_shift_obj hX hd hexact n i (by lia) (by lia)

/-- The object `Yₙ⟦n⟧` lies in `D^{≥ -n}`. -/
theorem isGE_shift_obj (n : ℕ) : ((P.obj n)⟦(n : ℤ)⟧).IsGE (-(n : ℤ)) := by
  rw [DerivedCategory.isGE_iff]
  intro i hi
  exact P.isZero_homology_shift_obj hX hd hexact n i (by lia) (by lia)

variable {O : C} (ε : (DerivedCategory.homologyFunctor C 0).obj (X 0) ⟶ O)
  (hε : (DerivedCategory.homologyFunctor C 0).map (d 0) ≫ ε = 0)
  (hεexact : (ShortComplex.mk _ _ hε).Exact) [Epi ε]
include hεexact

/-- For `n ≥ 1` there is a distinguished triangle `W ⟶ Yₙ⟦n⟧ ⟶ O[0] ⟶ W⟦1⟧` with `W` in degree `-n`.
-/
theorem exists_distTriang_shift_obj (n : ℕ) (hn : 1 ≤ n) :
    ∃ T : Triangle (DerivedCategory C), T ∈ distTriang _ ∧
      Nonempty (T.obj₂ ≅ (P.obj n)⟦(n : ℤ)⟧) ∧ T.obj₁.IsLE (-(n : ℤ)) ∧
        T.obj₁.IsGE (-(n : ℤ)) ∧
        Nonempty (T.obj₃ ≅ (DerivedCategory.singleFunctor C 0).obj O) := by
  have := P.isLE_shift_obj hX hd hexact n
  have := P.isGE_shift_obj hX hd hexact n
  obtain ⟨T, hT, e₂, hLE, hGE, ⟨e₃⟩⟩ := exists_distTriang_single ((P.obj n)⟦(n : ℤ)⟧) n (by lia)
    fun i hi hi' ↦ P.isZero_homology_shift_obj hX hd hexact n i hi'.ne (by lia)
  obtain ⟨eO⟩ := P.nonempty_homology_obj_iso hX ε hε hεexact n hn
  exact ⟨T, hT, e₂, hLE, hGE, ⟨e₃ ≪≫ (DerivedCategory.singleFunctor C 0).mapIso
    (P.homologyShiftObjIso n 0 n (by simp) ≪≫ eO)⟩⟩

end Triangle

end CategoryTheory.Triangulated.SequentialPostnikovSystem

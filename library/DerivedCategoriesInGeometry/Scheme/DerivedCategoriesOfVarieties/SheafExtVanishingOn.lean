/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/SheafExtVanishingOn.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.InternalHomInjectiveComplex

/-!
# Vanishing of the sheaves Ext on an open subset

Let `(X, 𝒪_X)` be a ringed space, `A` an `𝒪_X`-module and `G` an `𝒪_X`-module with injective
resolution `I^•`. The sheaves `𝓔xt^q(A, G)` are the cohomology sheaves of `𝓗om(A, I^•)`. They vanish
on an open subset on which `A` does, and their vanishing passes through the long exact sequence in
the first variable.

## Main definitions

* `DCAG.SheafHomInjective.VanishesOn`: a module vanishes on an open subset.

## Main results

* `DCAG.SheafHomInjective.vanishesOn_homology_cx_of_vanishesOn`: `𝓔xt^q(A, G)` vanishes where `A`
  does.
* `DCAG.SheafHomInjective.vanishesOn_homology_X₂_of_shortExact`,
  `DCAG.SheafHomInjective.vanishesOn_homology_X₃_succ_of_shortExact`,
  `DCAG.SheafHomInjective.vanishesOn_homology_X₁_of_shortExact`: the three ways in which vanishing
  passes through the long exact sequence.
* `DCAG.SheafHomInjective.isZero_homology_cx_free`: `𝓔xt^{q+1}(A, G) = 0` for a finite free `A`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.SheafOfModules.InternalHom DCAG.PresheafOfModules.InternalHom

universe u

namespace DCAG.SheafHomInjective

variable {X : Type u} [TopologicalSpace X]
    {O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}

/-- A sheaf of modules vanishes on an open subset `W` if all its sections over the opens contained
in `W` are zero. -/
def VanishesOn (E : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O)) (W : Opens X) :
    Prop :=
  ∀ V : Opens X, V ≤ W → ∀ s : E.val.obj (op V), s = 0

/-- A module vanishing on `W` vanishes on every open subset `W' ≤ W`. -/
theorem VanishesOn.mono {E : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O)}
    {W W' : Opens X} (h : VanishesOn E W) (hW : W' ≤ W) : VanishesOn E W' :=
  fun V hV ↦ h V (hV.trans hW)

/-- If `E` vanishes on `W`, then its restriction `E.over W` is a zero object. -/
theorem isZero_over_of_vanishesOn
    {E : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O)} {W : Opens X}
    (h : VanishesOn E W) : IsZero (E.over W) := by
  rw [IsZero.iff_id_eq_zero]
  ext V s
  exact h V.unop.left (leOfHom V.unop.hom) s

/-- If the restriction `E.over W` is a zero object, then `E` vanishes on `W`. -/
theorem vanishesOn_of_isZero_over
    {E : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O)} {W : Opens X}
    (h : IsZero (E.over W)) : VanishesOn E W := by
  intro V hV s
  exact congrArg (fun f ↦ f.val.app (op (Over.mk (homOfLE hV))) s) (h.eq_of_src (𝟙 _) 0)

/-- `E` vanishes on `W` if and only if `E.over V` is a zero object for every open `V ≤ W`. -/
theorem vanishesOn_iff_forall_isZero_over
    {E : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O)} {W : Opens X} :
    VanishesOn E W ↔ ∀ V : Opens X, V ≤ W → IsZero (E.over V) :=
  ⟨fun h _ hV ↦ isZero_over_of_vanishesOn (h.mono hV),
    fun h ↦ vanishesOn_of_isZero_over (h W le_rfl)⟩

/-- In an exact sequence the middle term vanishes on `W` if the outer terms do. -/
theorem vanishesOn_X₂
    {T : ShortComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O))}
    (hT : T.Exact) {W : Opens X} (h₁ : VanishesOn T.X₁ W) (h₃ : VanishesOn T.X₃ W) :
    VanishesOn T.X₂ W := by
  rw [vanishesOn_iff_forall_isZero_over] at h₁ h₃ ⊢
  intro V hV
  have := SheafOfModules.overFunctor_preservesHomology.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf O) V
  exact (hT.map
      (SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O) V)).isZero_X₂
    ((h₁ V hV).eq_of_src _ _) ((h₃ V hV).eq_of_tgt _ _)

/-- A subobject of a module vanishing on `W` vanishes on `W`. -/
theorem vanishesOn_of_mono
    {E E' : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O)} (f : E ⟶ E') [Mono f]
    {W : Opens X} (h : VanishesOn E' W) : VanishesOn E W := by
  rw [vanishesOn_iff_forall_isZero_over] at h ⊢
  intro V hV
  exact IsZero.of_mono ((SheafOfModules.overFunctor.{u} _ V).map f) (h V hV)

/-- A quotient of a module vanishing on `W` vanishes on `W`. -/
theorem vanishesOn_of_epi
    {E E' : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O)} (f : E ⟶ E') [Epi f]
    {W : Opens X} (h : VanishesOn E W) : VanishesOn E' W := by
  rw [vanishesOn_iff_forall_isZero_over] at h ⊢
  intro V hV
  exact IsZero.of_epi ((SheafOfModules.overFunctor.{u} _ V).map f) (h V hV)

/-- The cohomology of a complex vanishes on `W` where the term of the same degree does. -/
theorem vanishesOn_homology
    (K : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O)) ℕ) (q : ℕ)
    {W : Opens X} (h : VanishesOn (K.X q) W) : VanishesOn (K.homology q) W :=
  vanishesOn_of_epi (K.homologyπ q) (vanishesOn_of_mono (K.iCycles q) h)

/-- The internal Hom out of a module vanishing on `W` vanishes on `W`. -/
theorem vanishesOn_internalHom
    {A : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O)} {W : Opens X}
    (h : VanishesOn A W) (I : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    VanishesOn ((SH O A).obj I) W := by
  intro V hV α
  apply PresheafOfModules.hom_ext
  intro Z
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  have hs : s = 0 := h Z.unop.left ((leOfHom Z.unop.hom).trans hV) s
  rw [hs, map_zero, map_zero]

/-- If `A` vanishes on `W`, so does `𝓔xt^q(A, G)`. -/
theorem vanishesOn_homology_cx_of_vanishesOn
    {A : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O)} {W : Opens X}
    (h : VanishesOn A W)
    (K : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O)) ℕ)
    (q : ℕ) : VanishesOn ((cx O A K).homology q) W :=
  vanishesOn_homology _ q (vanishesOn_internalHom h (K.X q))

/-! ### The long exact sequence of sheaf Ext's -/

section LongExact

variable {S : ShortComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O))}
  (hS : S.ShortExact)
  (K : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O)) ℕ)
  [∀ n, Injective (K.X n)] {W : Opens X}
include hS

/-- For a short exact sequence `0 ⟶ A' ⟶ A ⟶ A'' ⟶ 0`, `𝓔xt^q(A, G)` vanishes on `W` if `𝓔xt^q(A'',
G)` and `𝓔xt^q(A', G)` do. -/
theorem vanishesOn_homology_X₂_of_shortExact (q : ℕ)
    (h₃ : VanishesOn ((cx O S.X₃ K).homology q) W) (h₁ : VanishesOn ((cx O S.X₁ K).homology q) W) :
    VanishesOn ((cx O S.X₂ K).homology q) W :=
  vanishesOn_X₂ ((cx_shortExact hS K).homology_exact₂ q) h₃ h₁

/-- For a short exact sequence `0 ⟶ A' ⟶ A ⟶ A'' ⟶ 0`, `𝓔xt^{q+1}(A'', G)` vanishes on `W` if
`𝓔xt^q(A', G)` and `𝓔xt^{q+1}(A, G)` do. -/
theorem vanishesOn_homology_X₃_succ_of_shortExact (q : ℕ)
    (h₁ : VanishesOn ((cx O S.X₁ K).homology q) W)
    (h₂ : VanishesOn ((cx O S.X₂ K).homology (q + 1)) W) :
    VanishesOn ((cx O S.X₃ K).homology (q + 1)) W :=
  vanishesOn_X₂ ((cx_shortExact hS K).homology_exact₁ q (q + 1) (by simp)) h₁ h₂

/-- For a short exact sequence `0 ⟶ A' ⟶ A ⟶ A'' ⟶ 0`, `𝓔xt^q(A', G)` vanishes on `W` if `𝓔xt^q(A,
G)` and `𝓔xt^{q+1}(A'', G)` do. -/
theorem vanishesOn_homology_X₁_of_shortExact (q : ℕ)
    (h₂ : VanishesOn ((cx O S.X₂ K).homology q) W)
    (h₃ : VanishesOn ((cx O S.X₃ K).homology (q + 1)) W) :
    VanishesOn ((cx O S.X₁ K).homology q) W :=
  vanishesOn_X₂ ((cx_shortExact hS K).homology_exact₃ q (q + 1) (by simp)) h₂ h₃

end LongExact

/-- `𝓔xt^{q+1}(A, G) = 0` for a finite free module `A`. -/
theorem isZero_homology_cx_free (I : Type u) [Finite I]
    {G : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O)} (R : InjectiveResolution G)
    (q : ℕ) : IsZero ((cx O (SheafOfModules.free I) R.cocomplex).homology (q + 1)) :=
  ((cx O (SheafOfModules.free I) R.cocomplex).exactAt_iff_isZero_homology _).1
    (exactAt_cx_free I R q)

/-- A zero module vanishes on every open subset. -/
theorem vanishesOn_of_isZero {E : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O)}
    (h : IsZero E) (W : Opens X) : VanishesOn E W :=
  vanishesOn_of_isZero_over (Functor.map_isZero (SheafOfModules.overFunctor.{u} _ W) h)

end DCAG.SheafHomInjective

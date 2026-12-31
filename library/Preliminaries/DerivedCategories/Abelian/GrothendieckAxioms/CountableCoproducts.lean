/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Abelian/GrothendieckAxioms/CountableCoproducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Logic.Equiv.List
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Countable direct sums and sequential colimits

Let `A` be an abelian category with exact colimits over `ℕ`, and let `A₀ ⟶ A₁ ⟶ ⋯` be a sequence in
`A` with maps `fₙ`. Then `A` has countable direct sums, and there is a short exact sequence
`0 ⟶ ∐ₙ Aₙ ⟶ ∐ₙ Aₙ ⟶ colim Aₙ ⟶ 0`, whose first map is `1 - f`.

## Main definitions

* `CategoryTheory.Limits.oneSubShift`: the map `1 - f : ∐ₙ Aₙ ⟶ ∐ₙ Aₙ`.
* `CategoryTheory.Limits.sigmaToColimit`: the map `π : ∐ₙ Aₙ ⟶ colim Aₙ`.

## Main results

* `CategoryTheory.Limits.hasCountableCoproducts_of_hasColimitsOfShape_nat`,
  `CategoryTheory.Limits.countableAB4_of_hasExactColimitsOfShape_nat`: countable direct sums exist
  and are exact.
* `CategoryTheory.Limits.shortExact_oneSubShift_sigmaToColimit`: the short exact sequence.
* `CategoryTheory.Limits.oneSubShift_comp_sigmaComparison`: an additive functor maps `1 - f` to
  `1 - f`.

## References

* [Stacks Project, Tag 093W](https://stacks.math.columbia.edu/tag/093W)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

variable {A : Type*} [Category* A]

/-! ### The maps `π` and `1 - f` -/

/-- The map `π : ∐ₙ Aₙ ⟶ colim Aₙ` given by the maps `Aₙ ⟶ colim Aₙ`. -/
noncomputable def sigmaToColimit (F : ℕ ⥤ A) [HasCoproduct F.obj] [HasColimit F] :
    (∐ F.obj) ⟶ colimit F :=
  Sigma.desc fun n ↦ colimit.ι F n

/-- The restriction of `π` to the summand `Aₙ` is the map `Aₙ ⟶ colim Aₙ`. -/
@[reassoc (attr := simp)]
theorem ι_sigmaToColimit (F : ℕ ⥤ A) [HasCoproduct F.obj] [HasColimit F] (n : ℕ) :
    Sigma.ι F.obj n ≫ sigmaToColimit F = colimit.ι F n :=
  Sigma.ι_comp_desc _ _

/-- The map `π : ∐ₙ Aₙ ⟶ colim Aₙ` is an epimorphism. -/
theorem epi_sigmaToColimit (F : ℕ ⥤ A) [HasCoproduct F.obj] [HasColimit F] :
    Epi (sigmaToColimit F) :=
  ⟨fun g h e ↦ colimit.hom_ext fun n ↦ by simpa using Sigma.ι F.obj n ≫= e⟩

section Preadditive

variable [Preadditive A]

/-- The map `1 - f : ∐ₙ Aₙ ⟶ ∐ₙ Aₙ` of a sequence with maps `fₙ : Aₙ ⟶ Aₙ₊₁`. Its restriction to the
summand `Aₙ` is `σₙ - fₙ ≫ σₙ₊₁`, where `σₙ` is the inclusion of `Aₙ`. -/
noncomputable def oneSubShift (F : ℕ ⥤ A) [HasCoproduct F.obj] :
    (∐ F.obj) ⟶ (∐ F.obj) :=
  Sigma.desc fun n ↦ Sigma.ι F.obj n - F.map (homOfLE (Nat.le_succ n)) ≫ Sigma.ι F.obj (n + 1)

/-- The restriction of `1 - f` to the summand `Aₙ`. -/
@[reassoc (attr := simp)]
theorem ι_oneSubShift (F : ℕ ⥤ A) [HasCoproduct F.obj] (n : ℕ) :
    Sigma.ι F.obj n ≫ oneSubShift F =
      Sigma.ι F.obj n - F.map (homOfLE (Nat.le_succ n)) ≫ Sigma.ι F.obj (n + 1) :=
  Sigma.ι_comp_desc _ _

/-- The composite of `1 - f` and `π` is zero. -/
theorem comp_oneSubShift_sigmaToColimit (F : ℕ ⥤ A) [HasCoproduct F.obj] [HasColimit F] :
    oneSubShift F ≫ sigmaToColimit F = 0 :=
  Sigma.hom_ext _ _ fun n ↦ by simp

/-- An additive functor `G` maps `1 - f` to the map `1 - G(f)`, up to the comparison
`∐ₙ G(Aₙ) ⟶ G(∐ₙ Aₙ)`. -/
@[reassoc]
theorem oneSubShift_comp_sigmaComparison {B : Type*} [Category* B] [Preadditive B] (G : A ⥤ B)
    [G.Additive] (F : ℕ ⥤ A) [HasCoproduct F.obj] [HasCoproduct (F ⋙ G).obj]
    [HasCoproduct fun n ↦ G.obj (F.obj n)] :
    oneSubShift (F ⋙ G) ≫ sigmaComparison G F.obj =
      sigmaComparison G F.obj ≫ G.map (oneSubShift F) := by
  refine Sigma.hom_ext _ _ fun n ↦ (Sigma.ι_comp_desc_assoc _ _ _).trans (Eq.trans ?_
    (ι_comp_sigmaComparison_assoc G F.obj n _).symm)
  rw [Preadditive.sub_comp, ← G.map_comp, ι_oneSubShift, G.map_sub, G.map_comp]
  exact congrArg₂ (· - ·) (ι_comp_sigmaComparison G F.obj n)
    ((Category.assoc _ _ _).trans (congrArg _ (ι_comp_sigmaComparison G F.obj (n + 1))))

end Preadditive

variable [Abelian A]

/-- If an abelian category has colimits over `ℕ`, then it has countable direct sums. -/
@[stacks 093W]
theorem hasCountableCoproducts_of_hasColimitsOfShape_nat [HasColimitsOfShape ℕ A] :
    HasCountableCoproducts A where
  out J _ :=
    have : HasColimitsOfShape (Finset (Discrete J)) A := Functor.Final.hasColimitsOfShape_of_final
      (IsFiltered.sequentialFunctor (Finset (Discrete J)))
    ⟨fun F ↦ HasColimit.mk (CoproductsFromFiniteFiltered.liftToFinsetColimitCocone F)⟩

/-- If colimits over `ℕ` are exact in an abelian category, then countable direct sums are exact. -/
theorem countableAB4_of_hasExactColimitsOfShape_nat [HasColimitsOfShape ℕ A]
    [HasExactColimitsOfShape ℕ A] [HasCountableCoproducts A] : CountableAB4 A :=
  have : HasFiniteBiproducts A := .of_hasFiniteProducts
  .of_countableAB5 A

/-- In a Grothendieck abelian category countable direct sums are exact. -/
theorem countableAB4_of_isGrothendieckAbelian.{w, v, u} (A : Type u) [Category.{v} A] [Abelian A]
    [IsGrothendieckAbelian.{w} A] : CountableAB4 A :=
  have := hasColimitsOfSizeShrink.{0, 0, w, w} A
  have : HasExactColimitsOfShape ℕ A :=
    .of_domain_equivalence A (ULiftHomULiftCategory.equiv.{w, w} ℕ).symm
  countableAB4_of_hasExactColimitsOfShape_nat

/-! ### The short exact sequence -/

section Mono

variable (F : ℕ ⥤ A) [HasCoproduct F.obj]

/-- The map `∐ⱼ Aⱼ ⟶ ∐ₖ Aₖ` whose restriction to `Aⱼ` is the sum of the maps `Aⱼ ⟶ Aₖ` for
`j ≤ k < n`. -/
private noncomputable def partialSum (n : ℕ) : (∐ F.obj) ⟶ (∐ F.obj) :=
  Sigma.desc fun j ↦ ∑ k ∈ Finset.range n,
    if h : j ≤ k then F.map (homOfLE h) ≫ Sigma.ι F.obj k else 0

/-- On the summands `Aᵢ` with `i < n`, the map `partialSum F n` is a left inverse of `1 - f`. -/
private lemma ι_oneSubShift_partialSum {n i : ℕ} (hi : i < n) :
    Sigma.ι F.obj i ≫ oneSubShift F ≫ partialSum F n = Sigma.ι F.obj i := by
  rw [ι_oneSubShift_assoc, Preadditive.sub_comp, Category.assoc, partialSum, Sigma.ι_comp_desc,
    Sigma.ι_comp_desc, Preadditive.comp_sum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi)]
  · simp [show ¬ i + 1 ≤ i by lia]
  · intro k _ hk
    by_cases h : i ≤ k
    · have h' : i + 1 ≤ k := by lia
      rw [dite_eq_left h, dite_eq_left h', ← Category.assoc, ← F.map_comp]
      exact sub_self _
    · rw [dite_eq_right h, dite_eq_right (by lia), comp_zero, sub_zero]

/-- The map from the direct sum of finitely many `Aᵢ` to `∐ₙ Aₙ` is a monomorphism, also after
composition with `1 - f`. -/
private lemma mono_sigmaDesc_oneSubShift (s : Finset (Discrete ℕ)) :
    Mono (Sigma.desc (fun i : s ↦ Sigma.ι F.obj i.1.as) ≫ oneSubShift F) := by
  classical
  let r : (∐ F.obj) ⟶ ∐ fun i : s ↦ F.obj i.1.as := Sigma.desc fun n ↦
    if hn : ⟨n⟩ ∈ s then Sigma.ι (fun i : s ↦ F.obj i.1.as) ⟨⟨n⟩, hn⟩ else 0
  let n := s.sup Discrete.as + 1
  have h : (Sigma.desc (fun i : s ↦ Sigma.ι F.obj i.1.as) ≫ oneSubShift F) ≫
      partialSum F n ≫ r = 𝟙 _ := by
    refine Sigma.hom_ext _ _ fun i ↦ ?_
    have hi : i.1.as < n := Nat.lt_succ_of_le (Finset.le_sup (f := Discrete.as) i.2)
    rw [Category.assoc, Sigma.ι_comp_desc_assoc,
      ← Category.assoc (oneSubShift F), ← Category.assoc, ι_oneSubShift_partialSum F hi]
    simp [r]
  exact (SplitMono.mk _ h).mono

end Mono

open CoproductsFromFiniteFiltered in
/-- If colimits over `ℕ` are exact, then `1 - f` is a monomorphism. -/
theorem mono_oneSubShift [HasColimitsOfShape ℕ A] [HasExactColimitsOfShape ℕ A]
    (F : ℕ ⥤ A) [HasCoproduct F.obj] : Mono (oneSubShift F) := by
  let e := IsFiltered.sequentialFunctor (Finset (Discrete ℕ))
  have : HasColimitsOfShape (Finset (Discrete ℕ)) A :=
    Functor.Final.hasColimitsOfShape_of_final e
  have : HasExactColimitsOfShape (Finset (Discrete ℕ)) A := hasExactColimitsOfShape_of_final A e
  have : IsConnected (Finset (Discrete ℕ)) := IsFiltered.isConnected _
  let φ : liftToFinsetObj (Discrete.functor F.obj) ⟶ (Functor.const _).obj (∐ F.obj) :=
    (finiteSubcoproductsCocone F.obj).ι ≫ (Functor.const _).map (oneSubShift F)
  have (s : Finset (Discrete ℕ)) : Mono (φ.app s) := mono_sigmaDesc_oneSubShift F s
  have : Mono φ := NatTrans.mono_of_mono_app φ
  exact colim.map_mono' φ (isColimitFiniteSubproductsCocone F.obj)
    (isColimitConstCocone (Finset (Discrete ℕ)) (∐ F.obj)) _ fun s ↦ (Category.comp_id _).symm

/-- The sequence `∐ₙ Aₙ ⟶ ∐ₙ Aₙ ⟶ colim Aₙ` with the maps `1 - f` and `π` is exact. -/
theorem exact_oneSubShift_sigmaToColimit (F : ℕ ⥤ A) [HasCoproduct F.obj] [HasColimit F] :
    (ShortComplex.mk (oneSubShift F) (sigmaToColimit F)
      (comp_oneSubShift_sigmaToColimit F)).Exact := by
  have h {Z : A} (g : (∐ F.obj) ⟶ Z) (hg : oneSubShift F ≫ g = 0) (n : ℕ) :
      F.map (homOfLE (Nat.le_succ n)) ≫ Sigma.ι F.obj (n + 1) ≫ g = Sigma.ι F.obj n ≫ g := by
    have := Sigma.ι F.obj n ≫= hg
    rw [ι_oneSubShift_assoc, Preadditive.sub_comp, Category.assoc, comp_zero] at this
    exact (sub_eq_zero.1 this).symm
  have := epi_sigmaToColimit F
  exact ShortComplex.exact_of_g_is_cokernel _ (CokernelCofork.IsColimit.ofπ' _ _ fun g hg ↦
    ⟨colimit.desc F ⟨_, NatTrans.ofSequence (fun n ↦ Sigma.ι F.obj n ≫ g) fun n ↦
      (h g hg n).trans (Category.comp_id _).symm⟩, Sigma.hom_ext _ _ fun n ↦ by simp⟩)

/-- Let `A` be an abelian category with exact colimits over `ℕ`. For a sequence `A₀ ⟶ A₁ ⟶ ⋯` with
maps `fₙ` the sequence `0 ⟶ ∐ₙ Aₙ ⟶ ∐ₙ Aₙ ⟶ colim Aₙ ⟶ 0` with the maps `1 - f` and `π` is short
exact. -/
@[stacks 093W]
theorem shortExact_oneSubShift_sigmaToColimit
    [HasColimitsOfShape ℕ A] [HasExactColimitsOfShape ℕ A] (F : ℕ ⥤ A) [HasCoproduct F.obj] :
    (ShortComplex.mk (oneSubShift F) (sigmaToColimit F)
      (comp_oneSubShift_sigmaToColimit F)).ShortExact :=
  have := mono_oneSubShift F
  have := epi_sigmaToColimit F
  ⟨exact_oneSubShift_sigmaToColimit F⟩

end CategoryTheory.Limits

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/StrictlyPerfectHomQuasiIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; docstrings; shorter proofs.
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexTerms
public import Preliminaries.CohomologyOnSites.InternalHom.TermwiseSplitShortExact
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.InternalHomUnitSource
public import Preliminaries.DerivedCategories.LowestTerm
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexHomotopy
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso

/-!
# Quasi-isomorphisms and the internal Hom complex out of a strictly perfect complex

Let `(C, O)` be a ringed site, `E` a bounded complex whose terms are direct summands of finite free
`O`-modules, and `f : F ⟶ G` a quasi-isomorphism. Then `SheafHom(E, F) ⟶ SheafHom(E, G)` is a
quasi-isomorphism. The case `E = O[-k]` is `homMap_quasiIso_of_unit`; retracts and complexes that
split in every degree give the rest.

## Main definitions

* `AlgebraicGeometry.RingedSite.unitPower`: the module `O^r`.
* `AlgebraicGeometry.RingedSite.IsFiniteFreeSummand`: a direct summand of `O^r`.

## Main results

* `AlgebraicGeometry.RingedSite.homMap_quasiIso_of_isFiniteFreeSummand`

## Implementation notes

The predicate `IsFiniteFreeSummand` needs no sheafification, in contrast to
`IsDirectSummandOfFiniteFree`, because `O^r` is an iterated direct sum.

## References

* [Stacks Project, Tag 08JH](https://stacks.math.columbia.edu/tag/08JH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex CochainComplex.HomComplex
    ZeroObject
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})
  {F G : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}

/-- The functor `E ↦ (SheafHom(E, F) ⟶ SheafHom(E, G))` for a fixed morphism `f : F ⟶ G`. -/
def homArrowFunctor (f : F ⟶ G) :
    (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)ᵒᵖ ⥤
      Arrow
        (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) where
  obj E := Arrow.mk (homMap X (𝟙 E.unop) f)
  map g := Arrow.homMk (homMap X g.unop (𝟙 F)) (homMap X g.unop (𝟙 G)) (by
    dsimp
    rw [homMap_comp, homMap_comp, Category.id_comp, Category.comp_id, Category.id_comp,
      Category.comp_id])
  map_id E := by
    apply Arrow.hom_ext <;> exact homMap_id X _ _
  map_comp g h := by
    apply Arrow.hom_ext <;>
      simp only [Arrow.homMk_left, Arrow.homMk_right, Arrow.comp_left, Arrow.comp_right,
        homMap_comp, Category.comp_id, unop_comp]

/-- If `SheafHom(E', F) ⟶ SheafHom(E', G)` is a quasi-isomorphism, then so is the morphism for a
retract `E` of `E'`. -/
theorem homMap_quasiIso_of_retract
    {E E' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (ρ : Retract E E') (f : F ⟶ G) (hf : QuasiIso (homMap X (𝟙 E') f)) :
    QuasiIso (homMap X (𝟙 E) f) :=
  quasiIso_of_retractArrow (ρ.op.map (homArrowFunctor X f))

/-- A complex with zero terms is zero. -/
theorem complex_isZero_of_terms {A : Type*} [Category A] [HasZeroMorphisms A]
    (K : CochainComplex A ℤ) (hK : ∀ i, IsZero (K.X i)) : IsZero K :=
  (IsZero.iff_id_eq_zero _).2 (by ext i; exact (hK i).eq_of_src _ _)

/-- For `E = 0` the morphism `SheafHom(E, F) ⟶ SheafHom(E, G)` is a quasi-isomorphism. -/
theorem homMap_quasiIso_of_isZero
    {E : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (hE : IsZero E) (f : F ⟶ G) : QuasiIso (homMap X (𝟙 E) f) := by
  have := (sheafHomComplex_isZero_of_isZero X hE F).isIso
    (sheafHomComplex_isZero_of_isZero X hE G) (homMap X (𝟙 E) f)
  infer_instance

/-- Let `E₁ ⟶ E₂ ⟶ E₃` be a short complex that splits in every degree. If the morphism
`SheafHom(Eᵢ, F) ⟶ SheafHom(Eᵢ, G)` is a quasi-isomorphism for `i = 1` and `i = 3`, then also for
`i = 2`. -/
theorem homMap_quasiIso_of_degreewiseSplit
    (S : ShortComplex
      (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ))
    (σ : ∀ p : ℤ, (S.map (HomologicalComplex.eval _ _ p)).Splitting) (f : F ⟶ G)
    [QuasiIso (homMap X (𝟙 S.X₁) f)] [QuasiIso (homMap X (𝟙 S.X₃) f)] :
    QuasiIso (homMap X (𝟙 S.X₂) f) := by
  let φ : internalHomShortComplex X S F ⟶ internalHomShortComplex X S G :=
    { τ₁ := homMap X (𝟙 S.X₃) f
      τ₂ := homMap X (𝟙 S.X₂) f
      τ₃ := homMap X (𝟙 S.X₁) f
      comm₁₂ := by dsimp [internalHomShortComplex]; simp [homMap_comp]
      comm₂₃ := by dsimp [internalHomShortComplex]; simp [homMap_comp] }
  have h1 : QuasiIso φ.τ₁ := ‹QuasiIso (homMap X (𝟙 S.X₃) f)›
  have h3 : QuasiIso φ.τ₃ := ‹QuasiIso (homMap X (𝟙 S.X₁) f)›
  exact DCAG.TotalComplexQuasiIso.quasiIso_τ₂ φ
    (internalHomShortComplex_shortExact X S F σ)
    (internalHomShortComplex_shortExact X S G σ)

/-! ### Finite free modules in one degree -/

/-- Sheaves of modules have finite direct sums. -/
local instance hasFiniteBiproducts_sheafOfModules :
    HasFiniteBiproducts (SheafOfModules.{u} (ringSheaf X.O)) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- The module `O^r`, as an iterated direct sum. -/
def unitPower : ℕ → SheafOfModules.{u} (ringSheaf X.O)
  | 0 => 0
  | r + 1 => unitPower r ⊞ SheafOfModules.unit (ringSheaf X.O)

/-- `O^0 = 0`. -/
@[simp] lemma unitPower_zero : unitPower X 0 = 0 := rfl

/-- `O^{r+1} = O^r ⊕ O`. -/
@[simp] lemma unitPower_succ (r : ℕ) :
    unitPower X (r + 1) =
      (unitPower X r ⊞ SheafOfModules.unit (ringSheaf X.O)) := rfl

/-- The split short complex `O^r ⟶ O^{r+1} ⟶ O`. -/
def unitPowerShortComplex (r : ℕ) :
    ShortComplex (SheafOfModules.{u} (ringSheaf X.O)) :=
  ShortComplex.mk (biprod.inl : unitPower X r ⟶
      unitPower X r ⊞ SheafOfModules.unit (ringSheaf X.O))
    biprod.snd (by simp)

/-- The module `M` is a direct summand of `O^r` for some `r`. If sheafification exists, then this
follows from `IsDirectSummandOfFiniteFree` (`IsDirectSummandOfFiniteFree.isFiniteFreeSummand`). -/
def IsFiniteFreeSummand (M : SheafOfModules.{u} (ringSheaf X.O)) :
    Prop :=
  ∃ r : ℕ, Nonempty (Retract M (unitPower X r))

/-- The case `E = O^r[-k]`. -/
theorem homMap_single_quasiIso_of_unitPower (f : F ⟶ G) [QuasiIso f] (k : ℤ) (r : ℕ) :
    QuasiIso (homMap X
      (𝟙 ((HomologicalComplex.single
        (SheafOfModules.{u} (ringSheaf X.O)) (ComplexShape.up ℤ) k).obj
          (unitPower X r))) f) := by
  let Sg := HomologicalComplex.single
    (SheafOfModules.{u} (ringSheaf X.O)) (ComplexShape.up ℤ) k
  have hone : QuasiIso (homMap X (𝟙 (Sg.obj (SheafOfModules.unit (ringSheaf X.O)))) f) :=
    homMap_quasiIso_of_unit X f k (HomologicalComplex.singleObjXSelf _ k _)
      (HomologicalComplex.single_obj_d (V := SheafOfModules.{u} (ringSheaf X.O))
        (c := ComplexShape.up ℤ) k _ k (k + 1))
      fun p hp ↦ HomologicalComplex.isZero_single_obj_X _ _ _ p hp
  induction r with
  | zero =>
    rw [unitPower_zero]
    exact homMap_quasiIso_of_isZero X (Sg.map_isZero (isZero_zero _)) f
  | succ r ih =>
    rw [unitPower_succ]
    let T := (unitPowerShortComplex X r).map Sg
    have hT (p : ℤ) : (T.map (HomologicalComplex.eval _ _ p)).Splitting :=
      ((ShortComplex.Splitting.ofHasBinaryBiproduct (unitPower X r)
        (SheafOfModules.unit (ringSheaf X.O))).map Sg).map _
    have h1 : QuasiIso (homMap X (𝟙 T.X₁) f) := ih
    have h3 : QuasiIso (homMap X (𝟙 T.X₃) f) := hone
    exact homMap_quasiIso_of_degreewiseSplit X T hT f

/-- The case of a direct summand of `O^r` in one degree. -/
theorem homMap_single_quasiIso_of_isFiniteFreeSummand (f : F ⟶ G) (hf : QuasiIso f)
    (k : ℤ)
    {A : SheafOfModules.{u} (ringSheaf X.O)}
    (hA : IsFiniteFreeSummand X A) :
    QuasiIso (homMap X
      (𝟙 ((HomologicalComplex.single
        (SheafOfModules.{u} (ringSheaf X.O)) (ComplexShape.up ℤ) k).obj
          A)) f) := by
  obtain ⟨r, ⟨ρ⟩⟩ := hA
  exact homMap_quasiIso_of_retract X
    (ρ.map (HomologicalComplex.single
      (SheafOfModules.{u} (ringSheaf X.O)) (ComplexShape.up ℤ) k)) f
    (homMap_single_quasiIso_of_unitPower X f k r)

/-- A module that is isomorphic to a direct summand of `O^r` is one. -/
theorem IsFiniteFreeSummand.of_iso
    {M N : SheafOfModules.{u} (ringSheaf X.O)} (e : M ≅ N)
    (hN : IsFiniteFreeSummand X N) : IsFiniteFreeSummand X M := by
  obtain ⟨r, ⟨ρ⟩⟩ := hN
  exact ⟨r, ⟨(Retract.ofIso e).trans ρ⟩⟩

/-- A zero module is a direct summand of `O^r`. -/
theorem IsFiniteFreeSummand.of_isZero
    {M : SheafOfModules.{u} (ringSheaf X.O)} (hM : IsZero M) :
    IsFiniteFreeSummand X M :=
  ⟨0, ⟨⟨0, 0, hM.eq_of_src _ _⟩⟩⟩

/-! ### Bounded complexes -/

/-- The case of a complex `E` with terms in the degrees `a, …, a + r - 1` that are direct summands
of finite free modules. -/
theorem homMap_quasiIso_of_bounded (f : F ⟶ G) [QuasiIso f] (r : ℕ) (a : ℤ)
    (E : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (hlo : ∀ i, i < a → IsZero (E.X i)) (hhi : ∀ i, a + r ≤ i → IsZero (E.X i))
    (hterm : ∀ i, IsFiniteFreeSummand X (E.X i)) :
    QuasiIso (homMap X (𝟙 E) f) := by
  induction r generalizing a E with
  | zero =>
    exact homMap_quasiIso_of_isZero X (complex_isZero_of_terms E fun i ↦
      (lt_or_ge i a).elim (hlo i) fun hi ↦ hhi i (by simpa using hi)) f
  | succ r ih =>
    have ha : IsZero (E.X (a - 1)) := hlo (a - 1) (by lia)
    let p := bottomProjection E a ha
    have hz : IsZero ((kernel p).X a) := isZero_kernel_bottomProjection_X_self E a ha
    have e (i : ℤ) (hi : i ≠ a) : (kernel p).X i ≅ E.X i :=
      have := isIso_kernel_ι_bottomProjection_f E a ha i hi
      asIso ((kernel.ι p).f i)
    have : QuasiIso (homMap X (𝟙 (kernel p)) f) := by
      refine ih (a + 1) _ (fun i hi ↦ ?_) (fun i hi ↦ (hhi i (by push_cast; lia)).of_iso
        (e i (by lia))) fun i ↦ ?_
      · obtain rfl | h := eq_or_ne i a
        exacts [hz, (hlo i (by lia)).of_iso (e i h)]
      · obtain rfl | h := eq_or_ne i a
        exacts [.of_isZero X hz, .of_iso X (e i h) (hterm i)]
    have := homMap_single_quasiIso_of_isFiniteFreeSummand X f inferInstance a (hterm a)
    refine homMap_quasiIso_of_degreewiseSplit X (.mk (kernel.ι p) p (kernel.condition p))
      (fun i ↦ ?_) f
    by_cases hi : i = a
    · subst i
      exact .ofIsZeroOfIsIso _ hz (isIso_bottomProjection_f_self E a ha)
    · exact .ofIsIsoOfIsZero _ (isIso_kernel_ι_bottomProjection_f E a ha i hi)
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) a (E.X a) i hi)

/-- Let `E` be a bounded complex whose terms are direct summands of finite free modules, and let
`F ⟶ G` be a quasi-isomorphism. Then `SheafHom(E, F) ⟶ SheafHom(E, G)` is a quasi-isomorphism. -/
theorem homMap_quasiIso_of_isFiniteFreeSummand (f : F ⟶ G) [QuasiIso f]
    (E : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (hbdd : {i : ℤ | ¬ IsZero (E.X i)}.Finite)
    (hterm : ∀ i, IsFiniteFreeSummand X (E.X i)) :
    QuasiIso (homMap X (𝟙 E) f) := by
  obtain ⟨a, ha⟩ := hbdd.bddBelow
  obtain ⟨b, hb⟩ := hbdd.bddAbove
  exact homMap_quasiIso_of_bounded X f (b - a + 1).toNat a E
    (fun i hi ↦ of_not_not fun h ↦ hi.not_ge (ha h))
    (fun i hi ↦ of_not_not fun h ↦ by have := hb h; lia) hterm

end AlgebraicGeometry.RingedSite

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedLimit/OlssonLaszloSituation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Preliminaries.SitesAndSheaves.Hypercover.ZeroOver
import Preliminaries.Tags.StacksAttribute

/-!
# The situation of Laszlo and Olsson

Let `(C, O)` be a site with a sheaf of rings.  The unbounded derived category of `O`-modules with
cohomology in a weak Serre subcategory `A` behaves well if the cohomology of the modules in `A` is
bounded on enough objects of the site.

## Main definitions

* `DCAG.Cohomology.CofinalCoveringSystem`: a cofinal system of coverings of an object.
* `DCAG.Cohomology.moduleCohomology`: the cohomology `H^p(U, F)` of a sheaf of modules.
* `DCAG.Cohomology.OlssonLaszloSituation`: the situation of Laszlo and Olsson.

## Main results

* `DCAG.Cohomology.sheafification_eval_mono`: a map of presheaves of `O`-modules that is injective
  on the members of a cofinal system of coverings of `V` is injective on `V` after sheafification.

## References

* [Stacks Project, Tag 0D6R](https://stacks.math.columbia.edu/tag/0D6R)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Cohomology

universe v u wRing wModule

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- A cofinal system of coverings of `V`: a set of coverings such that every covering of `V` has a
refinement in it. -/
structure CofinalCoveringSystem {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (V : C) where
  /-- The families in the system. -/
  cov : Set (PreZeroHypercover.{max u v} V)
  /-- Every family in the system is a covering. -/
  isCover : ∀ 𝒰, cov 𝒰 → 𝒰.sieve₀ ∈ J V
  /-- Every covering is refined by a family in the system. -/
  cofinal : ∀ 𝒰 : PreZeroHypercover.{max u v} V, 𝒰.sieve₀ ∈ J V →
    ∃ 𝒱, cov 𝒱 ∧ Nonempty (𝒱.Hom 𝒰)

/-- If every object of the site has a covering by members of a class `B`, then the coverings of `V`
by members of `B` are cofinal. -/
def CofinalCoveringSystem.ofSet (B : Set C)
    (hB : ∀ U : C, ∃ 𝒰 : PreZeroHypercover.{max u v} U, 𝒰.sieve₀ ∈ J U ∧ ∀ i, B (𝒰.X i)) (V : C) :
    CofinalCoveringSystem J V where
  cov := {𝒰 | 𝒰.sieve₀ ∈ J V ∧ ∀ i, B (𝒰.X i)}
  isCover _ h := h.1
  cofinal 𝒰 h𝒰 := by
    choose F hF using fun i : 𝒰.I₀ ↦ hB (𝒰.X i)
    refine ⟨𝒰.bind F, ⟨?_, fun ij ↦ (hF ij.1).2 ij.2⟩,
      ⟨fun ij ↦ ij.1, fun ij ↦ (F ij.1).f ij.2, fun _ ↦ rfl⟩⟩
    have h : Sieve.generate (Presieve.bindOfArrows 𝒰.X 𝒰.f fun i ↦ (F i).presieve₀) ∈ J V :=
      J.bindOfArrows h𝒰 fun i ↦ by simpa [PreZeroHypercover.presieve₀] using (hF i).1
    simpa [PreZeroHypercover.bind, PreZeroHypercover.sieve₀, Presieve.bindOfArrows_ofArrows] using h

/-- Every covering sieve of `V` contains the members of a covering in a given cofinal system. -/
lemma CofinalCoveringSystem.exists_cov_arrows_mem {V : C} (S : CofinalCoveringSystem J V)
    (R : Sieve V) (hR : R ∈ J V) : ∃ 𝒰, S.cov 𝒰 ∧ ∀ i, R (𝒰.f i) := by
  have h : R.arrows.preZeroHypercover.sieve₀ = R := by
    simp [PreZeroHypercover.sieve₀, Sieve.ofArrows]
  obtain ⟨𝒰, h𝒰, ⟨f⟩⟩ := S.cofinal R.arrows.preZeroHypercover (by rwa [h])
  exact ⟨𝒰, h𝒰, fun i ↦ h ▸ f.sieve₀_le_sieve₀ _ (𝒰.sieve₀_f i)⟩

variable (O : Sheaf J RingCat.{wRing})

/-- The cohomology `H^p(U, F)` of a sheaf of `O`-modules over an object `U` of the site, as a module
over `O(U)`. -/
noncomputable def moduleCohomology {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} (O : Sheaf J RingCat.{wRing})
    [HasSheafify J AddCommGrpCat.{wModule}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{wModule}]
    [EnoughInjectives (SheafOfModules.{wModule} O)] (U : C) (p : ℕ)
    (F : SheafOfModules.{wModule} O) : ModuleCat.{wModule} (O.obj.obj (.op U)) :=
  have : (SheafOfModules.evaluation.{wModule} O (.op U)).Additive := ⟨rfl⟩
  ((SheafOfModules.evaluation O (.op U)).rightDerived p).obj F

/-- A site with a sheaf of rings `O`, a weak Serre subcategory `A` of the `O`-modules and a class
`B` of objects that cover every object, such that every `V ∈ B` has a cofinal system of coverings
and a bound above which the cohomology of the modules in `A` vanishes on the members of these
coverings. -/
@[stacks 0D6R]
structure OlssonLaszloSituation where
  /-- The underlying category of the site. -/
  C : Type u
  /-- The category structure of the site. -/
  [category : Category.{v} C]
  /-- The topology of the site. -/
  J : GrothendieckTopology C
  /-- The sheaf of rings. -/
  O : Sheaf J RingCat.{wRing}
  /-- Existence of sheafification in the universe used for modules. -/
  [hasSheafify : HasSheafify J AddCommGrpCat.{wModule}]
  /-- The morphisms that sheafification inverts are the locally bijective ones. -/
  [wEqualsLocallyBijective : J.WEqualsLocallyBijective AddCommGrpCat.{wModule}]
  /-- The weak Serre subcategory. -/
  A : ObjectProperty (SheafOfModules.{wModule} O)
  /-- `A` is a weak Serre subcategory. -/
  [weakSerre : A.IsWeakSerreClass]
  /-- The category of `O`-modules has enough injectives. -/
  [enoughInjectives : EnoughInjectives (SheafOfModules.{wModule} O)]
  /-- The class of objects. -/
  B : Set C
  /-- Every object of the site has a covering whose members belong to `B`. -/
  basis_cover : ∀ U : C, ∃ 𝒰 : PreZeroHypercover.{max u v} U,
    𝒰.sieve₀ ∈ J U ∧ ∀ i, B (𝒰.X i)
  /-- The bound for an object of `B`. -/
  degreeBound : ∀ V : C, B V → ℤ
  /-- The cofinal system of coverings of an object of `B`. -/
  coverings : ∀ V : C, B V → CofinalCoveringSystem J V
  /-- The cohomology of a module in `A` vanishes above the bound for `V` on the members of the
  chosen coverings of `V`. -/
  vanishing : ∀ (V : C) (hV : B V) (𝒰 : PreZeroHypercover.{max u v} V),
    (coverings V hV).cov 𝒰 → ∀ (i : 𝒰.I₀) (p : ℕ), degreeBound V hV < (p : ℤ) →
      ∀ (F : SheafOfModules.{wModule} O), A F → IsZero (moduleCohomology O (𝒰.X i) p F)

attribute [instance] OlssonLaszloSituation.category OlssonLaszloSituation.hasSheafify
  OlssonLaszloSituation.wEqualsLocallyBijective OlssonLaszloSituation.weakSerre
  OlssonLaszloSituation.enoughInjectives

section Sheafification

variable [HasSheafify J AddCommGrpCat.{wModule}] [J.WEqualsLocallyBijective AddCommGrpCat.{wModule}]
  (V : C) (S : CofinalCoveringSystem J V)
include S

/-- If a presheaf of `O`-modules vanishes on the members of a cofinal system of coverings of `V`,
then its sheafification vanishes on `V`. -/
theorem sheafification_eval_isZero (M : PresheafOfModules.{wModule} O.obj)
    (hM : ∀ 𝒰, S.cov 𝒰 → ∀ i : 𝒰.I₀, IsZero (M.obj (.op (𝒰.X i)))) :
    IsZero (((PresheafOfModules.sheafification (𝟙 O.obj)).obj M).val.obj (.op V)) := by
  let η := CategoryTheory.toSheafify J M.presheaf
  let P' := (presheafToSheaf J AddCommGrpCat.{wModule}).obj M.presheaf
  let P := P'.obj
  have hP : Presieve.IsSheaf J (P ⋙ forget AddCommGrpCat.{wModule}) :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      (Presheaf.isSheaf_comp_of_isSheaf _ _ _ P'.property)
  have key (s : ToType (P.obj (.op V))) : s = 0 := by
    obtain ⟨𝒰, h𝒰, hs⟩ := S.exists_cov_arrows_mem _ (Presheaf.imageSieve_mem J η s)
    refine (hP _ (S.isCover 𝒰 h𝒰)).isSeparatedFor.ext ?_
    rintro U _ ⟨_, a, _, ⟨i⟩, rfl⟩
    obtain ⟨t, ht⟩ := hs i
    have : Subsingleton (ToType (M.presheaf.obj (.op (𝒰.X i)))) :=
      ModuleCat.subsingleton_of_isZero (hM 𝒰 h𝒰 i)
    have hi : P.map (𝒰.f i).op s = 0 := by
      rw [← ht, Subsingleton.elim t 0]
      exact map_zero _
    change P.map (a ≫ 𝒰.f i).op s = P.map (a ≫ 𝒰.f i).op 0
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hi, map_zero, map_zero]
  have : Subsingleton (ToType (P.obj (.op V))) := subsingleton_of_forall_eq 0 key
  exact ModuleCat.isZero_iff_subsingleton.2 this

/-- If a map of presheaves of `O`-modules is injective on the members of a cofinal system of
coverings of `V`, then the map of associated sheaves is injective on `V`. -/
theorem sheafification_eval_mono {M N : PresheafOfModules.{wModule} O.obj} (f : M ⟶ N)
    (hf : ∀ 𝒰, S.cov 𝒰 → ∀ i : 𝒰.I₀, Mono (f.app (.op (𝒰.X i)))) :
    Mono ((SheafOfModules.evaluation O (.op V)).map
      ((PresheafOfModules.sheafification (𝟙 O.obj)).map f)) := by
  let E := PresheafOfModules.sheafification (𝟙 O.obj) ⋙ SheafOfModules.evaluation O (.op V)
  have h : IsZero (E.obj (kernel f)) := by
    refine sheafification_eval_isZero O V S (kernel f) fun 𝒰 h𝒰 i ↦ ?_
    let e := PresheafOfModules.evaluation O.obj (.op (𝒰.X i))
    have : Mono (e.map f) := hf 𝒰 h𝒰 i
    exact (isZero_kernel_of_mono (e.map f)).of_iso (PreservesKernel.iso e f)
  have h' : IsZero (kernel (E.map f)) := h.of_iso (PreservesKernel.iso E f).symm
  exact Abelian.mono_of_kernel_ι_eq_zero _ (h'.eq_of_src _ _)

end Sheafification

end DCAG.Cohomology

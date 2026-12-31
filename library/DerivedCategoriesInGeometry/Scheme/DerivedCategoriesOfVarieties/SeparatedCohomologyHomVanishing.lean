/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/SeparatedCohomologyHomVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.TruncationLevelHomology
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.PropertiesOfSchemes.Regular

/-!
# Morphisms between complexes in separated ranges of degrees

Let `𝒜` be an abelian category, `P` a property of its objects and `d` a natural number with
`Ext^n(F, G) = 0` for `n > d` whenever `F` and `G` satisfy `P`. If `K` and `L` are bounded objects
of `D(𝒜)` with cohomology objects satisfying `P`, `K` in degrees `≥ a + d` and `L` in degrees `< a`,
then `Hom(K, L) = 0`.

## Main results

* `DCAG.SeparatedCohomology.subsingleton_hom_of_isGE_of_isLE`: this statement.

## References

* [Stacks Project, Tag 0FZ3](https://stacks.math.columbia.edu/tag/0FZ3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated DerivedCategory

universe w v u

namespace DCAG.SeparatedCohomology

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- If the outer vertices of a distinguished triangle have no nonzero morphism to `L`, neither has
the middle one. -/
private lemma subsingleton_hom_of_distTriang {T : Triangle (DerivedCategory C)}
    (hT : T ∈ distTriang (DerivedCategory C)) (L : DerivedCategory C)
    (h₁ : Subsingleton (T.obj₁ ⟶ L)) (h₃ : Subsingleton (T.obj₃ ⟶ L)) :
    Subsingleton (T.obj₂ ⟶ L) := by
  refine subsingleton_of_forall_eq 0 fun w ↦ ?_
  obtain ⟨g, rfl⟩ := T.yoneda_exact₂ hT w (h₁.elim _ _)
  rw [h₃.elim g 0, comp_zero]

/-- If `K` has no nonzero morphism to the outer vertices of a distinguished triangle, it has none to
the middle one. -/
private lemma subsingleton_hom_obj₂_of_distTriang {T : Triangle (DerivedCategory C)}
    (hT : T ∈ distTriang (DerivedCategory C)) (K : DerivedCategory C)
    (h₁ : Subsingleton (K ⟶ T.obj₁)) (h₃ : Subsingleton (K ⟶ T.obj₃)) :
    Subsingleton (K ⟶ T.obj₂) := by
  refine subsingleton_of_forall_eq 0 fun w ↦ ?_
  obtain ⟨g, rfl⟩ := T.coyoneda_exact₂ hT w (h₃.elim _ _)
  rw [h₁.elim g 0, zero_comp]

/-- `Hom(F[-i], G[-c]) = 0` if `Ext^{i - c}(F, G) = 0`. -/
private lemma subsingleton_hom_single_single (F G : C) (i c : ℤ)
    (h : Subsingleton (Abelian.zExt F G (i - c))) :
    Subsingleton ((singleFunctor C i).obj F ⟶ (singleFunctor C c).obj G) := by
  have e₁ : ((singleFunctor C i).obj F)⟦i⟧ ≅ (singleFunctor C 0).obj F :=
    ((singleFunctors C).shiftIso i 0 i (by lia)).app F
  have e₂ : ((singleFunctor C c).obj G)⟦i⟧ ≅ (singleFunctor C (c - i)).obj G :=
    ((singleFunctors C).shiftIso i (c - i) c (by lia)).app G
  have e₃ : ((singleFunctor C 0).obj G)⟦i - c⟧ ≅ (singleFunctor C (c - i)).obj G :=
    ((singleFunctors C).shiftIso (i - c) (c - i) 0 (by lia)).app G
  have hsh : Subsingleton (((singleFunctor C i).obj F)⟦i⟧ ⟶ ((singleFunctor C c).obj G)⟦i⟧) :=
    (Equiv.subsingleton_congr (Iso.homCongr e₁ (e₂ ≪≫ e₃.symm))).mpr h
  exact Function.Injective.subsingleton (shiftFunctor (DerivedCategory C) i).map_injective

variable (P : C → Prop) (d : ℕ)

/-- `Ext^n(F, G) = 0` for all `n > d` and all `F` and `G` with the property `P`. -/
private def ExtVanishesAbove : Prop :=
  ∀ F G : C, P F → P G → ∀ n : ℤ, (d : ℤ) < n → Subsingleton (Abelian.zExt F G n)

/-- `Hom(F[-i], τ^{≤ c} L) = 0` for `c + d < i`, if `F` and the cohomology of `L` satisfy `P` and
`L` is bounded below. -/
private lemma subsingleton_hom_single_truncLE (hExt : ExtVanishesAbove P d)
    (F : C) (hF : P F) (i : ℤ) (L : DerivedCategory C) (n₀ : ℤ) [L.IsGE n₀]
    (hL : ∀ j : ℤ, P ((homologyFunctor C j).obj L)) :
    ∀ (N : ℕ) (c : ℤ), c + d < i → c - (N : ℤ) < n₀ →
      Subsingleton ((singleFunctor C i).obj F ⟶ (TStructure.t.truncLE c).obj L) := by
  intro N
  induction N with
  | zero =>
    intro c _ hc
    have hzero : IsZero ((TStructure.t.truncLE c).obj L) :=
      TStructure.t.isZero _ c n₀ (by lia)
    exact ⟨fun u v ↦ hzero.eq_of_tgt u v⟩
  | succ N ih =>
    intro c hci hc
    obtain ⟨b, rfl⟩ : ∃ b : ℤ, c = b + 1 := ⟨c - 1, by ring⟩
    obtain ⟨g, δ, hT⟩ := exists_truncLESucc_triangle L b
    refine subsingleton_hom_obj₂_of_distTriang hT _ ?_ ?_
    · exact ih b (by lia) (by lia)
    · exact subsingleton_hom_single_single F _ i (b + 1)
        (hExt F _ hF (hL (b + 1)) _ (by lia))

/-- `Hom(τ^{≥ b} K, L) = 0` for `b ≥ a + d` and `L` in degrees `< a`, if the cohomology of `K` and
`L` satisfies `P`. -/
private lemma subsingleton_hom_truncGE (hExt : ExtVanishesAbove P d)
    (K : DerivedCategory C) (m : ℤ) [K.IsLE m]
    (hK : ∀ j : ℤ, P ((homologyFunctor C j).obj K))
    (L : DerivedCategory C) (n₀ a : ℤ) [L.IsGE n₀] [L.IsLE (a - 1)]
    (hL : ∀ j : ℤ, P ((homologyFunctor C j).obj L)) :
    ∀ (N : ℕ) (b : ℤ), a + d ≤ b → m < b + (N : ℤ) →
      Subsingleton ((TStructure.t.truncGE b).obj K ⟶ L) := by
  intro N
  induction N with
  | zero =>
    intro b _ hb
    have hzero : IsZero ((TStructure.t.truncGE b).obj K) :=
      TStructure.t.isZero _ m b (by lia)
    exact ⟨fun u v ↦ hzero.eq_of_src u v⟩
  | succ N ih =>
    intro b hab hb
    obtain ⟨f, δ, hT⟩ := exists_truncGESucc_triangle K b
    refine subsingleton_hom_of_distTriang hT _ ?_ ?_
    · have hiso : (TStructure.t.truncLE (a - 1)).obj L ≅ L :=
        asIso ((TStructure.t.truncLEι (a - 1)).app L)
      refine (Equiv.subsingleton_congr (Iso.homCongr (Iso.refl _) hiso)).mp ?_
      exact subsingleton_hom_single_truncLE P d hExt _ (hK b) b L n₀ hL
        ((a - 1 - n₀).toNat + 1) (a - 1) (by lia)
        (by lia)
    · exact ih (b + 1) (by lia) (by lia)

/-- Suppose that `Ext^n(F, G) = 0` for `n > d` whenever `F` and `G` satisfy `P`. Let `K` and `L` be
bounded objects of `D(𝒜)` all of whose cohomology objects satisfy `P`. If `K` is in degrees `≥ a +
d` and `L` in degrees `< a`, then `Hom(K, L) = 0`. -/
theorem subsingleton_hom_of_isGE_of_isLE
    (hExt : ∀ F G : C, P F → P G → ∀ n : ℤ, (d : ℤ) < n → Subsingleton (Abelian.zExt F G n))
    (K L : DerivedCategory C) (a : ℤ)
    (hKb : TStructure.t.bounded K) (hLb : TStructure.t.bounded L)
    (hK : ∀ j : ℤ, P ((homologyFunctor C j).obj K))
    (hL : ∀ j : ℤ, P ((homologyFunctor C j).obj L))
    (hKGE : K.IsGE (a + d)) (hLLE : L.IsLE (a - 1)) :
    Subsingleton (K ⟶ L) := by
  obtain ⟨-, m, hm⟩ := hKb
  obtain ⟨n₀, hn₀⟩ := hLb.1
  have := hm
  have := hn₀
  have := hKGE
  have := hLLE
  have hiso : (TStructure.t.truncGE (a + d)).obj K ≅ K :=
    (asIso ((TStructure.t.truncGEπ (a + d)).app K)).symm
  refine (Equiv.subsingleton_congr (Iso.homCongr hiso (Iso.refl L))).mp ?_
  exact subsingleton_hom_truncGE P d hExt K m hK L n₀ a hL
    ((m - (a + d)).toNat + 1) (a + d) le_rfl
    (by lia)

end DCAG.SeparatedCohomology

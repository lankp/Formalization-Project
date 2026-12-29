/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/FilteredColimits/GlobalCohomologyOnALargeSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SitesAndSheaves.AbelianSheafificationExistence
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Preliminaries.SitesAndSheaves.GlobalSections.ModuleCohomologyComparisonDef
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Preliminaries.Hypercoverings.Sites.CechNerveHomology
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.CategoryTheory.Limits.Presheaf
public import Mathlib.CategoryTheory.Limits.IsConnected
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Mon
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
public import Preliminaries.CohomologyOnSites.FilteredColimits.SmallSiteAbelianInstances
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Preliminaries.SitesAndSheaves.LocallyBijective
public import Preliminaries.SitesAndSheaves.QuasiCompact
public import Preliminaries.SitesAndSheaves.QuasiCompact.ObjectsAndColimits
public import Preliminaries.SitesAndSheaves.QuasiCompact.LocallySurjectiveTransfer
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Preliminaries.CohomologyOnSites.FilteredColimits.ExtTowerVanishing
public import Preliminaries.CohomologyOnSites.FilteredColimits.GlobalCohomologyDimensionShift

/-!
# Filtered colimits of global cohomology on a site that is not small

Stacks 0GN3 says that if a site `C` carries a set `S` of quasi-compact sheaves of sets which
covers the final sheaf and is stable in the four senses (1)-(4) of the source, then
`colim_λ H^p(C, F_λ) ⟶ H^p(C, colim_λ F_λ)` is an isomorphism in every degree `p`, for every
filtered diagram of abelian sheaves. The forms
`isIso_colimit_post_rightDerived_globalSections` and its four-condition specialisation
`isIso_colimit_post_rightDerived_globalSections_of_finite_covers` (Stacks 0GN4) both take
`{C : Type u} [SmallCategory C]`, that is a site whose objects and morphisms live in one
universe. The sites of algebraic geometry do not: the small étale site of an algebraic space,
and the fppf, flat-fppf and lisse-étale sites of an algebraic stack, all have objects in
`Type (u + 1)` and morphisms in `Type u`.

This file removes that restriction. For an arbitrary site `C : Type u₁` with morphisms in
`Type v`, the natural universe for both sheaves of sets and abelian coefficients is the join
`max u₁ v`: that is where the sheafification of `Mathlib.CategoryTheory.Sites.LeftExact` lives and
where `CategoryTheory.Sheaf.IsQuasiCompact` is stated. At that universe every hypothesis and the
conclusion of Stacks 0GN3 read verbatim, and the first main result below is that statement.

## Main results

* `isIso_colimit_post_rightDerived_globalSections_of_isDenseSubsite`: the conclusion travels
  back along the inclusion of a dense subsite.
* `isIso_colimit_post_of_equivalence_comp`, `isIso_colimit_post_of_equivalence_reindex` and
  `isIso_colimit_post_rightDerived_of_equivalences`: the generic transports of the comparison
  map `CategoryTheory.Limits.colimit.post` — along an equivalence of the source category of the
  functor, along an equivalence of the index category of the diagram, and along a pair of
  equivalences conjugating two right derived functors.
* `denseSubsite_globalSectionsIso` and `rightDerivedCompExactIso`: the two natural isomorphisms
  those transports consume.
* `essentiallySmall_join`, `hasSheafify_ab_join`, `enoughInjectives_sheaf_join` and
  `globalSections_additive_join`: the four facts, true of every site at the join universe, that
  make the conclusion of the criterion a well-formed statement. They are installed as local
  instances here.

## Implementation notes

The small model used is `CategoryTheory.AsSmall.{max u₁ v} C`, whose objects and morphisms both
live in `Type (max u₁ v)`, so that it is a `SmallCategory` at that universe. This is the reason
no essential smallness of `C` is assumed: `AsSmall` shrinks nothing, it enlarges the morphisms
until they match the objects, and that is already enough to meet `SmallCategory`. The two
universes of the small model being equal to the join also makes its sheaves of sets and its
abelian coefficients land in `Type (max u₁ v)` and `Ab.{max u₁ v}`, the same universes as on `C`,
so the comparison needs no change of coefficients — only the change of site.

The five hypotheses are transported by replacing local surjectivity with epimorphy
(`CategoryTheory.Sheaf.isLocallySurjective_iff_epi`), which an equivalence preserves and reflects.
Hypothesis (5), quasi-compactness, is restated through `epi_sigmaDesc_iff` as the statement that a
family of maps into a sheaf is jointly epimorphic.

The index category of the diagram is at the join universe `max u₁ v` as well.

## References

* [Stacks Project, Tag 0GN3](https://stacks.math.columbia.edu/tag/0GN3)
* [Stacks Project, Tag 0GN4](https://stacks.math.columbia.edu/tag/0GN4)
* [Stacks Project, Tag 0D07](https://stacks.math.columbia.edu/tag/0D07)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Cohomology.ColimitsOfCohomology

/-! ### Transport of the comparison map along equivalences -/

/-- An exact additive functor may be moved past a right derived functor:
`(F ⋙ G).rightDerived n ≅ F.rightDerived n ⋙ G` when `G` preserves finite limits and finite
colimits. -/
def rightDerivedCompExactIso
    {A D E : Type*} [Category* A] [Category* D] [Category* E]
    [Abelian A] [HasInjectiveResolutions A] [Abelian D] [Abelian E]
    (F : A ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (n : ℕ) :
    (F ⋙ G).rightDerived n ≅ F.rightDerived n ⋙ G := by
  haveI : G.PreservesHomology := inferInstance
  symm
  refine NatIso.ofComponents (fun X => ?_) ?_
  · unfold Functor.rightDerived Functor.rightDerivedToHomotopyCategory
      HomotopyCategory.homologyFunctor
    exact (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
      ((injectiveResolutions A).obj X).as).sc n).mapHomologyIso G |>.symm
  · intro X Y f
    obtain ⟨g, hg⟩ := (HomotopyCategory.quotient A (ComplexShape.up ℕ)).map_surjective
      ((injectiveResolutions A).map f)
    unfold Functor.rightDerived Functor.rightDerivedToHomotopyCategory
    simp only [Functor.comp_map]
    rw [← hg]
    unfold HomotopyCategory.homologyFunctor
    dsimp [Functor.comp_map, Functor.mapHomotopyCategory,
      HomologicalComplex.homologyFunctor]
    exact ShortComplex.mapHomologyIso_inv_naturality
      ((HomologicalComplex.shortComplexFunctor D (ComplexShape.up ℕ) n).map
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map g)) G

/-- The comparison `colimit.post` for a functor precomposed with an equivalence is an
isomorphism as soon as the comparisons for the equivalence and for the functor are. -/
lemma isIso_colimit_post_of_equivalence_comp
    {I : Type*} [Category* I] {A B D : Type*}
    [Category* A] [Category* B] [Category* D]
    (F : I ⥤ A) (e : A ≌ B) (G : B ⥤ D)
    [HasColimitsOfShape I B] [HasColimitsOfShape I D]
    [HasColimit F] [HasColimit (F ⋙ e.functor)]
    [HasColimit ((F ⋙ e.functor) ⋙ G)]
    [IsIso (colimit.post F e.functor)]
    [IsIso (colimit.post (F ⋙ e.functor) G)] :
    IsIso (colimit.post F (e.functor ⋙ G)) := by
  rw [← colimit.post_post F e.functor G]
  infer_instance

/-- Reindexing a diagram along an equivalence of index categories does not change whether the
comparison `colimit.post` is an isomorphism. -/
lemma isIso_colimit_post_of_equivalence_reindex
    {I J : Type*} [Category* I] [Category* J]
    {A D : Type*} [Category* A] [Category* D]
    (e : I ≌ J) (F : J ⥤ A) (G : A ⥤ D)
    [HasColimit F] [HasColimit (e.functor ⋙ F)]
    [HasColimit (F ⋙ G)] [HasColimit ((e.functor ⋙ F) ⋙ G)]
    [IsIso (colimit.post (e.functor ⋙ F) G)] :
    IsIso (colimit.post F G) := by
  have hform : colimit.post F G = inv (colimit.pre (F ⋙ G) e.functor) ≫
      colimit.post (e.functor ⋙ F) G ≫ G.map (colimit.pre F e.functor) := by
    rw [colimit.pre_post, IsIso.inv_hom_id_assoc]
  rw [hform]
  infer_instance

/-- Whether the comparison `colimit.post` for a right derived functor is an isomorphism is
carried along equivalences of the source and the target: if `G' : A' ⥤ D'` and `G : A ⥤ D` are
compared by `α : eA.functor ⋙ G' ≅ G ⋙ eD.functor` across equivalences `eA : A ≌ A'` and
`eD : D ≌ D'`, then the comparison for `G'` at a diagram `F` is an isomorphism as soon as the
comparison for `G` at `F ⋙ eA.inverse` is. -/
lemma isIso_colimit_post_rightDerived_of_equivalences
    {I : Type*} [Category* I] {A A' D D' : Type*}
    [Category* A] [Category* A'] [Category* D] [Category* D']
    [Abelian A] [Abelian A'] [Abelian D] [Abelian D']
    [HasInjectiveResolutions A] [HasInjectiveResolutions A']
    [HasColimitsOfShape I A] [HasColimitsOfShape I A']
    [HasColimitsOfShape I D] [HasColimitsOfShape I D']
    (eA : A ≌ A') (eD : D ≌ D') (G : A ⥤ D) (G' : A' ⥤ D') [G.Additive] [G'.Additive]
    (α : eA.functor ⋙ G' ≅ G ⋙ eD.functor) (p : ℕ) (F : I ⥤ A')
    (hF : IsIso (colimit.post (F ⋙ eA.symm.functor) (G.rightDerived p))) :
    IsIso (colimit.post F (G'.rightDerived p)) := by
  have : eD.functor.Additive := Functor.additive_of_preserves_binary_products _
  have : eA.symm.functor.Additive := Functor.additive_of_preserves_binary_products _
  let β : G' ≅ eA.symm.functor ⋙ G ⋙ eD.functor :=
    (Functor.leftUnitor G').symm ≪≫ Functor.isoWhiskerRight eA.counitIso.symm G' ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft eA.symm.functor α
  let γ : G'.rightDerived p ≅ eA.symm.functor ⋙ (G.rightDerived p ⋙ eD.functor) :=
    DCAG.Cohomology.CompositeRightDerived.rightDerivedNatIso β p ≪≫
      DCAG.Cohomology.CompositeRightDerived.compRightDerivedNatIso eA.symm.functor
        (G ⋙ eD.functor) p ≪≫
      Functor.isoWhiskerLeft eA.symm.functor (rightDerivedCompExactIso G eD.functor p)
  have : IsIso (colimit.post (F ⋙ eA.symm.functor) (G.rightDerived p ⋙ eD.functor)) := by
    rw [← colimit.post_post]
    infer_instance
  have : IsIso (colimit.post F (eA.symm.functor ⋙ (G.rightDerived p ⋙ eD.functor))) :=
    isIso_colimit_post_of_equivalence_comp F eA.symm (G.rightDerived p ⋙ eD.functor)
  exact isIso_colimit_post_of_iso F γ.symm

/-- Pushforward of sheaves along the inclusion of a dense subsite commutes with global
sections. -/
def denseSubsite_globalSectionsIso
    {C D : Type*} [Category* C] [Category* D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) (G : C ⥤ D)
    (A : Type*) [Category* A] [G.IsDenseSubsite J K]
    [∀ X, HasLimitsOfShape (StructuredArrow X G.op) A]
    [HasWeakSheafify J A] [HasWeakSheafify K A]
    [HasGlobalSectionsFunctor J A] [HasGlobalSectionsFunctor K A] :
    G.sheafPushforwardContinuous A J K ⋙ Sheaf.Γ J A ≅ Sheaf.Γ K A := by
  let R := G.sheafPushforwardContinuous A J K
  let e := R.asEquivalence
  let W := (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ A).obj G.op
  let c : Functor.const Dᵒᵖ ⋙ W ≅ Functor.const Cᵒᵖ := Iso.refl _
  let a : constantSheaf K A ⋙ R ≅ constantSheaf J A :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (Functor.const Dᵒᵖ)
        (Functor.IsDenseSubsite.sheafEquivSheafificationCompatibility J K G A).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight c _
  let b : Sheaf.Γ J A ≅ e.inverse ⋙ Sheaf.Γ K A :=
    (constantSheafΓAdj J A).rightAdjointUniq
      (((constantSheafΓAdj K A).comp e.toAdjunction).ofNatIsoLeft a)
  exact Functor.isoWhiskerLeft R b ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e.unitIso.symm _ ≪≫ Functor.leftUnitor _

/-- The colimit comparison for cohomology travels back along the inclusion `G` of a dense
subsite: if it is an isomorphism for the diagram transported to the larger site `(D, K)`, then it
is an isomorphism on the subsite `(C, J)`. -/
lemma isIso_colimit_post_rightDerived_globalSections_of_isDenseSubsite
    {C D : Type*} [Category* C] [Category* D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) (G : C ⥤ D)
    (A : Type*) [Category* A] [Abelian A] [G.IsDenseSubsite J K]
    [∀ X, HasLimitsOfShape (StructuredArrow X G.op) A]
    [HasSheafify J A] [HasSheafify K A]
    [HasGlobalSectionsFunctor J A] [HasGlobalSectionsFunctor K A]
    [HasInjectiveResolutions (Sheaf J A)] [HasInjectiveResolutions (Sheaf K A)]
    [(Sheaf.Γ J A).Additive] [(Sheaf.Γ K A).Additive]
    {I : Type*} [Category* I] [HasColimitsOfShape I A]
    [HasColimitsOfShape I (Sheaf J A)] [HasColimitsOfShape I (Sheaf K A)]
    (p : ℕ) (F : I ⥤ Sheaf J A)
    (hF : IsIso (colimit.post
      (F ⋙ (G.sheafPushforwardContinuous A J K).asEquivalence.symm.functor)
      ((Sheaf.Γ K A).rightDerived p))) :
    IsIso (colimit.post F ((Sheaf.Γ J A).rightDerived p)) := by
  refine isIso_colimit_post_rightDerived_of_equivalences
    (G.sheafPushforwardContinuous A J K).asEquivalence CategoryTheory.Equivalence.refl
    (Sheaf.Γ K A) (Sheaf.Γ J A) ?_ p F hF
  exact denseSubsite_globalSectionsIso J K G A ≪≫ (Functor.rightUnitor _).symm

/-! ### Transport of a covering set of sheaves of sets -/

section CoveringSet

universe t v u₁

variable {C : Type u₁} [Category.{v} C] (J : GrothendieckTopology C)
  {C₀ : Type max u₁ v} [SmallCategory C₀] (J₀ : GrothendieckTopology C₀)

/-- Sheaves of sets at the join of the two universes of a site have coproducts of families
indexed by a type at that universe, coproducts of sheaves being the sheafification of the
coproducts of the underlying presheaves. -/
local instance hasDiscreteColimits_sheafType (ι : Type max u₁ v) :
    HasColimitsOfShape (Discrete ι) (Sheaf J (Type max u₁ v)) :=
  ⟨fun _ => HasColimit.mk ⟨Sheaf.sheafifyCocone (colimit.cocone _),
    Sheaf.isColimitSheafifyCocone _ (colimit.isColimit _)⟩⟩

/-- The same instance on a small site, where the join of the two universes is the single
universe of the site. -/
local instance hasDiscreteColimits_sheafTypeSmall {D : Type t} [SmallCategory D]
    (K : GrothendieckTopology D) (ι : Type t) :
    HasColimitsOfShape (Discrete ι) (Sheaf K (Type t)) :=
  ⟨fun _ => HasColimit.mk ⟨Sheaf.sheafifyCocone (colimit.cocone _),
    Sheaf.isColimitSheafifyCocone _ (colimit.isColimit _)⟩⟩

end CoveringSet

/-! ### The criterion on an arbitrary site -/

section LargeSite

universe v u₁

variable {C : Type u₁} [Category.{v} C] (J : GrothendieckTopology C)

/-- Any category is essentially small at the join of its two universes. -/
theorem essentiallySmall_join : EssentiallySmall.{max u₁ v} C :=
  EssentiallySmall.mk' (AsSmall.equiv : C ≌ AsSmall.{max u₁ v} C)

attribute [local instance] essentiallySmall_join

/-- Presheaves of abelian groups with sections at the join of the two universes of the site admit
a left exact sheafification, the site being essentially small at that universe. -/
theorem hasSheafify_ab_join : HasSheafify J Ab.{max u₁ v} :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{max u₁ v, v, u₁} J

attribute [local instance] hasSheafify_ab_join

/-- Abelian sheaves with sections at the join of the two universes of the site form a
Grothendieck abelian category, hence have enough injectives. -/
@[sga "4 V 2.5.2" "special case", sga "4½ Arcata 1.6.3"]
theorem enoughInjectives_sheaf_join : EnoughInjectives (Sheaf J Ab.{max u₁ v}) :=
  (Sheaf.isGrothendieckAbelian_of_essentiallySmall.{max u₁ v} J Ab.{max u₁ v}).enoughInjectives

attribute [local instance] enoughInjectives_sheaf_join

/-- Global sections of abelian sheaves is additive, being a right adjoint. -/
theorem globalSections_additive_join : (Sheaf.Γ J (Ab.{max u₁ v})).Additive :=
  Functor.additive_of_preserves_binary_products _

end LargeSite

end DCAG.Cohomology.ColimitsOfCohomology

end

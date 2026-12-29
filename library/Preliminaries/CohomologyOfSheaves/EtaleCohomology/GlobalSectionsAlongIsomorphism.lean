/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/GlobalSectionsAlongIsomorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import SchemeTheory.EtaleCohomology.DerivedEtale
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import SchemeTheory.EtaleCohomology.BaseChangeContinuous
public import Preliminaries.CohomologyOnSites.LocallyQuasiCompact.ZariskiSite
public import SchemeTheory.EtaleCohomology.GlobalSectionsClosed.InverseImage
public import SchemeTheory.EtaleCohomology.LocalAcyclicity.VanishingCyclesFibre
public import SchemeTheory.ProEtaleCohomology.ProEtale.Site.GeometricPointStalk
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.EtaleCohomology.Descent.PropertyC
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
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
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Affine.Basic

/-!
# Global sections along an isomorphism of schemes

Let `c : T ⟶ Z` be an isomorphism of schemes. This file proves that the restriction maps

`Γ(Z, M) ⟶ Γ(T, c⁻¹M)` and `RΓ(Z, M) ⟶ RΓ(T, c⁻¹M)`

on abelian sheaves of the small étale sites, and on their unbounded derived categories, are
isomorphisms: `DCAG.EtaleCohomology.isIso_smallEtaleGlobalSectionsRestrictionAb` and
`DCAG.EtaleCohomology.isIso_smallEtaleDerivedGlobalSectionsRestriction`.

The two maps are `DCAG.EtaleCohomology.smallEtaleGlobalSectionsRestrictionAb` and
`DCAG.EtaleCohomology.smallEtaleDerivedGlobalSectionsRestriction`, and the second is the
descent of the first along the unit of the derivation of global sections.

## Main definitions

* `DCAG.DerivedFunctor.mapHomotopyCategoryCompositeIdIso` and
  `DCAG.DerivedFunctor.mapDerivedCategoryCompositeIdIso` — for exact functors composing to the
  identity, the identification of the composite of the actions on homotopy categories, resp. on
  unbounded derived categories, with the localization functor.

## Main results

* `DCAG.DerivedFunctor.isEquivalence_mapHomotopyCategory` and
  `DCAG.DerivedFunctor.isEquivalence_mapDerivedCategory` — an exact equivalence of abelian
  categories acts as an equivalence on homotopy categories of cochain complexes and on unbounded
  derived categories.
* `DCAG.DerivedFunctor.isLeftKanExtension_comp_of_equivalence` — a left Kan extension along a
  localization functor remains one after transport along an equivalence of the categories of
  complexes, an equivalence of the localizations, and an isomorphism of the functor being
  extended.

## References

* [Stacks Project, Tag 03SI](https://stacks.math.columbia.edu/tag/03SI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace DCAG.DerivedFunctor

/-! ### An exact equivalence acts as an equivalence on complexes up to homotopy and quasi-iso -/

/-- The action on homotopy categories of an isomorphism of additive functors is an
isomorphism. -/
instance isIso_natTrans_mapHomotopyCategory {V W : Type*} [Category* V] [Preadditive V]
    [Category* W] [Preadditive W] {F G : V ⥤ W} [F.Additive] [G.Additive] (τ : F ⟶ G) [IsIso τ]
    {ι : Type*} (c : ComplexShape ι) : IsIso (NatTrans.mapHomotopyCategory τ c) := by
  refine ⟨NatTrans.mapHomotopyCategory (inv τ) c, ?_, ?_⟩ <;>
    rw [← NatTrans.mapHomotopyCategory_comp] <;> simp

section Equivalences

variable {B C : Type*} [Category* B] [Abelian B] [Category* C] [Abelian C]

/-- For additive functors `F` and `G` whose composite is isomorphic to the identity, the action
of `G` on homotopy categories identifies the quotient functor precomposed with the action of `F`
on cochain complexes with the quotient functor itself. -/
def mapHomotopyCategoryCompositeIdIso (F : B ⥤ C) (G : C ⥤ B) [F.Additive] [G.Additive]
    (e : F ⋙ G ≅ 𝟭 B) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        HomotopyCategory.quotient C (ComplexShape.up ℤ)) ⋙
      G.mapHomotopyCategory (ComplexShape.up ℤ) ≅
    HomotopyCategory.quotient B (ComplexShape.up ℤ) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (G.mapHomotopyCategoryFactors (ComplexShape.up ℤ)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)) _ ≪≫
    Functor.isoWhiskerRight (Functor.mapHomologicalComplexIdIso _ _) _ ≪≫
      Functor.leftUnitor _

/-- The action of an additive functor on homotopy categories lifts its action on cochain
complexes through the quotient functor. -/
instance liftingMapHomotopyCategory (F : B ⥤ C) [F.Additive] :
    Localization.Lifting (HomotopyCategory.quotient B (ComplexShape.up ℤ))
      (HomologicalComplex.homotopyEquivalences B (ComplexShape.up ℤ))
      (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        HomotopyCategory.quotient C (ComplexShape.up ℤ))
      (F.mapHomotopyCategory (ComplexShape.up ℤ)) :=
  ⟨F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)⟩

/-- An additive equivalence of abelian categories acts as an equivalence on the homotopy
categories of cochain complexes. -/
theorem isEquivalence_mapHomotopyCategory (F : B ⥤ C) [F.Additive] [F.IsEquivalence] :
    (F.mapHomotopyCategory (ComplexShape.up ℤ)).IsEquivalence := by
  let G := F.asEquivalence.inverse
  have : G.Additive := Functor.additive_of_preserves_binary_products G
  exact Localization.isEquivalence
    (HomotopyCategory.quotient B (ComplexShape.up ℤ))
    (HomologicalComplex.homotopyEquivalences B (ComplexShape.up ℤ))
    (HomotopyCategory.quotient C (ComplexShape.up ℤ))
    (HomologicalComplex.homotopyEquivalences C (ComplexShape.up ℤ))
    _ (F.mapHomotopyCategory (ComplexShape.up ℤ))
    _ (G.mapHomotopyCategory (ComplexShape.up ℤ))
    (mapHomotopyCategoryCompositeIdIso F G F.asEquivalence.unitIso.symm)
    (mapHomotopyCategoryCompositeIdIso G F F.asEquivalence.counitIso)

variable [HasDerivedCategory B] [HasDerivedCategory C]

/-- For exact functors `F` and `G` whose composite is isomorphic to the identity, the action of
`G` on unbounded derived categories identifies the localization functor precomposed with the
action of `F` on cochain complexes with the localization functor itself. -/
def mapDerivedCategoryCompositeIdIso (F : B ⥤ C) (G : C ⥤ B) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (e : F ⋙ G ≅ 𝟭 B) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) ⋙
      G.mapDerivedCategory ≅ DerivedCategory.Q :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ G.mapDerivedCategoryFactors ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)) _ ≪≫
    Functor.isoWhiskerRight (Functor.mapHomologicalComplexIdIso _ _) _ ≪≫
      Functor.leftUnitor _

/-- An exact equivalence of abelian categories acts as an equivalence on unbounded derived
categories. -/
theorem isEquivalence_mapDerivedCategory (F : B ⥤ C) [F.Additive] [F.IsEquivalence]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    F.mapDerivedCategory.IsEquivalence := by
  let G := F.asEquivalence.inverse
  have : G.Additive := Functor.additive_of_preserves_binary_products G
  have : PreservesFiniteLimits G := inferInstance
  have : PreservesFiniteColimits G := inferInstance
  exact Localization.isEquivalence DerivedCategory.Q
    (HomologicalComplex.quasiIso B (ComplexShape.up ℤ)) DerivedCategory.Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    _ F.mapDerivedCategory _ G.mapDerivedCategory
    (mapDerivedCategoryCompositeIdIso F G F.asEquivalence.unitIso.symm)
    (mapDerivedCategoryCompositeIdIso G F F.asEquivalence.counitIso)

end Equivalences

/-! ### Transporting a left Kan extension along equivalences -/

section Transport

variable {C C' D D' H : Type*} [Category* C] [Category* C'] [Category* D]
  [Category* D'] [Category* H]

/-- **Transport of a left Kan extension along equivalences.** Let `Φ : C ⥤ C'` and `G : D ⥤ D'`
be equivalences and let `e : L ⋙ G ≅ Φ ⋙ L'` compare two functors `L : C ⥤ D` and `L' : C' ⥤ D'`
through them. If `RF` is a left Kan extension of `Ft` along `L'`, and `Fz ≅ Φ ⋙ Ft`, then
`G ⋙ RF` is a left Kan extension of `Fz` along `L`, for the transformation obtained by
transporting the unit; any transformation equal to that one is a left Kan extension unit as well.
-/
theorem isLeftKanExtension_comp_of_equivalence
    {Φ : C ⥤ C'} [Φ.IsEquivalence] {L : C ⥤ D} {L' : C' ⥤ D'} {G : D ⥤ D'}
    [G.IsEquivalence] (e : L ⋙ G ≅ Φ ⋙ L') {Ft : C' ⥤ H} {Fz : C ⥤ H} {RF : D' ⥤ H}
    (αt : Ft ⟶ L' ⋙ RF) [RF.IsLeftKanExtension αt] (eF : Fz ≅ Φ ⋙ Ft)
    (β : Fz ⟶ L ⋙ (G ⋙ RF))
    (hβ : (eF.hom ≫ Functor.whiskerLeft Φ αt ≫ (Functor.associator Φ L' RF).inv) ≫
        Functor.whiskerRight e.inv RF ≫ (Functor.associator L G RF).hom = β) :
    (G ⋙ RF).IsLeftKanExtension β := by
  subst hβ
  have h1 : RF.IsLeftKanExtension
      (Functor.whiskerLeft Φ αt ≫ (Functor.associator Φ L' RF).inv) :=
    (Functor.isLeftKanExtension_iff_precomp RF Φ αt).mp ‹_›
  have h2 : RF.IsLeftKanExtension
      (eF.hom ≫ (Functor.whiskerLeft Φ αt ≫ (Functor.associator Φ L' RF).inv)) :=
    (Functor.isLeftKanExtension_iff_of_iso₂ _ _ eF.symm (Iso.refl RF) (by simp)).mp h1
  exact (Functor.isLeftKanExtension_iff_postcomp₁ G e _).mp h2

end Transport

end DCAG.DerivedFunctor

end

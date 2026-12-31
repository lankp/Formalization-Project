/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/CompositionOnComplexes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.BaseChange.DerivedStalk
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompositionUnconditional
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology

/-!
# Derived pullback of a complex and composition

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. The canonical comparison from `Lf^*`
to degreewise pullback gives a morphism `Lf^*(Q P) ⟶ Q(f^* P)` for each complex `P` of
`O_Y`-modules. For morphisms `f : X ⟶ Y` and `g : Y ⟶ Z` it is compatible with the comparison
`Lg^* ⋙ Lf^* ⟶ L(f ≫ g)^*`.

## Main definitions

* `DCAG.DerivedPullback.Composition.derivedPullbackComparisonOnComplex`: the morphism
  `Lf^*(Q P) ⟶ Q(f^* P)`.

## Main results

* `DCAG.DerivedPullback.Composition.derivedPullbackComparisonOnComplex_comp`: its compatibility with
  composition.
* `AlgebraicGeometry.pullbackComparisonOnComplex_comp`: the same for morphisms of schemes.

## References

* [Stacks Project, Tag 06YJ](https://stacks.math.columbia.edu/tag/06YJ)
* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

namespace DCAG.MapHomotopyCategory

variable {ι : Type*} {V W W' : Type*} [Category* V] [Category* W] [Category* W']
  [Preadditive V] [Preadditive W] [Preadditive W']

/-- Let `e : F ⋙ G ≅ H` be an isomorphism of additive functors. On the class of a complex `K`, the
isomorphism induced by `e` on homotopy categories is the class of the one on complexes, under the
factorizations of the three functors through the homotopy categories. -/
theorem mapHomotopyCategoryCompIso_hom_app_comp_factors {F : V ⥤ W} {G : W ⥤ W'} {H : V ⥤ W'}
    (e : F ⋙ G ≅ H) [F.Additive] [G.Additive] [H.Additive] (c : ComplexShape ι)
    (K : HomologicalComplex V c) :
    (Functor.mapHomotopyCategoryCompIso e c).hom.app ((HomotopyCategory.quotient V c).obj K) ≫
        (H.mapHomotopyCategoryFactors c).hom.app K =
      (G.mapHomotopyCategory c).map ((F.mapHomotopyCategoryFactors c).hom.app K) ≫
        (G.mapHomotopyCategoryFactors c).hom.app ((F.mapHomologicalComplex c).obj K) ≫
        (HomotopyCategory.quotient W' c).map
          ((Functor.mapHomologicalComplexCompIso e c).hom.app K) := by
  change (HomotopyCategory.quotient W' c).map
        ((Functor.mapHomologicalComplexCompIso e c).hom.app K) ≫
      (HomotopyCategory.quotient W' c).map (𝟙 ((H.mapHomologicalComplex c).obj K)) =
    (HomotopyCategory.quotient W' c).map
        ((G.mapHomologicalComplex c).map (𝟙 ((F.mapHomologicalComplex c).obj K))) ≫
      (HomotopyCategory.quotient W' c).map
        (𝟙 ((G.mapHomologicalComplex c).obj ((F.mapHomologicalComplex c).obj K))) ≫
      (HomotopyCategory.quotient W' c).map
        ((Functor.mapHomologicalComplexCompIso e c).hom.app K)
  simp

end DCAG.MapHomotopyCategory

namespace DCAG.DerivedPullback.Composition

universe u wX wY wZ

variable {X Y Z : RingedSpace.{u, u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The isomorphism `g^* ⋙ f^* ≅ (f ≫ g)^*` on homotopy categories is, on the class of a complex,
the class of the one on complexes. -/
theorem pullbackOnHomotopyCompIso_hom_app_comp_factors
    (P : CochainComplex (ModuleSheaves Z) ℤ) :
    (pullbackOnHomotopyCompIso f g).hom.app
          ((HomotopyCategory.quotient (ModuleSheaves Z) (ComplexShape.up ℤ)).obj P) ≫
        ((modulePullback (f ≫ g)).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app P =
      ((modulePullback f).mapHomotopyCategory (ComplexShape.up ℤ)).map
          (((modulePullback g).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app P) ≫
        ((modulePullback f).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app
            (((modulePullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
          (HomotopyCategory.quotient (ModuleSheaves X) (ComplexShape.up ℤ)).map
            ((Functor.mapHomologicalComplexCompIso (modulePullbackComp f g)
              (ComplexShape.up ℤ)).hom.app P) :=
  DCAG.MapHomotopyCategory.mapHomotopyCategoryCompIso_hom_app_comp_factors
    (modulePullbackComp f g) (ComplexShape.up ℤ) P

variable [HasDerivedCategory.{wX} (ModuleSheaves X)] [HasDerivedCategory.{wY} (ModuleSheaves Y)]
  [HasDerivedCategory.{wZ} (ModuleSheaves Z)]

omit [HasDerivedCategory.{wZ} (ModuleSheaves Z)] in
/-- The canonical morphism `Lf^*(Q P) ⟶ Q(f^* P)` for a complex `P` of `O_Y`-modules. See
[Stacks, Tag 06YJ]. -/
def derivedPullbackComparisonOnComplex (f : X ⟶ Y)
    (P : CochainComplex (ModuleSheaves Y) ℤ) :
    (derivedPullback f).obj (DerivedCategory.Q.obj P) ⟶
      DerivedCategory.Q.obj
        (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) :=
  (derivedPullback f).map ((DerivedCategory.quotientCompQhIso (ModuleSheaves Y)).inv.app P) ≫
    (derivedPullbackComparison f).app
      ((HomotopyCategory.quotient (ModuleSheaves Y) (ComplexShape.up ℤ)).obj P) ≫
    DerivedCategory.Qh.map
      (((modulePullback f).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app P) ≫
    (DerivedCategory.quotientCompQhIso (ModuleSheaves X)).hom.app
      (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)

omit [HasDerivedCategory.{wY} (ModuleSheaves Y)] [HasDerivedCategory.{wZ} (ModuleSheaves Z)] in
/-- The image of `pullbackOnHomotopyCompIso_hom_app_comp_factors` in the derived category. -/
private theorem Qh_map_pullbackOnHomotopyCompIso_hom_app_comp_factors
    (P : CochainComplex (ModuleSheaves Z) ℤ) :
    DerivedCategory.Qh.map ((pullbackOnHomotopyCompIso f g).hom.app
          ((HomotopyCategory.quotient (ModuleSheaves Z) (ComplexShape.up ℤ)).obj P)) ≫
        DerivedCategory.Qh.map
          (((modulePullback (f ≫ g)).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app P) =
      DerivedCategory.Qh.map
          (((modulePullback f).mapHomotopyCategory (ComplexShape.up ℤ)).map
            (((modulePullback g).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app P)) ≫
        DerivedCategory.Qh.map
            (((modulePullback f).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app
              (((modulePullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)) ≫
          DerivedCategory.Qh.map
            ((HomotopyCategory.quotient (ModuleSheaves X) (ComplexShape.up ℤ)).map
              ((Functor.mapHomologicalComplexCompIso (modulePullbackComp f g)
                (ComplexShape.up ℤ)).hom.app P)) := by
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp]
  exact congrArg DerivedCategory.Qh.map
    (pullbackOnHomotopyCompIso_hom_app_comp_factors f g P)

omit [HasDerivedCategory.{wZ} (ModuleSheaves Z)] in
/-- The images under `Lf^*` of the identification of `Qh` with `Q` and of its inverse cancel. -/
private theorem derivedPullback_map_quotientCompQhIso_hom_inv_assoc
    (P : CochainComplex (ModuleSheaves Z) ℤ) {T : DerivedCategory (ModuleSheaves X)}
    (h : (derivedPullback f).obj
      ((HomotopyCategory.quotient (ModuleSheaves Y) (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).obj
          (((modulePullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)) ⟶ T) :
    (derivedPullback f).map ((DerivedCategory.quotientCompQhIso (ModuleSheaves Y)).hom.app
          (((modulePullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)) ≫
        (derivedPullback f).map ((DerivedCategory.quotientCompQhIso (ModuleSheaves Y)).inv.app
          (((modulePullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)) ≫ h = h :=
  Iso.hom_inv_id_assoc ((derivedPullback f).mapIso
    ((DerivedCategory.quotientCompQhIso (ModuleSheaves Y)).app
      (((modulePullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj P))) h

omit [HasDerivedCategory.{wZ} (ModuleSheaves Z)] in
/-- The comparison along `f` is natural at the factorization of `g^*` through the homotopy
category. -/
private theorem derivedPullbackComparison_naturality_factors
    (P : CochainComplex (ModuleSheaves Z) ℤ) :
    (derivedPullback f).map (DerivedCategory.Qh.map
        (((modulePullback g).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app P)) ≫
      (derivedPullbackComparison f).app
        ((HomotopyCategory.quotient (ModuleSheaves Y) (ComplexShape.up ℤ)).obj
          (((modulePullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)) =
    (derivedPullbackComparison f).app
        (((modulePullback g).mapHomotopyCategory (ComplexShape.up ℤ)).obj
          ((HomotopyCategory.quotient (ModuleSheaves Z) (ComplexShape.up ℤ)).obj P)) ≫
      DerivedCategory.Qh.map
        (((modulePullback f).mapHomotopyCategory (ComplexShape.up ℤ)).map
          (((modulePullback g).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app P)) :=
  (derivedPullbackComparison f).naturality _

/-- The comparison `Lg^* ⋙ Lf^* ⟶ L(f ≫ g)^*` is natural at the identification of `Q P` with `Qh` of
the class of `P`. -/
private theorem derivedPullbackCompComparisonCanonical_naturality_quotient
    (P : CochainComplex (ModuleSheaves Z) ℤ) :
    (derivedPullback f).map ((derivedPullback g).map
        ((DerivedCategory.quotientCompQhIso (ModuleSheaves Z)).inv.app P)) ≫
      (derivedPullbackCompComparisonCanonical f g).app
        (DerivedCategory.Qh.obj
          ((HomotopyCategory.quotient (ModuleSheaves Z) (ComplexShape.up ℤ)).obj P)) =
    (derivedPullbackCompComparisonCanonical f g).app (DerivedCategory.Q.obj P) ≫
      (derivedPullback (f ≫ g)).map
        ((DerivedCategory.quotientCompQhIso (ModuleSheaves Z)).inv.app P) :=
  (derivedPullbackCompComparisonCanonical f g).naturality _

omit [HasDerivedCategory.{wY} (ModuleSheaves Y)] [HasDerivedCategory.{wZ} (ModuleSheaves Z)] in
/-- The identification of `Qh` with `Q` is natural at the isomorphism `f^* g^* P ≅ (f ≫ g)^* P`. -/
private theorem quotientCompQhIso_naturality_pullbackComp
    (P : CochainComplex (ModuleSheaves Z) ℤ) :
    DerivedCategory.Qh.map
        ((HomotopyCategory.quotient (ModuleSheaves X) (ComplexShape.up ℤ)).map
          ((Functor.mapHomologicalComplexCompIso (modulePullbackComp f g)
            (ComplexShape.up ℤ)).hom.app P)) ≫
      (DerivedCategory.quotientCompQhIso (ModuleSheaves X)).hom.app
        (((modulePullback (f ≫ g)).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) =
    (DerivedCategory.quotientCompQhIso (ModuleSheaves X)).hom.app
        (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((modulePullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)) ≫
      DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso (modulePullbackComp f g)
        (ComplexShape.up ℤ)).hom.app P) :=
  (DerivedCategory.quotientCompQhIso (ModuleSheaves X)).hom.naturality _

open DCAG.Cohomology.DerivedPushforwardComposition in
/-- Let `c : Lg^* ⋙ Lf^* ⟶ L(f ≫ g)^*` be the canonical comparison and `γ_h : Lh^*(Q P) ⟶ Q(h^* P)`
the morphism `derivedPullbackComparisonOnComplex`. Then `c ≫ γ_{f ≫ g}` is `Lf^*(γ_g) ≫ γ_f`
followed by the isomorphism `f^* g^* P ≅ (f ≫ g)^* P`. -/
theorem derivedPullbackComparisonOnComplex_comp (P : CochainComplex (ModuleSheaves Z) ℤ) :
    (derivedPullbackCompComparisonCanonical f g).app (DerivedCategory.Q.obj P) ≫
        derivedPullbackComparisonOnComplex (f ≫ g) P =
      (derivedPullback f).map (derivedPullbackComparisonOnComplex g P) ≫
        derivedPullbackComparisonOnComplex f
            (((modulePullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
          DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso (modulePullbackComp f g)
            (ComplexShape.up ℤ)).hom.app P) := by
  unfold derivedPullbackComparisonOnComplex
  simp only [Category.assoc, CategoryTheory.Functor.map_comp]
  conv_rhs => rw [derivedPullback_map_quotientCompQhIso_hom_inv_assoc f g P,
    reassoc_of% (derivedPullbackComparison_naturality_factors f g P),
    ← quotientCompQhIso_naturality_pullbackComp f g P]
  conv_lhs => rw [← reassoc_of% (derivedPullbackCompComparisonCanonical_naturality_quotient f g P),
    ← derivedPullbackCompIsoCanonical_hom,
    reassoc_of% (derivedPullbackCompIsoCanonical_hom_app_comp_comparison f g
      ((HomotopyCategory.quotient (ModuleSheaves Z) (ComplexShape.up ℤ)).obj P)),
    reassoc_of% (Qh_map_pullbackOnHomotopyCompIso_hom_app_comp_factors f g P)]

end DCAG.DerivedPullback.Composition

namespace AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- For a morphism of schemes, the morphism `Lf^*(Q P) ⟶ Q(f^* P)` is the one for the underlying
morphism of ringed spaces. -/
theorem pullbackComparisonOnComplex_eq (P : CochainComplex Y.Modules ℤ) :
    pullbackComparisonOnComplex f P =
      DCAG.DerivedPullback.Composition.derivedPullbackComparisonOnComplex
        f.toLRSHom.toShHom P :=
  rfl

/-- For morphisms of schemes, the morphism `Lf^*(Q P) ⟶ Q(f^* P)` is compatible with composition. -/
theorem pullbackComparisonOnComplex_comp (P : CochainComplex Z.Modules ℤ) :
    (DCAG.DerivedPullback.Composition.derivedPullbackCompComparisonCanonical
          f.toLRSHom.toShHom g.toLRSHom.toShHom).app (DerivedCategory.Q.obj P) ≫
        pullbackComparisonOnComplex (f ≫ g) P =
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
          f.toLRSHom.toShHom).map (pullbackComparisonOnComplex g P) ≫
        pullbackComparisonOnComplex f
            (((Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
          DerivedCategory.Q.map
            ((Functor.mapHomologicalComplexCompIso
              (DCAG.DerivedPullback.Composition.modulePullbackComp f.toLRSHom.toShHom
                g.toLRSHom.toShHom) (ComplexShape.up ℤ)).hom.app P) :=
  DCAG.DerivedPullback.Composition.derivedPullbackComparisonOnComplex_comp
    f.toLRSHom.toShHom g.toLRSHom.toShHom P

end AlgebraicGeometry

end

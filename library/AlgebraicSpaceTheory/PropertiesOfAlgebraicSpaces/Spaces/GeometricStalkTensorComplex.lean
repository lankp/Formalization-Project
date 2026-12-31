/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GeometricStalkDerivedTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModuleComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackKFlat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedTensor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkStructureMap
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Sheaf.PullbackContinuousUnivLE
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkColimits
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkTensorSheafifyLocallySmall
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorTransport
public import Preliminaries.SitesAndSheaves.Point.ModuleStalkDerived
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# The geometric stalk of a tensor product of complexes on an algebraic space

Let $\bar x$ be a geometric point of an algebraic space $X$. For complexes $K$ and $L$ of modules on
$X$, the stalk of the total tensor complex is the total tensor complex of the stalks.

## Main definitions

* `AlgebraicGeometry.Space.geometricStalkModuleFunctor`: the stalk functor at $\bar x$.
* `AlgebraicGeometry.Space.stalkTensorComplexNatIso`: the isomorphism $\operatorname{Tot}(K \otimes
  L)_{\bar x} \cong \operatorname{Tot}(K_{\bar x} \otimes L_{\bar x})$.

## Main results

* `DCAG.SheafOfModules.DerivedTensorProduct.comparison_naturality_left` and
  `DCAG.SheafOfModules.DerivedTensorProduct.comparison_naturality_right`: the isomorphism $K
  \otimes^L L \cong \operatorname{Tot}(K \otimes L)$ for K-flat complexes on a ringed site is
  natural in each complex.
* `CochainComplex.DerivedTensor.DerivedTensorProduct.comparison_naturality_map₂_left` and
  `CochainComplex.DerivedTensor.DerivedTensorProduct.comparison_naturality_map₂_right`: the same
  over a ring.

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
* [Stacks Project, Tag 04K0](https://stacks.math.columbia.edu/tag/04K0)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u v w d

namespace DCAG.SheafOfModules.SitePointStalkSheafify.LocallySmall

variable {C : Type u} [Category.{v} C] [LocallySmall.{w} C] {J : GrothendieckTopology C}
  (Φ : J.Point.{w}) (O : Sheaf J CommRingCat.{w})
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- The isomorphism $(A \otimes B)_p \cong A_p \otimes B_p$ at a point $p$ of a site is natural in
$A$. -/
lemma stalkSheafTensorIso_naturality_left
    {A A' : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)} (f : A ⟶ A')
    (B : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    (DCAG.sheafModuleFiberOfCommRing Φ O).map
        (((DCAG.SheafOfModules.Tensor.sheafTensor O).map f).app B) ≫
        (stalkSheafTensorIso Φ O A' B).hom =
      (stalkSheafTensorIso Φ O A B).hom ≫
        ((curriedTensor (ModuleCat.{w} (DCAG.ringFiber Φ O.obj))).map
          ((DCAG.sheafModuleFiberOfCommRing Φ O).map f)).app
            ((DCAG.sheafModuleFiberOfCommRing Φ O).obj B) := by
  have he := (Functor.whiskerRight (eqToHom (DCAG.SheafOfModules.Tensor.sheafification_def O))
    (SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf O) ⋙
      DCAG.presheafModuleFiberOfCommRing Φ O.obj)).naturality_assoc
      (((curriedTensor (PresheafOfModules.{w}
        (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}))).map f.val).app B.val)
      (tensorSheafifyIso Φ O A'.val B.val).hom
  rw [stalkSheafTensorIso_hom, stalkSheafTensorIso_hom]
  apply he.trans ((congrArg (_ ≫ ·)
    (tensorSheafifyIso_naturality_left Φ O (φ := f.val) B.val)).trans (Category.assoc _ _ _).symm)

end DCAG.SheafOfModules.SitePointStalkSheafify.LocallySmall

namespace DCAG.SheafOfModules.DerivedTensorProduct

variable {X : AlgebraicGeometry.RingedSite.{u, v, w}}
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasDerivedCategory.{d} (AlgebraicGeometry.RingedSite.Modules.{u, v, w} X)]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w} X.O).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (AlgebraicGeometry.RingedSite.Modules.{u, v, w} X) ℤ),
    HomologicalComplex.HasMapBifunctor K L (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]
  (T : DerivedTensorProduct.{u, v, w, d} X)

/-- The isomorphism $K \otimes^L L \cong \operatorname{Tot}(K \otimes L)$ for K-flat complexes on a
ringed site is natural in $K$. -/
theorem comparison_naturality_left
    {K K' L : CochainComplex (AlgebraicGeometry.RingedSite.Modules.{u, v, w} X) ℤ}
    (f : K ⟶ K') (hK : IsKFlat X.O K) (hK' : IsKFlat X.O K') (hL : IsKFlat X.O L) :
    (T.tensor.map (DerivedCategory.Q.map f)).app (DerivedCategory.Q.obj L) ≫
        (T.comparison K' L hK' hL).hom =
      (T.comparison K L hK hL).hom ≫
        DerivedCategory.Q.map
          (HomologicalComplex.mapBifunctorMap f (𝟙 L)
            (DCAG.SheafOfModules.Tensor.sheafTensor X.O) (ComplexShape.up ℤ)) := by
  have h := T.comparison_naturality f (𝟙 L) hK hK' hL hL
  rwa [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp] at h

/-- The isomorphism $K \otimes^L L \cong \operatorname{Tot}(K \otimes L)$ for K-flat complexes on a
ringed site is natural in $L$. -/
theorem comparison_naturality_right
    (K : CochainComplex (AlgebraicGeometry.RingedSite.Modules.{u, v, w} X) ℤ)
    {L L' : CochainComplex (AlgebraicGeometry.RingedSite.Modules.{u, v, w} X) ℤ} (g : L ⟶ L')
    (hK : IsKFlat X.O K) (hL : IsKFlat X.O L) (hL' : IsKFlat X.O L') :
    (T.tensor.obj (DerivedCategory.Q.obj K)).map (DerivedCategory.Q.map g) ≫
        (T.comparison K L' hK hL').hom =
      (T.comparison K L hK hL).hom ≫
        DerivedCategory.Q.map
          (HomologicalComplex.mapBifunctorMap (𝟙 K) g
            (DCAG.SheafOfModules.Tensor.sheafTensor X.O) (ComplexShape.up ℤ)) := by
  have h := T.comparison_naturality (𝟙 K) g hK hK hL hL'
  rwa [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp] at h

end DCAG.SheafOfModules.DerivedTensorProduct

namespace CochainComplex.DerivedTensor.DerivedTensorProduct

attribute [local instance] HasDerivedCategory.standard

variable {R : Type u} [CommRing R] (T : DerivedTensorProduct R)

/-- The isomorphism $K \otimes^L L \cong \operatorname{Tot}(K \otimes L)$ for K-flat complexes over
a ring is natural in $K$. -/
theorem comparison_naturality_map₂_left {K K' : CochainComplex (ModuleCat.{u} R) ℤ}
    (L : CochainComplex (ModuleCat.{u} R) ℤ) (f : K ⟶ K') (hK : K.KFlat) (hK' : K'.KFlat)
    (hL : L.KFlat) :
    (T.tensor.map (DerivedCategory.Q.map f)).app (DerivedCategory.Q.obj L) ≫
        (T.comparison K' L hK' hL).hom =
      (T.comparison K L hK hL).hom ≫
        DerivedCategory.Q.map ((((curriedTensor (ModuleCat.{u} R)).map₂HomologicalComplex
          (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)).map f).app L) := by
  have h := T.comparison_naturality f (𝟙 L) hK hK' hL hL
  rwa [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp] at h

/-- The isomorphism $K \otimes^L L \cong \operatorname{Tot}(K \otimes L)$ for K-flat complexes over
a ring is natural in $L$. -/
theorem comparison_naturality_map₂_right (K : CochainComplex (ModuleCat.{u} R) ℤ)
    {L L' : CochainComplex (ModuleCat.{u} R) ℤ} (g : L ⟶ L') (hK : K.KFlat) (hL : L.KFlat)
    (hL' : L'.KFlat) :
    (T.tensor.obj (DerivedCategory.Q.obj K)).map (DerivedCategory.Q.map g) ≫
        (T.comparison K L' hK hL').hom =
      (T.comparison K L hK hL).hom ≫
        DerivedCategory.Q.map ((((curriedTensor (ModuleCat.{u} R)).map₂HomologicalComplex
          (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K).map g) := by
  have h := T.comparison_naturality (𝟙 K) g hK hK hL hL'
  rwa [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp] at h

end CochainComplex.DerivedTensor.DerivedTensorProduct

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}
  (x : GeometricPoint B S hS X.1)

attribute [local instance] AlgebraicGeometry.Space.hasMapBifunctor_sheafTensor_smallEtaleRingedTopos

/-- The stalk functor $M \mapsto M_{\bar x}$ from the modules on $X$ to the modules over $\mathcal
O_{X, \bar x}$. -/
abbrev geometricStalkModuleFunctor :
    SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X) ⥤
      ModuleCat.{u} (geometricStalkRing B S hS x) :=
  DCAG.sheafModuleFiberOfCommRing.{u} (etaleSitePoint B S hS X.1 x X.2)
    (smallEtaleRingedTopos B S hS X).O

/-- The stalk functor at `x̄` is additive. -/
instance : (geometricStalkModuleFunctor x).Additive :=
  DCAG.instAdditiveSheafModuleFiberOfCommRing
    (etaleSitePoint B S hS X.1 x X.2) (smallEtaleRingedTopos B S hS X).O

/-- The stalk functor at `x̄` preserves finite limits. -/
instance : PreservesFiniteLimits (geometricStalkModuleFunctor x) :=
  DCAG.preservesFiniteLimits_sheafModuleFiberOfCommRing
    (etaleSitePoint B S hS X.1 x X.2) (smallEtaleRingedTopos B S hS X).O

/-- The stalk functor at `x̄` preserves finite colimits. -/
instance : PreservesFiniteColimits (geometricStalkModuleFunctor x) :=
  DCAG.instPreservesFiniteColimitsSheafModuleFiberOfCommRing
    (etaleSitePoint B S hS X.1 x X.2) (smallEtaleRingedTopos B S hS X).O

variable (X) in
/-- The total tensor complex of two complexes of modules on $X$ ([Stacks, Tag 06YU]). -/
abbrev smallEtaleTensorComplex :
    CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ ⥤
      CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ ⥤
        CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ :=
  DCAG.SheafOfModules.Tensor.tensorComplex (smallEtaleRingedSite B S hS X.1 X.2).O

/-- The stalk functor preserves the coproducts of a total complex. -/
instance preservesColimitsOfShape_antidiagonal_sheafModuleFiber (n : ℤ) :
    PreservesColimitsOfShape
      (Discrete ↥(ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) ⁻¹' {n}))
      (geometricStalkModuleFunctor x) := by
  have : PreservesColimitsOfSize.{0, 0} (geometricStalkModuleFunctor x) :=
    DCAG.preservesColimits_sheafModuleFiberOfCommRing
      (etaleSitePoint B S hS X.1 x X.2) (smallEtaleRingedTopos B S hS X).O
  infer_instance

/-- The isomorphism $\operatorname{Tot}(K \otimes L)_{\bar x} \cong \operatorname{Tot}(K_{\bar x}
\otimes L_{\bar x})$, natural in $K$ and $L$. -/
def stalkTensorComplexNatIso :
    smallEtaleTensorComplex X ⋙
      (Functor.whiskeringRight _ _ _).obj
        ((geometricStalkModuleFunctor x).mapHomologicalComplex (ComplexShape.up ℤ)) ≅
    (geometricStalkModuleFunctor x).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      (curriedTensor (ModuleCat.{u} (geometricStalkRing B S hS x))).map₂HomologicalComplex
        (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⋙
      (Functor.whiskeringLeft _ _ _).obj
        ((geometricStalkModuleFunctor x).mapHomologicalComplex (ComplexShape.up ℤ)) :=
  CochainComplex.KFlatBifunctor.transportNatIso
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      (smallEtaleRingedTopos B S hS X).O)
    (curriedTensor (ModuleCat.{u} (geometricStalkRing B S hS x)))
    (geometricStalkModuleFunctor x) (geometricStalkModuleFunctor x) (geometricStalkModuleFunctor x)
    (DCAG.SheafOfModules.SitePointStalkSheafify.LocallySmall.stalkSheafTensorIso
      (etaleSitePoint B S hS X.1 x X.2) (smallEtaleRingedTopos B S hS X).O)
    (fun f N ↦
      DCAG.SheafOfModules.SitePointStalkSheafify.LocallySmall.stalkSheafTensorIso_naturality_left
        (etaleSitePoint B S hS X.1 x X.2) (smallEtaleRingedTopos B S hS X).O f N)
    (fun M _ _ g ↦
      DCAG.SheafOfModules.SitePointStalkSheafify.LocallySmall.stalkSheafTensorIso_naturality_right
        (etaleSitePoint B S hS X.1 x X.2) (smallEtaleRingedTopos B S hS X).O M g)

end AlgebraicGeometry.Space

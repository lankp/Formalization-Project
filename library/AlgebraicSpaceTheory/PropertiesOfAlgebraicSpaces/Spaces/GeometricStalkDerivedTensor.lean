/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GeometricStalkDerivedTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedPullbackGeometricStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedTensor
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkTensorSheafifyLocallySmall
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkAcyclic
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkColimits
public import Preliminaries.MoreOnAlgebra.Homology.KFlat
public import Preliminaries.SitesAndSheaves.Point.ConservativeFamily
public import Preliminaries.CohomologyOfSheaves.KFlat.Defs
public import Preliminaries.MoreOnAlgebra.TotalComplexTransport
public import Preliminaries.DerivedCategories.DerivedCategory.SubcategoryLocalization
public import Preliminaries.CohomologyOnSites.KFlat.TriangulatedSubcategory
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatLocalization
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorTransport
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor

/-!
# The geometric stalk of a derived tensor product of algebraic spaces

Let `X` be an algebraic space and `x̄` a geometric point of `X`.  For `E, K ∈ D(𝒪_X)` the
derived geometric stalk of `E ⊗ᴸ K` is the derived tensor product of the stalks over the
geometric stalk ring:

`(E ⊗ᴸ_{𝒪_X} K)_x̄ ≅ E_x̄ ⊗ᴸ_{𝒪_{X,x̄}} K_x̄`,

naturally in `E` and `K`.

## Implementation notes

The derived tensor product of `𝒪_X`-modules is
`AlgebraicGeometry.Space.smallEtaleDerivedTensor`, the canonical derived tensor product of
Stacks 06YU on the small étale site, and the one of `𝒪_{X,x̄}`-modules is
`CochainComplex.DerivedTensor.canonicalDerivedTensorProduct` (Stacks 0BYI).  Both are computed
by the total tensor complex on K-flat complexes.  The isomorphism is therefore assembled on the
complexes which are K-flat with K-flat stalk complex at `x̄`, which resolve every complex
(`AlgebraicGeometry.Space.exists_kFlat_resolution_kFlat_geometricStalks`, via Stacks 06YS), and
descended by `CategoryTheory.Localization.lift₂NatIso`.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
* [Stacks Project, Tag 04K0](https://stacks.math.columbia.edu/tag/04K0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u v w d

/- A module imported here brings the global instance
`DCAG.Cohomology.SiteModules.moduleSheavesAbelian` into scope; it gives `Abelian` for these
categories of modules at a universe join that is never the one used here. -/
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian

namespace DCAG.SheafOfModules.SitePointStalkSheafify.LocallySmall

variable {C : Type u} [Category.{v} C] [LocallySmall.{w} C] {J : GrothendieckTopology C}
  (Φ : J.Point.{w}) (O : Sheaf J CommRingCat.{w})
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- `DCAG.SheafOfModules.SitePointStalkSheafify.LocallySmall.stalkSheafTensorIso` is natural in
the left-hand variable. -/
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

/-- The K-flat comparison of a derived tensor product is natural in the first complex alone. -/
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

/-- The K-flat comparison of a derived tensor product is natural in the second complex
alone. -/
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

/- `CochainComplex.DerivedTensor.DerivedTensorProduct` is stated for the standard derived category
of `R`-modules; the global instance `ModuleCat.hasDerivedCategory` is found first and is not that
one, so it is switched off in this namespace. -/

attribute [local instance] HasDerivedCategory.standard

variable {R : Type u} [CommRing R] (T : DerivedTensorProduct R)

/-- The K-flat comparison of a derived tensor product over a ring is natural in the first
complex alone, with the total tensor complex written as `Functor.map₂HomologicalComplex`. -/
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

/-- The K-flat comparison of a derived tensor product over a ring is natural in the second
complex alone, with the total tensor complex written as `Functor.map₂HomologicalComplex`. -/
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

/-- The stalk functor at `x̄` on `𝒪_X`-modules, valued in modules over the geometric stalk ring
(Stacks 04K0, the module-valued fibre of Stacks 04EQ). -/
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
/-- The total tensor complex of complexes of `𝒪_X`-modules, Stacks 06YU's
`DCAG.SheafOfModules.Tensor.tensorComplex` on the small étale site. -/
abbrev smallEtaleTensorComplex :
    CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ ⥤
      CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ ⥤
        CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ :=
  DCAG.SheafOfModules.Tensor.tensorComplex (smallEtaleRingedSite B S hS X.1 X.2).O

/-! ### The stalk of the total tensor complex -/

/-- The stalk functor at `x̄` commutes with the coproducts of the antidiagonals of a total
complex. -/
instance preservesColimitsOfShape_antidiagonal_sheafModuleFiber (n : ℤ) :
    PreservesColimitsOfShape
      (Discrete ↥(ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) ⁻¹' {n}))
      (geometricStalkModuleFunctor x) := by
  have : PreservesColimitsOfSize.{0, 0} (geometricStalkModuleFunctor x) :=
    DCAG.preservesColimits_sheafModuleFiberOfCommRing
      (etaleSitePoint B S hS X.1 x X.2) (smallEtaleRingedTopos B S hS X).O
  infer_instance

/-- **The stalk at `x̄` of the total tensor complex** of two complexes of `𝒪_X`-modules is the
total tensor complex of their stalk complexes (Stacks 03EL at the point of Stacks 04K0, in each
bidegree), naturally in both complexes. -/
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
    (fun f N =>
      DCAG.SheafOfModules.SitePointStalkSheafify.LocallySmall.stalkSheafTensorIso_naturality_left
        (etaleSitePoint B S hS X.1 x X.2) (smallEtaleRingedTopos B S hS X).O f N)
    (fun M _ _ g =>
      DCAG.SheafOfModules.SitePointStalkSheafify.LocallySmall.stalkSheafTensorIso_naturality_right
        (etaleSitePoint B S hS X.1 x X.2) (smallEtaleRingedTopos B S hS X).O M g)

end AlgebraicGeometry.Space

end

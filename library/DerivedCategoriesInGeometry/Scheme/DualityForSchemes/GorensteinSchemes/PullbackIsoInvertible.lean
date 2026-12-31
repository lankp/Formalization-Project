/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/GorensteinSchemes/PullbackIsoInvertible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinSchemes.OverEquivInvertible
public import Preliminaries.CohomologyOfSheaves.CechAndResolutions.KInjectiveRestriction
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationComparison
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Triangles
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.RelativeMayerVietoris.OpenImmersionPullback
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalMonoidalStructure
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.Injectives.KInjective.RightDerivedCriterion
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalStrictSheafTensorAgree
public import Preliminaries.ModulesOnSites.Sheaf.PullbackSheafTensorMonoidal
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorTransportEquivalence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic

/-!
# Invertible objects and isomorphisms of schemes

Let `f : X ⟶ Y` be an isomorphism of schemes.  The pullback `f^*` is an additive equivalence
`Mod(𝒪_Y) ≌ Mod(𝒪_X)` which commutes with tensor products and carries `𝒪_Y` to `𝒪_X`.  Hence it
carries invertible objects of `D(𝒪_Y)` to invertible objects of `D(𝒪_X)`, and so does the
restriction along `f`, which is isomorphic to it.

## Main definitions

* `DCAG.SheafOfModules.PullbackIsoTensor.schemeRingSheaf`,
  `DCAG.SheafOfModules.PullbackIsoTensor.modRingSheaf`,
  `DCAG.SheafOfModules.PullbackIsoTensor.modTensor`: the structure sheaf of a scheme, as a sheaf of
  commutative rings and as a sheaf of rings, and the tensor product of modules over it.
* `DCAG.SheafOfModules.PullbackIsoTensor.pullbackEquivMod`: the equivalence `f^*`.
* `DCAG.SheafOfModules.PullbackIsoTensor.pullbackTensorIso`: the isomorphism
  `f^*(A ⊗ B) ≅ f^*A ⊗ f^*B`.
* `DCAG.SheafOfModules.PullbackIsoTensor.pullbackUnitIso`: the isomorphism `f^*𝒪_Y ≅ 𝒪_X`.
* `DCAG.SheafOfModules.PullbackIsoTensor.restrictFunctorDerivedIsoPullback`: restriction along `f`
  and `f^*` agree on derived categories.

## Main results

* `DCAG.SheafOfModules.PullbackIsoTensor.isInvertible_pullback`: `f^*K` is invertible if `K` is.
* `DCAG.SheafOfModules.PullbackIsoTensor.isInvertible_restrictFunctor`: the restriction of `K` along
  `f` is invertible if `K` is.

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open TopologicalSpace
open CochainComplex.KFlatBifunctor
open DCAG.SheafOfModules.DerivedMonoidal (derivedMonoidal derivedSymmetric
  derivedTensorBifunctorIso canonicalUnitIso)

universe d u

namespace DCAG.SheafOfModules.PullbackIsoTensor

/-! ### The structure sheaf and the tensor product -/

/-- The structure sheaf of a scheme, as a sheaf of commutative rings on the site of its opens. -/
abbrev schemeRingSheaf (X : Scheme.{u}) :
    Sheaf (Opens.grothendieckTopology (X : TopCat)) CommRingCat.{u} :=
  X.sheaf

/-- The structure sheaf of a scheme, as a sheaf of rings. -/
abbrev modRingSheaf (X : Scheme.{u}) :
    Sheaf (Opens.grothendieckTopology (X : TopCat)) RingCat.{u} :=
  DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} (schemeRingSheaf X)

/-- The tensor product of sheaves of modules on a scheme [Stacks, Tag 01CA], as a bifunctor. -/
abbrev modTensor (X : Scheme.{u}) :
    _root_.SheafOfModules.{u} (modRingSheaf X) ⥤ _root_.SheafOfModules.{u} (modRingSheaf X) ⥤
      _root_.SheafOfModules.{u} (modRingSheaf X) :=
  DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} (schemeRingSheaf X)

/-- The category `Mod(𝒪_X)` is abelian. -/
instance abelianModules (X : Scheme.{u}) :
    Abelian (_root_.SheafOfModules.{u} (modRingSheaf X)) :=
  _root_.SheafOfModules.instAbelian _

/-! ### The pullback of an isomorphism of schemes -/

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f]

/-- The morphism of ringed spaces underlying `f`. -/
abbrev ringedHom : X.toRingedSpace ⟶ Y.toRingedSpace :=
  f.toLRSHom.toShHom

/-- The pullback functor `f^* : Mod(𝒪_Y) ⥤ Mod(𝒪_X)`. -/
abbrev pullbackMod : _root_.SheafOfModules.{u} (modRingSheaf Y) ⥤
    _root_.SheafOfModules.{u} (modRingSheaf X) :=
  Scheme.Modules.pullback f

/-- The functor `f^*` is additive. -/
instance pullbackMod_additive :
    @Functor.Additive _ _ _ _ Abelian.toPreadditive Abelian.toPreadditive (pullbackMod f) :=
  inferInstanceAs (Functor.Additive (Scheme.Modules.pullback f))

/-- The functor `f^*` is an equivalence when `f` is an isomorphism. -/
instance isEquivalence_pullbackMod : (pullbackMod f).IsEquivalence :=
  DCAG.Cohomology.modulePullbackIso_isEquivalence (asIso (ringedHom f))

/-- The equivalence `f^* : Mod(𝒪_Y) ≌ Mod(𝒪_X)` of an isomorphism `f`. -/
abbrev pullbackEquivMod : _root_.SheafOfModules.{u} (modRingSheaf Y) ≌
    _root_.SheafOfModules.{u} (modRingSheaf X) :=
  (pullbackMod f).asEquivalence

/-- The functor of the equivalence `f^*` is additive. -/
instance pullbackEquivMod_functor_additive :
    @Functor.Additive _ _ _ _ Abelian.toPreadditive Abelian.toPreadditive
      (pullbackEquivMod f).functor :=
  inferInstanceAs (Functor.Additive (Scheme.Modules.pullback f))

/-- The inverse of the equivalence `f^*` is additive. -/
instance pullbackEquivMod_inverse_additive :
    @Functor.Additive _ _ _ _ Abelian.toPreadditive Abelian.toPreadditive
      (pullbackEquivMod f).inverse :=
  Equivalence.inverse_additive _

/-- The functor `f^*` preserves finite limits when `f` is an isomorphism. -/
instance preservesFiniteLimits_pullbackMod : PreservesFiniteLimits (pullbackMod f) :=
  letI : PreservesLimits (pullbackMod f) :=
    (pullbackMod f).asEquivalence.symm.toAdjunction.rightAdjoint_preservesLimits
  inferInstance

/-- The restriction functor `Mod(𝒪_Y) ⥤ Mod(𝒪_X)` along `f`. -/
abbrev restrictMod : _root_.SheafOfModules.{u} (modRingSheaf Y) ⥤
    _root_.SheafOfModules.{u} (modRingSheaf X) :=
  Scheme.Modules.restrictFunctor f

/-- Restriction along `f` is additive. -/
instance restrictMod_additive :
    @Functor.Additive _ _ _ _ Abelian.toPreadditive Abelian.toPreadditive (restrictMod f) :=
  inferInstanceAs (Functor.Additive (Scheme.Modules.restrictFunctor f))

/-- Restriction along `f` preserves finite limits. -/
instance preservesFiniteLimits_restrictMod : PreservesFiniteLimits (restrictMod f) :=
  inferInstanceAs (PreservesFiniteLimits (Scheme.Modules.restrictFunctor f))

/-- Restriction along `f` preserves finite colimits. -/
instance preservesFiniteColimits_restrictMod : PreservesFiniteColimits (restrictMod f) :=
  inferInstanceAs (PreservesFiniteColimits (Scheme.Modules.restrictFunctor f))

/-! ### Tensor products of sheaves of modules -/

/-- **The isomorphism `f^*(A ⊗ B) ≅ f^*A ⊗ f^*B`** ([Stacks, Tag 01CD]). -/
def pullbackTensorIso (A B : _root_.SheafOfModules.{u} (modRingSheaf Y)) :
    (pullbackEquivMod f).functor.obj (((modTensor Y).obj A).obj B) ≅
      ((modTensor X).obj ((pullbackEquivMod f).functor.obj A)).obj
        ((pullbackEquivMod f).functor.obj B) :=
  DCAG.PullbackSheafTensor.sheafTensorComparisonIso (ringedHom f) A B

/-- The isomorphism `f^*(A ⊗ B) ≅ f^*A ⊗ f^*B` is natural in the first variable. -/
theorem pullbackTensorIso_naturality_left
    {A A' : _root_.SheafOfModules.{u} (modRingSheaf Y)} (v : A ⟶ A')
    (B : _root_.SheafOfModules.{u} (modRingSheaf Y)) :
    (pullbackEquivMod f).functor.map (((modTensor Y).map v).app B) ≫
        (pullbackTensorIso f A' B).hom =
      (pullbackTensorIso f A B).hom ≫
        ((modTensor X).map ((pullbackEquivMod f).functor.map v)).app
          ((pullbackEquivMod f).functor.obj B) :=
  (DCAG.PullbackSheafTensor.sheafTensorComparison_naturality_left (ringedHom f) v B).symm

/-- The isomorphism `f^*(A ⊗ B) ≅ f^*A ⊗ f^*B` is natural in the second variable. -/
theorem pullbackTensorIso_naturality_right
    (A : _root_.SheafOfModules.{u} (modRingSheaf Y))
    {B B' : _root_.SheafOfModules.{u} (modRingSheaf Y)} (w : B ⟶ B') :
    (pullbackEquivMod f).functor.map (((modTensor Y).obj A).map w) ≫
        (pullbackTensorIso f A B').hom =
      (pullbackTensorIso f A B).hom ≫
        ((modTensor X).obj ((pullbackEquivMod f).functor.obj A)).map
          ((pullbackEquivMod f).functor.map w) :=
  (DCAG.PullbackSheafTensor.sheafTensorComparison_naturality_right (ringedHom f) A w).symm

/-- The isomorphism `f^*𝒪_Y ≅ 𝒪_X`. -/
def pullbackUnitIso :
    (pullbackEquivMod f).functor.obj (_root_.SheafOfModules.unit (modRingSheaf Y)) ≅
      _root_.SheafOfModules.unit (modRingSheaf X) :=
  DCAG.PullbackSheafTensor.sheafTensorUnitIso (ringedHom f)

/-! ### Derived categories and invertibility -/

section Derived

variable
  [HasDerivedCategory.{d} (_root_.SheafOfModules.{u} (modRingSheaf X))]
  [HasDerivedCategory.{d} (_root_.SheafOfModules.{u} (modRingSheaf Y))]

/-- The functor `f^*` on derived categories carries `𝒪_Y` in degree zero to `𝒪_X` in degree zero. -/
def pullbackDerivedUnitIso :
    (pullbackEquivMod f).functor.mapDerivedCategory.obj
        ((DerivedCategory.singleFunctor (_root_.SheafOfModules.{u} (modRingSheaf Y)) 0).obj
          (_root_.SheafOfModules.unit (modRingSheaf Y))) ≅
      (DerivedCategory.singleFunctor (_root_.SheafOfModules.{u} (modRingSheaf X)) 0).obj
        (_root_.SheafOfModules.unit (modRingSheaf X)) :=
  (((pullbackEquivMod f).functor).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor (_root_.SheafOfModules.{u} (modRingSheaf X)) 0).mapIso
      (pullbackUnitIso f)

/-- **The pullback `f^*K` of an invertible object `K` of `D(𝒪_Y)` is invertible**, for monoidal
structures whose tensor products are isomorphic to the derived tensor bifunctors and whose units
correspond. -/
theorem isInvertible_pullback_obj
    (mY : MonoidalCategory (DerivedCategory (_root_.SheafOfModules.{u} (modRingSheaf Y))))
    (mX : MonoidalCategory (DerivedCategory (_root_.SheafOfModules.{u} (modRingSheaf X))))
    (bX : letI := mX; BraidedCategory
      (DerivedCategory (_root_.SheafOfModules.{u} (modRingSheaf X))))
    (cmpY : letI := mY; ∀ A B : DerivedCategory (_root_.SheafOfModules.{u} (modRingSheaf Y)),
      A ⊗ B ≅ ((derivedBifunctor (modTensor Y)).obj A).obj B)
    (cmpX : letI := mX; ∀ A B : DerivedCategory (_root_.SheafOfModules.{u} (modRingSheaf X)),
      A ⊗ B ≅ ((derivedBifunctor (modTensor X)).obj A).obj B)
    (unitε : letI := mY; letI := mX;
      (pullbackEquivMod f).functor.mapDerivedCategory.obj
          (𝟙_ (DerivedCategory (_root_.SheafOfModules.{u} (modRingSheaf Y)))) ≅
        𝟙_ (DerivedCategory (_root_.SheafOfModules.{u} (modRingSheaf X))))
    (K : DerivedCategory (_root_.SheafOfModules.{u} (modRingSheaf Y)))
    (hK : letI := mY; MonoidalCategory.IsInvertible K) :
    letI := mX; MonoidalCategory.IsInvertible
      ((pullbackEquivMod f).functor.mapDerivedCategory.obj K) :=
  isInvertible_mapDerivedCategory_of_isInvertible (modTensor Y) (modTensor X)
    (pullbackEquivMod f) (pullbackTensorIso f) (pullbackTensorIso_naturality_left f)
    (pullbackTensorIso_naturality_right f) mY mX bX cmpY cmpX unitε K hK

/-- **The pullback `f^*K` of an invertible object `K` of `D(𝒪_Y)` is invertible**, for the monoidal
structures `DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal` of the derived tensor products. -/
theorem isInvertible_pullback
    (K : DerivedCategory (_root_.SheafOfModules.{u} (modRingSheaf Y)))
    (hK : letI := derivedMonoidal (schemeRingSheaf Y); MonoidalCategory.IsInvertible K) :
    letI := derivedMonoidal (schemeRingSheaf X)
    MonoidalCategory.IsInvertible
      ((pullbackEquivMod f).functor.mapDerivedCategory.obj K) :=
  isInvertible_pullback_obj f
    (derivedMonoidal (schemeRingSheaf Y)) (derivedMonoidal (schemeRingSheaf X))
    (derivedSymmetric (schemeRingSheaf X)).toBraidedCategory
    (fun A B ↦ ((derivedTensorBifunctorIso (schemeRingSheaf Y)).app A).app B)
    (fun A B ↦ ((derivedTensorBifunctorIso (schemeRingSheaf X)).app A).app B)
    ((pullbackEquivMod f).functor.mapDerivedCategory.mapIso
        (canonicalUnitIso (schemeRingSheaf Y)) ≪≫
      pullbackDerivedUnitIso f ≪≫ (canonicalUnitIso (schemeRingSheaf X)).symm)
    K hK

/-- Restriction along an isomorphism `f` of schemes and the pullback `f^*` are isomorphic functors
`D(𝒪_Y) ⥤ D(𝒪_X)`. -/
def restrictFunctorDerivedIsoPullback :
    (restrictMod f).mapDerivedCategory ≅ (pullbackEquivMod f).functor.mapDerivedCategory :=
  DCAG.Cohomology.PerfectComplexTriangles.mapDerivedCategoryIsoOfNatIso
    (restrictMod f) (pullbackMod f) (Scheme.Modules.restrictFunctorIsoPullback f)

/-- **The restriction of an invertible object of `D(𝒪_Y)` along an isomorphism `f : X ⟶ Y` is
invertible**, for the monoidal structures `DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal` of
the derived tensor products. -/
theorem isInvertible_restrictFunctor
    (K : DerivedCategory (_root_.SheafOfModules.{u} (modRingSheaf Y)))
    (hK : letI := derivedMonoidal (schemeRingSheaf Y); MonoidalCategory.IsInvertible K) :
    letI := derivedMonoidal (schemeRingSheaf X)
    MonoidalCategory.IsInvertible ((restrictMod f).mapDerivedCategory.obj K) :=
  let _ := derivedMonoidal (schemeRingSheaf X)
  MonoidalCategory.isInvertible_of_iso
    ((restrictFunctorDerivedIsoPullback f).app K).symm (isInvertible_pullback f K hK)

end Derived

end DCAG.SheafOfModules.PullbackIsoTensor

end

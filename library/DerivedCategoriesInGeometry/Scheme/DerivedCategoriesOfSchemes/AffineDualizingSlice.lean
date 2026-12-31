/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/AffineDualizingSlice.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Sites.Continuous.PullbackOfRepresentable
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDualizingPair
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedTensor
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinSchemes.PullbackIsoInvertible
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingModelSliceSite
public import Preliminaries.Categories.Monoidal.InternalHomTransfer
public import Preliminaries.CohomologyOfSheaves.KFlat.StalkDerivedTensorTransport
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingHomEquivNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.InvertibleDerivedSheafHomCounitOnASite
public import Preliminaries.DerivedCategories.Dualizing.MapDerivedCategory
public import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSite
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic
public import Preliminaries.MoreOnAlgebra.TensorBifunctorIsoGeneral
public import Preliminaries.MoreOnAlgebra.TensorComplex.BifunctorSingleRightComplex
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorComparisonLeft
import Preliminaries.Tags.StacksAttribute

/-!
# Two dualizing complexes over an affine open, read on the slice site

Let `X` be a locally Noetherian scheme, `V ⊆ X` an affine open and `K`, `K'` dualizing complexes on
`X` ([Stacks, Tag 0A87]). On the slice site `Opens(X)/V` the evaluation morphism
`R𝓗om(K|_V, K'|_V) ⊗ᴸ K|_V ⟶ K'|_V` ([Stacks, Tag 08J8]) is an isomorphism, and `R𝓗om(K|_V, K'|_V)`
is an invertible object of `D(𝒪_X|_V)`. These are the affine-local steps of the uniqueness of
dualizing complexes up to an invertible object ([Stacks, Tag 0ATP]). Over `Spec Γ(X, V)` they are
the uniqueness over a ring ([Stacks, Tag 0A7F]), and the equivalences between `D(𝒪_{Spec Γ(X, V)})`,
`D(𝒪_V)` and the derived category of the slice site respect derived tensor products, internal Homs
and evaluation morphisms.

## Main results

* `DCAG.Duality.isInvertible_derivedSheafHom_derivedTilde`: over `Spec R`, `R𝓗om(ω̃, ω̃')` is
  invertible for two dualizing complexes `ω`, `ω'` over a Noetherian ring `R`.
* `DCAG.SheafOfModules.PullbackIsoTensor.exists_iso_and_isIso_derivedSheafHomCounit_iff`: the
  pullback along an isomorphism of schemes carries the derived internal hom and the evaluation
  morphism to those of the source.
* `DCAG.SheafOfModules.OverEquivTensor.exists_iso_and_isIso_derivedSheafHomCounit_iff`: so does
  `overEquiv U`, from the slice site to the open subscheme.
* `DCAG.Duality.isIso_derivedSheafHomCounit_restrictD_of_isDualizingComplex`: over an affine open,
  on the slice site, the evaluation morphism is an isomorphism and the internal hom is invertible.

## References

* [Stacks, Tag 0ATP](https://stacks.math.columbia.edu/tag/0ATP)
* [Stacks, Tag 0A7F](https://stacks.math.columbia.edu/tag/0A7F)
* [Stacks, Tag 0A87](https://stacks.math.columbia.edu/tag/0A87)
-/

@[expose] public noncomputable section

attribute [local implicit_reducible] DCAG.SheafOfModules.Tensor.ringSheaf

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open TopologicalSpace AlgebraicGeometry DCAG.SheafOfModules

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] DCAG.AffineTilde.preservesFiniteColimits_tildeFunctor
attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  CochainComplex.symmetricCategory

/-- The sheaves of modules on the slice site `Opens(X)/U` form an abelian category. -/
local instance abelianSlice (X : Scheme.{u}) (U : X.Opens) :
    Abelian (DCAG.SheafOfModules.DerivedMonoidal.Mod
      (DCAG.SheafOfModules.OverEquivTensor.sliceRingSheaf X U)) :=
  _root_.SheafOfModules.instAbelian _

/-- The sheaves of modules on an open subscheme form an abelian category. -/
local instance abelianOpen (X : Scheme.{u}) (U : X.Opens) :
    Abelian (DCAG.SheafOfModules.DerivedMonoidal.Mod
      (DCAG.SheafOfModules.OverEquivTensor.openRingSheaf X U)) :=
  _root_.SheafOfModules.instAbelian _

/-- The sheaves of modules on the slice ringed site form an abelian category. -/
local instance abelianSliceSite (X : Scheme.{u}) (U : X.Opens) :
    Abelian (_root_.SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf
        ((DCAG.SheafOfModules.ringedSite X.sheaf).over U).O)) :=
  abelianSlice X U

namespace AlgebraicGeometry.RingedSite

/-- On a ringed site the map `g ↦ (g ⊗ᴸ 1) ≫ e` from morphisms `Z ⟶ R𝓗om(L, M)` to morphisms
`Z ⊗ᴸ L ⟶ M`, where `e` is the evaluation morphism, is bijective ([Stacks, Tag 08J8]). -/
theorem tensorHomBijective_derivedSheafHomCounit (Y : RingedSite.{u, u, u})
    [HasSheafify Y.J AddCommGrpCat.{u}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.O).Additive]
    [∀ A, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.O).obj A).Additive]
    [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} Y.O)) ℤ),
      HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor Y.O)
        (ComplexShape.up ℤ)]
    (L M Z : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))) :
    Function.Bijective (fun g : Z ⟶ ((derivedSheafHomBifunctor Y).obj (op L)).obj M ↦
      ((DCAG.SheafOfModules.derivedTensorProductFunctor Y).map g).app L ≫
        derivedSheafHomCounit Y L M) := by
  have hfun : (fun g : Z ⟶ ((derivedSheafHomBifunctor Y).obj (op L)).obj M ↦
        ((DCAG.SheafOfModules.derivedTensorProductFunctor Y).map g).app L ≫
          derivedSheafHomCounit Y L M) = ⇑(derivedCurryHomEquiv Y Z L M) :=
    funext fun g ↦ (derivedCurryHomEquiv_apply Y Z L M g).symm
  rw [hfun]
  exact (derivedCurryHomEquiv Y Z L M).bijective

end AlgebraicGeometry.RingedSite

namespace DCAG.SheafOfModules

/-- On a ringed space the map `a ↦ (a ⊗ᴸ 1) ≫ e` from morphisms `Z ⟶ R𝓗om(K, M)` to morphisms
`Z ⊗ᴸ K ⟶ M`, where `e` is the evaluation morphism, is bijective ([Stacks, Tag 08DI]). -/
theorem tensorHomBijective_derivedSheafHomCounit' {X : TopCat.{u}}
    (Rc : TopCat.Sheaf CommRingCat.{u} X)
    [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [(Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive]
    [∀ M, ((Tensor.sheafTensor.{u, u, u, u, u} Rc).obj M).Additive]
    [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ),
      HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor Rc) (ComplexShape.up ℤ)]
    (K M Z : DerivedCategory (StructureSheafModules Rc)) :
    Function.Bijective fun a : Z ⟶ ((derivedSheafHom Rc).obj (op K)).obj M ↦
      ((derivedTensor Rc).map a).app K ≫ derivedSheafHomCounit Rc K M := by
  have hfun : (fun a : Z ⟶ ((derivedSheafHom Rc).obj (op K)).obj M ↦
        ((derivedTensor Rc).map a).app K ≫ derivedSheafHomCounit Rc K M) =
      ⇑(derivedSheafHomTensorEquiv Rc Z K M) := by
    funext a
    have hnat : ∀ (b : Z ⟶ ((derivedSheafHom Rc).obj (op K)).obj M)
        (g : ((derivedSheafHom Rc).obj (op K)).obj M ⟶ ((derivedSheafHom Rc).obj (op K)).obj M),
        RingedSite.derivedCurryHomEquiv (ringedSite Rc) Z K M (b ≫ g) =
          ((derivedTensor Rc).map b).app K ≫ RingedSite.derivedCurryHomEquiv (ringedSite Rc)
            (((derivedSheafHom Rc).obj (op K)).obj M) K M g :=
      fun b g ↦ RingedSite.derivedCurryHomEquiv_naturality_source (ringedSite Rc) b g
    have hcounit : derivedSheafHomCounit Rc K M =
        RingedSite.derivedCurryHomEquiv (ringedSite Rc)
          (((derivedSheafHom Rc).obj (op K)).obj M) K M
          (𝟙 (((derivedSheafHom Rc).obj (op K)).obj M)) := rfl
    rw [hcounit]
    have h0 := hnat a (𝟙 (((derivedSheafHom Rc).obj (op K)).obj M))
    exact h0.symm.trans
      (congrArg (fun v : Z ⟶ ((derivedSheafHom Rc).obj (op K)).obj M ↦
        RingedSite.derivedCurryHomEquiv (ringedSite Rc) Z K M v) (Category.comp_id a))
  rw [hfun]
  exact (derivedSheafHomTensorEquiv Rc Z K M).bijective

end DCAG.SheafOfModules

namespace DCAG.Duality

variable (R : CommRingCat.{u})

/-- The derived internal hom between two dualizing complexes on an affine scheme is
invertible. Let `R` be a Noetherian ring and `ω`, `ω'` dualizing complexes for `R`. Then
`R𝓗om_{𝒪_{Spec R}}(ω̃, ω̃')` is an invertible object of `D(𝒪_{Spec R})`. -/
theorem isInvertible_derivedSheafHom_derivedTilde [IsNoetherianRing R]
    {ω ω' : DerivedCategory (ModuleCat.{u} R)}
    (hω : Dualizing.IsDualizingComplex ω) (hω' : Dualizing.IsDualizingComplex ω') :
    letI := derivedMonoidalStructure (Spec R).sheaf
    IsInvertible (((derivedSheafHom (Spec R).sheaf).obj
      (op ((derivedTildeStructureSheafModules R).obj ω))).obj
        ((derivedTildeStructureSheafModules R).obj ω')) := by
  let := derivedMonoidalStructure (Spec R).sheaf
  let := derivedSymmetricStructure (Spec R).sheaf
  obtain ⟨P, hP, ⟨u⟩⟩ := exists_isInvertible_tensor_iso_derivedTildeStandard R hω hω'
  set A := (derivedTildeStructureSheafModules R).obj ω
  set A' := (derivedTildeStructureSheafModules R).obj ω'
  have h1 := tensorHomBijective_tensorUnit_derivedTilde R hω
  have h2 := tensorHomBijective_whiskerRight_of_isInvertible ((λ_ A).hom) h1 hP
  have h3 := tensorHomBijective_comp_iso
    ((tensorRightComm P A).hom.app (𝟙_ _) ≫ (λ_ A).hom ▷ P) u h2
  obtain ⟨e, -⟩ := exists_iso_whiskerRight_comp_of_tensorHomBijective
    (((tensorRightComm P A).hom.app (𝟙_ _) ≫ (λ_ A).hom ▷ P) ≫ u.hom)
    (derivedSheafHomCounit (Spec R).sheaf A A') h3
    (tensorHomBijective_derivedSheafHomCounit (Spec R).sheaf A A')
  exact MonoidalCategory.isInvertible_of_iso ((λ_ P).symm ≪≫ e) hP

/-- `R𝓗om(ω̃, ω̃')` is invertible for two dualizing complexes `ω`, `ω'` over a Noetherian ring `R`,
for the monoidal structure `⊗ᴸ` on `D(𝒪_{Spec R})` ([Stacks, Tag 0FPT]). -/
theorem isInvertible_derivedMonoidal_derivedSheafHom_derivedTilde [IsNoetherianRing R]
    {ω ω' : DerivedCategory (ModuleCat.{u} R)}
    (hω : Dualizing.IsDualizingComplex ω) (hω' : Dualizing.IsDualizingComplex ω') :
    @MonoidalCategory.IsInvertible _ _ (DerivedMonoidal.derivedMonoidal (Spec R).sheaf)
      (((derivedSheafHom (Spec R).sheaf).obj
      (op ((derivedTildeStructureSheafModules R).obj ω))).obj
        ((derivedTildeStructureSheafModules R).obj ω')) :=
  @MonoidalCategory.isInvertible_of_tensorComparison_of_braided _ _
    (derivedMonoidalStructure (Spec R).sheaf) _ _
    (DerivedMonoidal.derivedMonoidal (Spec R).sheaf)
    (DerivedMonoidal.derivedSymmetric (Spec R).sheaf).toBraidedCategory (𝟭 _)
    (fun A B ↦ (((derivedTensorMonoidalIso (Spec R).sheaf).app A).app B).symm)
    (DerivedMonoidal.canonicalUnitIso (Spec R).sheaf).symm _
    (isInvertible_derivedSheafHom_derivedTilde R hω hω')

end DCAG.Duality

namespace DCAG.SheafOfModules.PullbackIsoTensor

open CochainComplex.KFlatBifunctor

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f]

/-- The equivalence `f^*` of derived categories, for an isomorphism `f` of schemes. -/
abbrev pullbackDerivedEquivalence :
    DerivedCategory (_root_.SheafOfModules.{u} (modRingSheaf Y)) ≌
      DerivedCategory (_root_.SheafOfModules.{u} (modRingSheaf X)) :=
  CategoryTheory.Equivalence.mapDerivedCategory (pullbackEquivMod f)

/-- For an isomorphism `f` of schemes, the isomorphism of bifunctors
`f^*(K ⊗ᴸ L) ≅ f^*K ⊗ᴸ f^*L`. -/
def pullbackDerivedTensorNatIso :
    derivedTensor Y.sheaf ⋙ (Functor.whiskeringRight _ _ _).obj
        (pullbackDerivedEquivalence f).functor ≅
      (pullbackDerivedEquivalence f).functor ⋙ derivedTensor X.sheaf ⋙
        (Functor.whiskeringLeft _ _ _).obj (pullbackDerivedEquivalence f).functor :=
  Functor.isoWhiskerRight
      (DCAG.Cohomology.SliceDerivedSheafHom.kFlatTensorBridge (ringedSite Y.sheaf)).symm _ ≪≫
    derivedTransportIsoOfEquivalence (modTensor Y) (modTensor X) (pullbackEquivMod f)
      (pullbackTensorIso f)
      (fun v B ↦ pullbackTensorIso_naturality_left f v B)
      (fun A {_ _} w ↦ pullbackTensorIso_naturality_right f A w) ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
      (DCAG.Cohomology.SliceDerivedSheafHom.kFlatTensorBridge (ringedSite X.sheaf)) _)

end DCAG.SheafOfModules.PullbackIsoTensor

namespace DCAG.SheafOfModules.OverEquivTensor

open CochainComplex.KFlatBifunctor
open DCAG.SheafOfModules.Tensor (sheafTensor ringSheaf)

variable (X : Scheme.{u}) (U : X.Opens)

/-- `overEquiv U` as an equivalence of derived categories, between the slice site
`Opens(X)/U` and the open subscheme `U`. -/
abbrev overEquivDerivedEquivalence :
    DerivedCategory (DCAG.SheafOfModules.DerivedMonoidal.Mod (sliceRingSheaf X U)) ≌
      DerivedCategory (DCAG.SheafOfModules.DerivedMonoidal.Mod (openRingSheaf X U)) :=
  CategoryTheory.Equivalence.mapDerivedCategory (overEquivMod X U)

/-- `e(K ⊗ᴸ L) ≅ e K ⊗ᴸ e L` as an isomorphism of bifunctors for `e = overEquiv U`, at the derived
tensor products the tensor–internal-hom bijection `Hom(A ⊗ᴸ B, C) ≅ Hom(A, R𝓗om(B, C))` is stated
at, on the slice site and on the open subscheme. -/
def overEquivDerivedTensorNatIso :
    DCAG.SheafOfModules.derivedTensorProductFunctor
          ((DCAG.SheafOfModules.ringedSite X.sheaf).over U) ⋙
        (Functor.whiskeringRight _ _ _).obj (overEquivDerivedEquivalence X U).functor ≅
      (overEquivDerivedEquivalence X U).functor ⋙ derivedTensor U.toScheme.sheaf ⋙
        (Functor.whiskeringLeft _ _ _).obj (overEquivDerivedEquivalence X U).functor :=
  by
  have sourceComparison := Functor.isoWhiskerRight
      (DCAG.Cohomology.SliceDerivedSheafHom.kFlatTensorBridge
        ((DCAG.SheafOfModules.ringedSite X.sheaf).over U)).symm
      ((Functor.whiskeringRight _ _ _).obj (overEquivDerivedEquivalence X U).functor)
  have transported :=
    derivedTransportIsoOfEquivalence (sheafTensor.{u, u, u, u, u} (sliceRingSheaf X U))
      (sheafTensor.{u, u, u, u, u} (openRingSheaf X U)) (overEquivMod X U)
      (overEquivTensorIso X U)
      (fun f B ↦ overEquivTensorIso_naturality_left X U f B)
      (fun A {_ _} g ↦ overEquivTensorIso_naturality_right X U A g)
  have targetComparison := Functor.isoWhiskerLeft (overEquivDerivedEquivalence X U).functor
    (Functor.isoWhiskerRight
      (DCAG.Cohomology.SliceDerivedSheafHom.kFlatTensorBridge
        (DCAG.SheafOfModules.ringedSite U.toScheme.sheaf))
      ((Functor.whiskeringLeft _ _ _).obj (overEquivDerivedEquivalence X U).functor))
  exact sourceComparison ≪≫ transported ≪≫ targetComparison

end DCAG.SheafOfModules.OverEquivTensor

namespace DCAG.SheafOfModules.PullbackIsoTensor

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f]

/-- The pullback along an isomorphism of schemes carries the derived internal hom and the evaluation
morphism `R𝓗om(A, B) ⊗ᴸ A ⟶ B` to those of the source. For objects `A`, `B` of `D(𝒪_Y)`,
`f^* R𝓗om(A, B) ≅ R𝓗om(f^*A, f^*B)`, and the evaluation morphism at `(A, B)` is an isomorphism
exactly when the one at `(f^*A, f^*B)` is. -/
theorem exists_iso_and_isIso_derivedSheafHomCounit_iff
    (A B : DerivedCategory (StructureSheafModules Y.sheaf)) :
    Nonempty ((pullbackEquivMod f).functor.mapDerivedCategory.obj
        (((derivedSheafHom Y.sheaf).obj (op A)).obj B) ≅
      ((derivedSheafHom X.sheaf).obj
        (op ((pullbackEquivMod f).functor.mapDerivedCategory.obj A))).obj
          ((pullbackEquivMod f).functor.mapDerivedCategory.obj B)) ∧
      (IsIso (derivedSheafHomCounit Y.sheaf A B) ↔
        IsIso (derivedSheafHomCounit X.sheaf ((pullbackEquivMod f).functor.mapDerivedCategory.obj A)
          ((pullbackEquivMod f).functor.mapDerivedCategory.obj B))) :=
  CategoryTheory.InternalHomTransfer.exists_iso_and_isIso_iff_of_equivalence_of_natIso
    (derivedTensor Y.sheaf) (derivedTensor X.sheaf) (pullbackDerivedEquivalence f)
    (pullbackDerivedTensorNatIso f) (derivedSheafHomCounit Y.sheaf A B)
    (tensorHomBijective_derivedSheafHomCounit' Y.sheaf A B)
    (derivedSheafHomCounit X.sheaf _ _) (tensorHomBijective_derivedSheafHomCounit' X.sheaf _ _)

end DCAG.SheafOfModules.PullbackIsoTensor

namespace DCAG.SheafOfModules.OverEquivTensor

variable (X : Scheme.{u}) (U : X.Opens)

/-- `overEquiv U` carries the derived internal hom and the evaluation morphism `R𝓗om(A, B) ⊗ᴸ A ⟶ B`
of the slice site `Opens(X)/U` to those of the open subscheme `U`. For objects `A`, `B` of
`D(𝒪_X|_U)` on the slice site, `e R𝓗om(A, B) ≅ R𝓗om(e A, e B)`, and the evaluation morphism at
`(A, B)` is an isomorphism exactly when the one at `(e A, e B)` is. -/
theorem exists_iso_and_isIso_derivedSheafHomCounit_iff
    (A B : DerivedCategory (_root_.SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf
        ((DCAG.SheafOfModules.ringedSite X.sheaf).over U).O))) :
    Nonempty ((overEquivMod X U).functor.mapDerivedCategory.obj
        (((RingedSite.derivedSheafHomBifunctor
          ((DCAG.SheafOfModules.ringedSite X.sheaf).over U)).obj (op A)).obj B) ≅
      ((derivedSheafHom U.toScheme.sheaf).obj
        (op ((overEquivMod X U).functor.mapDerivedCategory.obj A))).obj
          ((overEquivMod X U).functor.mapDerivedCategory.obj B)) ∧
      (IsIso (RingedSite.derivedSheafHomCounit
          ((DCAG.SheafOfModules.ringedSite X.sheaf).over U) A B) ↔
        IsIso (derivedSheafHomCounit U.toScheme.sheaf
          ((overEquivMod X U).functor.mapDerivedCategory.obj A)
          ((overEquivMod X U).functor.mapDerivedCategory.obj B))) :=
  CategoryTheory.InternalHomTransfer.exists_iso_and_isIso_iff_of_equivalence_of_natIso
    _ (derivedTensor U.toScheme.sheaf) (overEquivDerivedEquivalence X U)
    (overEquivDerivedTensorNatIso X U)
    (RingedSite.derivedSheafHomCounit ((DCAG.SheafOfModules.ringedSite X.sheaf).over U) A B)
    (RingedSite.tensorHomBijective_derivedSheafHomCounit _ A B)
    (derivedSheafHomCounit U.toScheme.sheaf _ _)
    (tensorHomBijective_derivedSheafHomCounit' U.toScheme.sheaf _ _)

/-- An object of the derived category of the slice site `Opens(X)/U` is invertible if the
corresponding object of `D(𝒪_U)` is. -/
theorem isInvertible_derivedTensorMonoidal_of_isInvertible_overEquiv
    (A : DerivedCategory (_root_.SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf
        ((DCAG.SheafOfModules.ringedSite X.sheaf).over U).O)))
    (hA : letI := DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal (openRingSheaf X U)
      MonoidalCategory.IsInvertible ((overEquivMod X U).functor.mapDerivedCategory.obj A)) :
    letI := RingedSite.derivedTensorMonoidal ((DCAG.SheafOfModules.ringedSite X.sheaf).over U)
    MonoidalCategory.IsInvertible A := by
  have h := isInvertible_of_isInvertible_overEquiv X U A hA
  exact @MonoidalCategory.isInvertible_of_tensorComparison_of_braided _ _
      (DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal (sliceRingSheaf X U)) _ _
      (RingedSite.derivedTensorMonoidal ((DCAG.SheafOfModules.ringedSite X.sheaf).over U))
      (RingedSite.derivedTensorSymmetric
        ((DCAG.SheafOfModules.ringedSite X.sheaf).over U)).toBraidedCategory
      (𝟭 _)
      (fun A B ↦ ((DCAG.SheafOfModules.DerivedMonoidal.derivedTensorMonoidalIso
        (sliceRingSheaf X U)
        (DCAG.SheafOfModules.DerivedTensorProduct.toRingedSiteDerivedTensorProduct.{u, u + 1}
          (DCAG.SheafOfModules.canonicalDerivedTensorProduct
            ((DCAG.SheafOfModules.ringedSite X.sheaf).over U)))).app A).app B)
      (DCAG.SheafOfModules.DerivedMonoidal.canonicalUnitIso (sliceRingSheaf X U)) A h

/-- An object of the derived category of the slice site `Opens(X)/U` is invertible if the
corresponding object of `D(𝒪_U)` is isomorphic to an invertible one. -/
theorem isInvertible_derivedTensorMonoidal_of_iso
    (A : DerivedCategory (_root_.SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf
        ((DCAG.SheafOfModules.ringedSite X.sheaf).over U).O)))
    {L : DerivedCategory (_root_.SheafOfModules.{u} (PullbackIsoTensor.modRingSheaf U.toScheme))}
    (hL : letI := DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal U.toScheme.sheaf
      MonoidalCategory.IsInvertible L)
    (e : (overEquivMod X U).functor.mapDerivedCategory.obj A ≅ L) :
    letI := RingedSite.derivedTensorMonoidal ((DCAG.SheafOfModules.ringedSite X.sheaf).over U)
    MonoidalCategory.IsInvertible A := by
  have h := @MonoidalCategory.isInvertible_of_iso _ _
    (DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal (openRingSheaf X U)) _ _ e.symm hL
  exact isInvertible_derivedTensorMonoidal_of_isInvertible_overEquiv X U A h

end DCAG.SheafOfModules.OverEquivTensor

namespace DCAG.SheafOfModules

/-- The evaluation morphism `R𝓗om(A, B) ⊗ᴸ A ⟶ B` at isomorphic pairs: for `A ≅ A'` and `B ≅ B'` in
`D(𝒪_X)`, `R𝓗om(A, B) ≅ R𝓗om(A', B')` and the evaluation morphism at `(A, B)` is an isomorphism
exactly when the one at `(A', B')` is. -/
theorem exists_iso_and_isIso_derivedSheafHomCounit_iff_of_iso {X : TopCat.{u}}
    (Rc : TopCat.Sheaf CommRingCat.{u} X)
    [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [(Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive]
    [∀ M, ((Tensor.sheafTensor.{u, u, u, u, u} Rc).obj M).Additive]
    [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ),
      HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor Rc) (ComplexShape.up ℤ)]
    {A A' B B' : DerivedCategory (StructureSheafModules Rc)} (a : A ≅ A') (b : B ≅ B') :
    Nonempty (((derivedSheafHom Rc).obj (op A)).obj B ≅ ((derivedSheafHom Rc).obj (op A')).obj B')
      ∧ (IsIso (derivedSheafHomCounit Rc A B) ↔ IsIso (derivedSheafHomCounit Rc A' B')) :=
  CategoryTheory.InternalHomTransfer.exists_iso_and_isIso_iff_of_iso (derivedTensor Rc) a b
    (derivedSheafHomCounit Rc A B) (tensorHomBijective_derivedSheafHomCounit' Rc A B)
    (derivedSheafHomCounit Rc A' B') (tensorHomBijective_derivedSheafHomCounit' Rc A' B')

end DCAG.SheafOfModules

namespace DCAG.Duality

/-- Let `V` be an affine open. An object of the derived category of the slice site over `V` is
invertible if the corresponding object of `D(𝒪_V)` is the pullback of an invertible object along
`V ≅ Spec Γ(X, V)`. -/
theorem isInvertible_derivedTensorMonoidal_of_iso_pullback
    {W : Scheme.{u}} (V : W.Opens) (hV : IsAffineOpen V)
    (M : DerivedCategory (StructureSheafModules (Spec Γ(W, V)).sheaf))
    (A : DerivedCategory (_root_.SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf
        ((DCAG.SheafOfModules.ringedSite W.sheaf).over V).O)))
    (hM : @MonoidalCategory.IsInvertible _ _
      (DerivedMonoidal.derivedMonoidal (Spec Γ(W, V)).sheaf) M)
    (t : (PullbackIsoTensor.pullbackEquivMod hV.isoSpec.hom).functor.mapDerivedCategory.obj M ≅
      (OverEquivTensor.overEquivMod W V).functor.mapDerivedCategory.obj A) :
    letI := RingedSite.derivedTensorMonoidal ((DCAG.SheafOfModules.ringedSite W.sheaf).over V)
    MonoidalCategory.IsInvertible A := by
  have hI₂ := PullbackIsoTensor.isInvertible_pullback hV.isoSpec.hom M hM
  exact OverEquivTensor.isInvertible_derivedTensorMonoidal_of_iso W V A hI₂ t.symm

/-- Let `V` be an affine open of `W` and `h : V ≅ Spec Γ(W, V)`. An isomorphism of `K` with the
restriction of `ω̃` along `h` gives one with the pullback `h^* ω̃`. -/
def isoPullbackDerivedTildeOfIsoRestrict {W : Scheme.{u}} {V : W.Opens} (hV : IsAffineOpen V)
    (ω : DerivedCategory (ModuleCat.{u} Γ(W, V))) {K : DerivedCategory V.toScheme.Modules}
    (i : K ≅ (tilde.functor Γ(W, V) ⋙
      Scheme.Modules.restrictFunctor hV.isoSpec.hom).mapDerivedCategory.obj ω) :
    K ≅ (PullbackIsoTensor.pullbackEquivMod hV.isoSpec.hom).functor.mapDerivedCategory.obj
      ((derivedTildeStructureSheafModules Γ(W, V)).obj ω) :=
  i ≪≫ (DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso (tilde.functor Γ(W, V))
      (Scheme.Modules.restrictFunctor hV.isoSpec.hom)).app ω ≪≫
    (PullbackIsoTensor.restrictFunctorDerivedIsoPullback hV.isoSpec.hom).app
      ((derivedTildeStructureSheafModules Γ(W, V)).obj ω)

/-- Let `V` be an affine open of `W` with `Γ(W, V)` Noetherian. If the restrictions of `K` and `K'`
to `V` are the complexes of sheaves associated to dualizing complexes over `Γ(W, V)`, then on the
slice site over `V` the evaluation morphism `R𝓗om(K|_V, K'|_V) ⊗ᴸ K|_V ⟶ K'|_V` is an isomorphism
and `R𝓗om(K|_V, K'|_V)` is invertible. -/
theorem isIso_derivedSheafHomCounit_restrictD_of_iso
    {W : Scheme.{u}} (V : W.Opens) (hV : IsAffineOpen V) [IsNoetherianRing Γ(W, V)]
    {ω ω' : DerivedCategory (ModuleCat.{u} Γ(W, V))}
    (hω : Dualizing.IsDualizingComplex ω) (hω' : Dualizing.IsDualizingComplex ω')
    (K K' : DerivedCategory W.Modules)
    (i : ((Scheme.Modules.overEquiv V).functor).mapDerivedCategory.obj
        ((SheafOfModules.overFunctor.{u} W.ringCatSheaf V).mapDerivedCategory.obj K) ≅
      (tilde.functor Γ(W, V) ⋙
        Scheme.Modules.restrictFunctor hV.isoSpec.hom).mapDerivedCategory.obj ω)
    (i' : ((Scheme.Modules.overEquiv V).functor).mapDerivedCategory.obj
        ((SheafOfModules.overFunctor.{u} W.ringCatSheaf V).mapDerivedCategory.obj K') ≅
      (tilde.functor Γ(W, V) ⋙
        Scheme.Modules.restrictFunctor hV.isoSpec.hom).mapDerivedCategory.obj ω') :
    IsIso (RingedSite.derivedSheafHomCounit ((ringedSite W.sheaf).over V)
        ((DCAG.Cohomology.SliceDerivedSheafHom.restrictD (ringedSite W.sheaf) V).obj K)
        ((DCAG.Cohomology.SliceDerivedSheafHom.restrictD (ringedSite W.sheaf) V).obj K')) ∧
      (letI := RingedSite.derivedTensorMonoidal ((ringedSite W.sheaf).over V);
        IsInvertible (((RingedSite.derivedSheafHomBifunctor ((ringedSite W.sheaf).over V)).obj
          (op ((DCAG.Cohomology.SliceDerivedSheafHom.restrictD (ringedSite W.sheaf) V).obj
            K))).obj
            ((DCAG.Cohomology.SliceDerivedSheafHom.restrictD (ringedSite W.sheaf) V).obj
              K'))) := by
  let a := isoPullbackDerivedTildeOfIsoRestrict hV ω i
  let a' := isoPullbackDerivedTildeOfIsoRestrict hV ω' i'
  have h₁ := PullbackIsoTensor.exists_iso_and_isIso_derivedSheafHomCounit_iff
    hV.isoSpec.hom ((derivedTildeStructureSheafModules Γ(W, V)).obj ω)
      ((derivedTildeStructureSheafModules Γ(W, V)).obj ω')
  have hS : IsIso (derivedSheafHomCounit (Spec Γ(W, V)).sheaf
      ((derivedTildeStructureSheafModules Γ(W, V)).obj ω)
      ((derivedTildeStructureSheafModules Γ(W, V)).obj ω')) :=
    isIso_derivedSheafHomCounit_derivedTilde_pair Γ(W, V) hω hω'
  have h₂ := exists_iso_and_isIso_derivedSheafHomCounit_iff_of_iso V.toScheme.sheaf a a'
  have h₃ := OverEquivTensor.exists_iso_and_isIso_derivedSheafHomCounit_iff W V
    ((DCAG.Cohomology.SliceDerivedSheafHom.restrictD (ringedSite W.sheaf) V).obj K)
    ((DCAG.Cohomology.SliceDerivedSheafHom.restrictD (ringedSite W.sheaf) V).obj K')
  refine ⟨h₃.2.2 (h₂.2.2 (h₁.2.1 hS)), ?_⟩
  exact isInvertible_derivedTensorMonoidal_of_iso_pullback V hV _ _
    (isInvertible_derivedMonoidal_derivedSheafHom_derivedTilde Γ(W, V) hω hω')
    (h₁.1.some ≪≫ h₂.1.some.symm ≪≫ h₃.1.some.symm)

/-- Let `W` be a locally Noetherian scheme, `V ⊆ W` an affine open and `K`, `K'` dualizing complexes
on `W`. On the slice site `Opens(W)/V` the evaluation morphism `R𝓗om(K|_V, K'|_V) ⊗ᴸ K|_V ⟶ K'|_V`
is an isomorphism, and `R𝓗om(K|_V, K'|_V)` is invertible. -/
theorem isIso_derivedSheafHomCounit_restrictD_of_isDualizingComplex
    {W : Scheme.{u}} [IsLocallyNoetherian W] (V : W.Opens) (hV : IsAffineOpen V)
    (K K' : DerivedCategory W.Modules)
    (hK : IsDualizingComplex K) (hK' : IsDualizingComplex K') :
    IsIso (RingedSite.derivedSheafHomCounit ((ringedSite W.sheaf).over V)
        ((DCAG.Cohomology.SliceDerivedSheafHom.restrictD (ringedSite W.sheaf) V).obj K)
        ((DCAG.Cohomology.SliceDerivedSheafHom.restrictD (ringedSite W.sheaf) V).obj K')) ∧
      (letI := RingedSite.derivedTensorMonoidal ((ringedSite W.sheaf).over V);
        IsInvertible (((RingedSite.derivedSheafHomBifunctor ((ringedSite W.sheaf).over V)).obj
          (op ((DCAG.Cohomology.SliceDerivedSheafHom.restrictD (ringedSite W.sheaf) V).obj
            K))).obj
            ((DCAG.Cohomology.SliceDerivedSheafHom.restrictD (ringedSite W.sheaf) V).obj
              K'))) := by
  have : IsNoetherianRing Γ(W, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  obtain ⟨ω, hω, ⟨i⟩⟩ := exists_isDualizingComplex_iso_overFunctor_of_isDualizingComplex V K hV hK
  obtain ⟨ω', hω', ⟨i'⟩⟩ :=
    exists_isDualizingComplex_iso_overFunctor_of_isDualizingComplex V K' hV hK'
  exact isIso_derivedSheafHomCounit_restrictD_of_iso V hV hω hω' K K' i i'

end DCAG.Duality

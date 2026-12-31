/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/QuasiCoherentDerivedPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePullbackComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.TwistedInverseImage.QuasiCoherentPullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.SpecFieldDerivedPullback
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.DerivedPullbackOfKFlat
public import SchemeTheory.Schemes.QuasiCoherent.Coherator.FlatPullback

/-!
# Quasi-coherence of the derived pullback

Let `f : X ⟶ Y` be a morphism of schemes. If `E` in `D(𝒪_Y)` has quasi-coherent cohomology, then so
has `Lf^* E` [Stacks, Tag 08DW], part (1). The statement is local on `X` and `Y`. For affine schemes
`E` is the image of a complex of modules, and `Lf^* E` is the image of its derived extension of
scalars.

## Main definitions

* `DCAG.Duality.derivedPullbackCompIso`: the isomorphism `Lf₁^* (Lf₂^* E) ≅ L(f₁ ≫ f₂)^* E`.
* `DCAG.Duality.homologyDerivedPullbackIso`: if the pullback along `f` is exact, then
  `f^* H^i(E) ≅ H^i(Lf^* E)`.
* `DCAG.Duality.quasiCoherentDerivedPullback'`: the functor `Lf^* : D_QCoh(𝒪_Y) ⥤ D_QCoh(𝒪_X)`.

## Main results

* `DCAG.Duality.isQuasicoherent_homology_derivedPullback_anyModel`: `Lf^*` preserves quasi-coherent
  cohomology, for arbitrary models of the derived categories.
* `DCAG.Duality.isQuasicoherent_homology_modulePullback_of_kFlat`: the statement for the pullback of
  a K-flat complex.

## References

* [Stacks Project, Tag 08DW](https://stacks.math.columbia.edu/tag/08DW)
* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
-/

-- The locally small models of the derived categories.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe w₁ w₂ w₃ u

namespace DCAG.DerivedPullback

/-! ### Quasi-coherence for arbitrary models -/

/-- The derived pullback along a morphism of schemes, for arbitrary models of the derived
categories. It is reducible, so that lemmas on the derived pullback apply to it. -/
private abbrev schemeDerivedPullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    [h₁ : HasDerivedCategory.{w₁} X.Modules] [h₂ : HasDerivedCategory.{w₂} Y.Modules] :
    DerivedCategory Y.Modules ⥤ DerivedCategory X.Modules :=
  @DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback _ _ f.toLRSHom.toShHom h₁ h₂
    (@DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.hasLeftDerivedFunctor_pullbackOnHomotopy
      _ _ _ h₁)

/-- The isomorphism `Lf₁^* (Lf₂^* E) ≅ L(f₁ ≫ f₂)^* E`, for arbitrary models. -/
private def schemeDerivedPullbackComp {X Y Z : Scheme.{u}} (f₁ : X ⟶ Y) (f₂ : Y ⟶ Z)
    [h₁ : HasDerivedCategory.{w₁} X.Modules] [h₂ : HasDerivedCategory.{w₂} Y.Modules]
    [h₃ : HasDerivedCategory.{w₃} Z.Modules] :
    schemeDerivedPullback f₂ ⋙ schemeDerivedPullback f₁ ≅ schemeDerivedPullback (f₁ ≫ f₂) :=
  @Composition.derivedPullbackCompIsoCanonical _ _ _ f₁.toLRSHom.toShHom f₂.toLRSHom.toShHom
    h₁ h₂ h₃

/-- If the pullback along `f` is exact, then `f^* H^i(E) ≅ H^i(Lf^* E)`, for arbitrary models. -/
private def schemeHomologyDerivedPullbackIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    [h₁ : HasDerivedCategory.{w₁} X.Modules] [h₂ : HasDerivedCategory.{w₂} Y.Modules]
    [hf : PreservesFiniteLimits (Scheme.Modules.pullback f)]
    (E : DerivedCategory Y.Modules) (i : ℤ) :
    (Scheme.Modules.pullback f).obj ((DerivedCategory.homologyFunctor Y.Modules i).obj E) ≅
      (DerivedCategory.homologyFunctor X.Modules i).obj ((schemeDerivedPullback f).obj E) :=
  have hf' : PreservesFiniteColimits (Scheme.Modules.pullback f) :=
    AlgebraicGeometry.preservesFiniteColimits_modulesPullback f
  let e : schemeDerivedPullback f ≅ (Scheme.Modules.pullback f).mapDerivedCategory :=
    @AlgebraicGeometry.SpecField.derivedPullbackMapDerivedIso _ _ f.toLRSHom.toShHom h₁ h₂ hf hf'
      (@DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.hasLeftDerivedFunctor_pullbackOnHomotopy
        _ _ _ h₁)
  derivedHomologyMapIso (Scheme.Modules.pullback f) E i ≪≫
    (DerivedCategory.homologyFunctor X.Modules i).mapIso (e.app E).symm

/-- Quasi-coherence of a cohomology sheaf is invariant under isomorphism. -/
private theorem isQuasicoherent_homology_of_iso {X : Scheme.{u}}
    [HasDerivedCategory.{w₁} X.Modules] {E E' : DerivedCategory X.Modules} (e : E ≅ E') (i : ℤ)
    (h : ((DerivedCategory.homologyFunctor X.Modules i).obj E').IsQuasicoherent) :
    ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    ((DerivedCategory.homologyFunctor X.Modules i).mapIso e).symm h

/-- Let `f` be an open immersion. If `H^i(E)` is quasi-coherent, then so is `H^i(Lf^* E)`. -/
private theorem isQuasicoherent_homology_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] [HasDerivedCategory.{w₁} X.Modules] [HasDerivedCategory.{w₂} Y.Modules]
    (E : DerivedCategory Y.Modules) (i : ℤ)
    (hE : ((DerivedCategory.homologyFunctor Y.Modules i).obj E).IsQuasicoherent) :
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((schemeDerivedPullback f).obj E)).IsQuasicoherent :=
  have : PreservesFiniteLimits (Scheme.Modules.pullback f) :=
    preservesFiniteLimits_of_natIso (Scheme.Modules.restrictFunctorIsoPullback f)
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (schemeHomologyDerivedPullbackIso f E i) (DCAG.Modules.isQuasicoherent_pullback f _ hE)

/-- The derived pullback along `Spec φ` preserves quasi-coherent cohomology. -/
private theorem isQuasicoherent_homology_specMap {R S : CommRingCat.{u}} (φ : R ⟶ S)
    [HasDerivedCategory.{w₁} (Spec S).Modules] [HasDerivedCategory.{w₂} (Spec R).Modules]
    (E : DerivedCategory (Spec R).Modules)
    (hE : ∀ n : ℤ, ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj E).IsQuasicoherent)
    (i : ℤ) :
    ((DerivedCategory.homologyFunctor (Spec S).Modules i).obj
      ((schemeDerivedPullback (Spec.map φ)).obj E)).IsQuasicoherent := by
  obtain ⟨M, ⟨e⟩⟩ := exists_iso_tilde_mapDerivedCategory R E hE
  exact isQuasicoherent_homology_of_iso
    ((specDerivedPullback φ).mapIso e.symm ≪≫ (affinePullbackComparison R S φ).app M) i
    (isQuasicoherent_homology_mapDerivedCategory_obj S _ i)

/-- The derived pullback along a morphism of affine schemes preserves quasi-coherent cohomology. -/
private theorem isQuasicoherent_homology_of_isAffine {A B : Scheme.{u}} [IsAffine A] [IsAffine B]
    (g : A ⟶ B) [HasDerivedCategory.{w₁} A.Modules] [HasDerivedCategory.{w₂} B.Modules]
    (E : DerivedCategory B.Modules)
    (hE : ∀ n : ℤ, ((DerivedCategory.homologyFunctor B.Modules n).obj E).IsQuasicoherent)
    (i : ℤ) :
    ((DerivedCategory.homologyFunctor A.Modules i).obj
      ((schemeDerivedPullback g).obj E)).IsQuasicoherent := by
  let : HasDerivedCategory (Spec Γ(A, ⊤)).Modules := HasDerivedCategory.standard _
  let : HasDerivedCategory (Spec Γ(B, ⊤)).Modules := HasDerivedCategory.standard _
  have hg : A.isoSpec.hom ≫ Spec.map g.appTop ≫ B.isoSpec.inv = g := by
    rw [← Category.assoc, Scheme.isoSpec_hom_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [← hg]
  exact isQuasicoherent_homology_of_iso
    (((schemeDerivedPullbackComp A.isoSpec.hom (Spec.map g.appTop ≫ B.isoSpec.inv)).app E).symm ≪≫
      (schemeDerivedPullback A.isoSpec.hom).mapIso
        ((schemeDerivedPullbackComp (Spec.map g.appTop) B.isoSpec.inv).app E).symm) i
    (isQuasicoherent_homology_of_isOpenImmersion _ _ i
      (isQuasicoherent_homology_specMap g.appTop _
        (fun n ↦ isQuasicoherent_homology_of_isOpenImmersion _ E n (hE n)) i))

/-- Let `U ⊆ f⁻¹(V)` be affine opens. Then `H^i(Lf^* E)|_U` is quasi-coherent if `E` has
quasi-coherent cohomology. -/
private theorem isQuasicoherent_restrict_homology_of_isAffineOpen {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasDerivedCategory.{w₁} X.Modules] [HasDerivedCategory.{w₂} Y.Modules]
    (E : DerivedCategory Y.Modules)
    (hE : ∀ n : ℤ, ((DerivedCategory.homologyFunctor Y.Modules n).obj E).IsQuasicoherent)
    {U : X.Opens} (hU : IsAffineOpen U) {V : Y.Opens} (hV : IsAffineOpen V)
    (hUV : U ≤ f ⁻¹ᵁ V) (i : ℤ) :
    (((DerivedCategory.homologyFunctor X.Modules i).obj
      ((schemeDerivedPullback f).obj E)).restrict U.ι).IsQuasicoherent := by
  let : HasDerivedCategory U.toScheme.Modules := HasDerivedCategory.standard _
  let : HasDerivedCategory V.toScheme.Modules := HasDerivedCategory.standard _
  have : IsAffine U.toScheme := hU
  have : IsAffine V.toScheme := hV
  have : PreservesFiniteLimits (Scheme.Modules.pullback U.ι) :=
    preservesFiniteLimits_of_natIso (Scheme.Modules.restrictFunctorIsoPullback U.ι)
  have e : (schemeDerivedPullback U.ι).obj ((schemeDerivedPullback f).obj E) ≅
      (schemeDerivedPullback (f.resLE V U hUV)).obj ((schemeDerivedPullback V.ι).obj E) :=
    (schemeDerivedPullbackComp U.ι f).app E ≪≫
      eqToIso (by rw [Scheme.Hom.resLE_comp_ι f hUV]) ≪≫
      ((schemeDerivedPullbackComp (f.resLE V U hUV) V.ι).app E).symm
  exact (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).prop_of_iso
    ((schemeHomologyDerivedPullbackIso U.ι _ i).symm ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app _).symm)
    (isQuasicoherent_homology_of_iso e i (isQuasicoherent_homology_of_isAffine _ _
      (fun n ↦ isQuasicoherent_homology_of_isOpenImmersion V.ι E n (hE n)) i))

/-- The derived pullback along a morphism of schemes preserves quasi-coherent cohomology. -/
private theorem isQuasicoherent_homology {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasDerivedCategory.{w₁} X.Modules] [HasDerivedCategory.{w₂} Y.Modules]
    (E : DerivedCategory Y.Modules)
    (hE : ∀ n : ℤ, ((DerivedCategory.homologyFunctor Y.Modules n).obj E).IsQuasicoherent) (i : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((schemeDerivedPullback f).obj E)).IsQuasicoherent := by
  refine DCAG.AlgebraicGeometry.AffinePushforward.isQuasicoherent_of_presentations _ _
    (X.isBasis_affineOpens.isOpenCover_mem_and_le
      ((Y.isBasis_affineOpens).isOpenCover.comap f.base.hom)) (fun W ↦ ?_)
  obtain ⟨⟨U, V⟩, hU, hUV⟩ := W
  have := isQuasicoherent_restrict_homology_of_isAffineOpen f E hE hU V.2 hUV i
  exact (DCAG.AlgebraicGeometry.AffinePushforward.nonempty_presentation_of_isoSpec
    (IsAffineOpen.isoSpec hU) _).some

end DCAG.DerivedPullback

namespace DCAG.Duality

open DCAG.DerivedPullback

/-! ### Composition and exact pullback -/

/-- The isomorphism `Lf₁^* (Lf₂^* E) ≅ L(f₁ ≫ f₂)^* E`. -/
def derivedPullbackCompIso {X Y Z : Scheme.{u}} (f₁ : X ⟶ Y) (f₂ : Y ⟶ Z) :
    derivedPullback f₂ ⋙ derivedPullback f₁ ≅ derivedPullback (f₁ ≫ f₂) :=
  Composition.derivedPullbackCompIsoCanonical f₁.toLRSHom.toShHom f₂.toLRSHom.toShHom

/-- If the pullback along `f` is exact, then the derived pullback is the pullback of complexes. -/
def derivedPullbackMapDerivedIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    [PreservesFiniteLimits (Scheme.Modules.pullback f)]
    [PreservesFiniteColimits (Scheme.Modules.pullback f)] :
    derivedPullback f ≅ (Scheme.Modules.pullback f).mapDerivedCategory :=
  have : PreservesFiniteLimits (modulePullback f.toLRSHom.toShHom) :=
    inferInstanceAs (PreservesFiniteLimits (Scheme.Modules.pullback f))
  have : PreservesFiniteColimits (modulePullback f.toLRSHom.toShHom) :=
    preservesFiniteColimits_modulePullback _
  AlgebraicGeometry.SpecField.derivedPullbackMapDerivedIso f.toLRSHom.toShHom

/-- If the pullback along `f` is exact, then `f^* H^i(E) ≅ H^i(Lf^* E)`. -/
def homologyDerivedPullbackIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    [PreservesFiniteLimits (Scheme.Modules.pullback f)]
    (E : DerivedCategory Y.Modules) (i : ℤ) :
    (Scheme.Modules.pullback f).obj ((DerivedCategory.homologyFunctor Y.Modules i).obj E) ≅
      (DerivedCategory.homologyFunctor X.Modules i).obj ((derivedPullback f).obj E) :=
  have : PreservesFiniteColimits (Scheme.Modules.pullback f) :=
    AlgebraicGeometry.preservesFiniteColimits_modulesPullback f
  derivedHomologyMapIso (Scheme.Modules.pullback f) E i ≪≫
    (DerivedCategory.homologyFunctor X.Modules i).mapIso
      ((derivedPullbackMapDerivedIso f).app E).symm

/-! ### Preservation of quasi-coherent cohomology -/

/-- The derived pullback along a morphism of schemes preserves quasi-coherent cohomology. The
derived categories are given by arbitrary models. -/
@[stacks 08DW "part (1) at an arbitrary model of the two derived categories"]
theorem isQuasicoherent_homology_derivedPullback_anyModel {X Y : Scheme.{u}} (f : X ⟶ Y)
    [h₁ : HasDerivedCategory.{w₁} (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))]
    [h₂ : HasDerivedCategory.{w₂} (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))]
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)))
    (hE : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) j).obj E).IsQuasicoherent) (i : ℤ) :
    ((DerivedCategory.homologyFunctor (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
        i).obj
      ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
        f.toLRSHom.toShHom).obj E)).IsQuasicoherent :=
  @isQuasicoherent_homology X Y f h₁ h₂ E hE i

/-- The derived pullback along a morphism of schemes sends `D_QCoh(𝒪_Y)` to `D_QCoh(𝒪_X)`. -/
@[stacks 08DW "part (1): derived pullback preserves quasi-coherence of cohomology"]
theorem isQuasicoherent_homology_derivedPullback' {X Y : Scheme.{u}} (f : X ⟶ Y)
    (K : quasiCoherentDerivedCategory Y) (i : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((derivedPullback f).obj K.obj)).IsQuasicoherent :=
  isQuasicoherent_homology_derivedPullback_anyModel f K.obj K.property i

/-- The derived pullback `D_QCoh(𝒪_Y) ⥤ D_QCoh(𝒪_X)` along a morphism of schemes. It is reducible,
so that lemmas on `quasiCoherentDerivedPullback` apply to it. -/
@[stacks 08DW "part (1): the restriction D_QCoh(𝒪_Y) ⥤ D_QCoh(𝒪_X) of derived pullback"]
abbrev quasiCoherentDerivedPullback' {X Y : Scheme.{u}} (f : X ⟶ Y) :
    quasiCoherentDerivedCategory Y ⥤ quasiCoherentDerivedCategory X :=
  quasiCoherentDerivedPullback f (isQuasicoherent_homology_derivedPullback' f)

/-- Let `P` be a K-flat complex of `𝒪_Y`-modules with quasi-coherent cohomology. Then the complex
`f^* P` has quasi-coherent cohomology. -/
theorem isQuasicoherent_homology_modulePullback_of_kFlat {X Y : Scheme.{u}} (f : X ⟶ Y)
    (P : CochainComplex (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) ℤ)
    (hP : DCAG.Cohomology.KFlatDerivedPullback.KFlatComplex Y.toRingedSpace P)
    (hPq : ∀ j : ℤ, (P.homology j).IsQuasicoherent) (i : ℤ) :
    ((((modulePullback f.toLRSHom.toShHom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P).homology i).IsQuasicoherent := by
  have hQ : ∀ j : ℤ, ((DerivedCategory.homologyFunctor Y.Modules j).obj
      (DerivedCategory.Q.obj P)).IsQuasicoherent := fun j ↦
    (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
      ((DerivedCategory.homologyFunctorFactors Y.Modules j).app P).symm (hPq j)
  refine (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    ((DerivedCategory.homologyFunctorFactors X.Modules i).app _) ?_
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    ((DerivedCategory.homologyFunctor X.Modules i).mapIso
      (DCAG.Cohomology.derivedPullbackIsoPullbackOfKFlat f.toLRSHom.toShHom P hP))
    (isQuasicoherent_homology_derivedPullback_anyModel f _ hQ i)

end DCAG.Duality

add_to_stacks 08DW "part (2): the affine comparison square Lf^*(M̃^•) ≅ (S ⊗ᴸ_R M^•)~"
  AlgebraicGeometry.affinePullbackComparison

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/QuasiCoherentDerivedTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedTensor
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.SpecFieldDerivedPullback
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.TensorProductCompatibility
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Preliminaries.MoreOnAlgebra.KFlat.ChosenResolution
public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import SchemeTheory.Descent.QuasiCoherent.TopologyComparison
public import SchemeTheory.Descent.QuasiCoherent.Zariski
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.FinerTopologies
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion
import Preliminaries.Tags.StacksAttribute

/-!
# The derived tensor product of complexes with quasi-coherent cohomology

Let `X` be a scheme.  The full subcategory `D_QCoh(𝒪_X)` of `D(𝒪_X)` of the objects with
quasi-coherent cohomology is closed under the derived tensor product ([Stacks, Tag 08DX], part (1)).
On `Spec R`, the derived tensor product of `P̃` and `P̃'`, for K-flat complexes `P` and `P'` of
`R`-modules, is `(Tot(P ⊗_R P'))~`.

## Main definitions

* `DCAG.Duality.derivedTensor`: the derived tensor product on `D(𝒪_X)`.
* `DCAG.Duality.derivedTensorIsoQTensorComplex`: on K-flat representatives it is the total tensor
  complex.
* `DCAG.Duality.derivedTensorDerivedTildeIsoOfKFlat`: the isomorphism
  `P̃ ⊗ᴸ P̃' ≅ (Tot(P ⊗_R P'))~`.
* `DCAG.Duality.pullbackHomologyDerivedTensorIso`: the isomorphism
  `g^*H^i(Tot(P ⊗ Q)) ≅ H^i(g^*P ⊗ᴸ g^*Q)` for an open immersion `g`.
* `DCAG.Duality.quasiCoherentDerivedTensor`: the derived tensor product on `D_QCoh(𝒪_X)`.

## Main results

* `DCAG.Duality.isQuasicoherent_homology_derivedTensor`: for `K` and `L` in `D_QCoh(𝒪_X)`, the
  cohomology of `K ⊗ᴸ L` is quasi-coherent.

## Implementation notes

The derived categories are the locally small ones.  The categories `X.Modules` and
`DCAG.DerivedTensor.RingedSite.Modules X.sheaf` are equal by definition, but instance search does
not see it.  Complexes are in the second category, and `DerivedCategory.Q.obj P` has a type
ascription where an object of `DerivedCategory X.Modules` is meant.

## References

* [Stacks Project, Tag 08DX](https://stacks.math.columbia.edu/tag/08DX)
* [Stacks Project, Tag 01BE](https://stacks.math.columbia.edu/tag/01BE)
* [Stacks Project, Tag 06YH](https://stacks.math.columbia.edu/tag/06YH)
* [Stacks Project, Tag 06YN](https://stacks.math.columbia.edu/tag/06YN)
* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
* [Stacks Project, Tag 06YM](https://stacks.math.columbia.edu/tag/06YM)
* [Stacks Project, Tag 06YC](https://stacks.math.columbia.edu/tag/06YC)
-/

-- The locally small models of derived categories, which are not global instances.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe w u

namespace DCAG.Duality

/-! ### The derived tensor product on a scheme -/

/-- **The derived tensor product `⊗ᴸ_{𝒪_X}` on `D(𝒪_X)`** for a scheme `X`
([Stacks, Tag 06YH]). -/
abbrev derivedTensor (X : Scheme.{u}) :
    DerivedCategory X.Modules ⥤ DerivedCategory X.Modules ⥤ DerivedCategory X.Modules :=
  (DCAG.Cohomology.TorAmplitude.derTensor X.toRingedSpace).tensor

/-- The cochain complexes of `𝒪_X`-modules, in the form of the category of `𝒪_X`-modules on which
the tensor product is defined. -/
abbrev TensorComplex (X : Scheme.{u}) : Type (u + 1) :=
  CochainComplex (DCAG.DerivedTensor.RingedSite.Modules X.sheaf) ℤ

/-- **K-flatness of a complex of `𝒪_X`-modules** ([Stacks, Tag 06YN]): the total tensor complex
`Tot(G ⊗_{𝒪_X} P)` is acyclic for every acyclic complex `G` of `𝒪_X`-modules. -/
abbrev KFlatComplex {X : Scheme.{u}} (P : TensorComplex X) : Prop :=
  CochainComplex.KFlatBifunctor.KFlat (DCAG.SheafOfModules.Tensor.sheafTensor X.sheaf) P

/-- `Tot(P ⊗_{𝒪_X} Q)`, the total tensor complex of two complexes of `𝒪_X`-modules
([Stacks, Tag 06YM]). -/
abbrev totalTensorComplex {X : Scheme.{u}} (P Q : TensorComplex X) : TensorComplex X :=
  ((DCAG.SheafOfModules.Tensor.tensorComplex X.sheaf).obj P).obj Q

/-- **Derived sheafification `D(R) ⥤ D(𝒪_{Spec R})`**: the derived functor of the exact functor
`M ↦ M̃`. -/
abbrev derivedTildeFunctor (R : CommRingCat.{u}) :
    DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (Spec R).Modules :=
  (tilde.functor R).mapDerivedCategory

/-! ### K-flat representatives -/

/-- **Every object of `D(𝒪_X)` is represented by a K-flat complex** ([Stacks, Tag 06YS]). -/
theorem exists_kFlatComplex_iso (X : Scheme.{u}) (E : DerivedCategory X.Modules) :
    ∃ P : TensorComplex X, KFlatComplex P ∧
      Nonempty ((DerivedCategory.Q.obj P : DerivedCategory X.Modules) ≅ E) := by
  obtain ⟨P, p, hP, hp⟩ := DCAG.DerivedTensor.RingedSite.exists_kFlat_quasiIso X.sheaf
    (DerivedCategory.Q.objPreimage E)
  have hiso := (DerivedCategory.isIso_Q_map_iff_quasiIso
    (C := DCAG.DerivedTensor.RingedSite.Modules X.sheaf) p).2 hp
  exact ⟨P, hP, ⟨@asIso _ _ _ _ (DerivedCategory.Q.map p) hiso ≪≫
    DerivedCategory.Q.objObjPreimageIso E⟩⟩

/-- **On K-flat representatives the derived tensor product is the total tensor complex**: if the
K-flat complexes `P` and `Q` represent `E` and `F` in `D(𝒪_X)`, then
`E ⊗ᴸ_{𝒪_X} F ≅ Tot(P ⊗_{𝒪_X} Q)`. -/
def derivedTensorIsoQTensorComplex (X : Scheme.{u}) (E F : DerivedCategory X.Modules)
    (P Q : TensorComplex X) (hP : KFlatComplex P) (hQ : KFlatComplex Q)
    (eP : (DerivedCategory.Q.obj P : DerivedCategory X.Modules) ≅ E)
    (eQ : (DerivedCategory.Q.obj Q : DerivedCategory X.Modules) ≅ F) :
    ((derivedTensor X).obj E).obj F ≅
      (DerivedCategory.Q.obj (totalTensorComplex P Q) : DerivedCategory X.Modules) :=
  (((derivedTensor X).mapIso eP).app F).symm ≪≫
    ((derivedTensor X).obj (DerivedCategory.Q.obj P)).mapIso eQ.symm ≪≫
    (DCAG.Cohomology.TorAmplitude.derTensor X.toRingedSpace).comparison P Q hP hQ

/-! ### Locality over the affine open cover -/

/-- **Quasi-coherence is local** ([Stacks, Tag 01BE]): an `𝒪_X`-module whose restriction along
every open immersion `Spec R ⟶ X` is quasi-coherent is quasi-coherent. -/
theorem isQuasicoherent_of_restrict_spec (X : Scheme.{u}) (M : X.Modules)
    (h : ∀ (R : CommRingCat.{u}) (g : Spec R ⟶ X) [IsOpenImmersion g],
      ((Scheme.Modules.restrictFunctor g).obj M).IsQuasicoherent) :
    M.IsQuasicoherent := by
  refine DCAG.Modules.isQuasicoherent_of_restrict M
    (fun i : X.affineOpenCover.I₀ ↦ (X.affineOpenCover.f i).opensRange)
    X.affineOpenCover.openCover.iSup_opensRange fun i ↦ ?_
  have hg : ((Scheme.Modules.restrictFunctor (X.affineOpenCover.f i)).obj M).IsQuasicoherent :=
    h _ (X.affineOpenCover.f i)
  have hres : (((Scheme.Modules.restrictFunctor (X.affineOpenCover.f i)).obj M).restrict
      (X.affineOpenCover.f i).isoOpensRange.inv).IsQuasicoherent := inferInstance
  exact DCAG.Descent.isQuasicoherent_of_iso
    (((Scheme.Modules.restrictFunctorComp (X.affineOpenCover.f i).isoOpensRange.inv
        (X.affineOpenCover.f i)).symm ≪≫
      Scheme.Modules.restrictFunctorCongr
        (X.affineOpenCover.f i).isoOpensRange_inv_comp).app M) hres

/-! ### The affine case -/

/-- The isomorphism `A ⊗ᴸ B ≅ A' ⊗ᴸ B'` given by isomorphisms `A ≅ A'` and `B ≅ B'`. -/
private def tensorIsoCongr {X : Scheme.{u}} {A A' B B' : DerivedCategory X.Modules}
    (e : A ≅ A') (e' : B ≅ B') :
    ((derivedTensor X).obj A).obj B ≅ ((derivedTensor X).obj A').obj B' :=
  ((derivedTensor X).mapIso e).app B ≪≫ ((derivedTensor X).obj A').mapIso e'

/-! ### Derived sheafification and the derived tensor product on an affine scheme -/

/-- **Every object of `D(R)` is represented by a K-flat complex of `R`-modules.** -/
theorem exists_kFlat_module_complex_iso (R : CommRingCat.{u})
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (M : DerivedCategory (ModuleCat.{u} R)) :
    ∃ P : CochainComplex (ModuleCat.{u} R) ℤ, CochainComplex.KFlat.{u, u} P ∧
      Nonempty ((DerivedCategory.Q.obj P : DerivedCategory (ModuleCat.{u} R)) ≅ M) :=
  let res := CochainComplex.KFlat.chosenResolution.{u, u} (DerivedCategory.Q.objPreimage M)
  have := res.quasiIso
  ⟨res.complex, res.kFlat,
    ⟨asIso (DerivedCategory.Q.map res.π) ≪≫ DerivedCategory.Q.objObjPreimageIso M⟩⟩

/-- **`P̃ ⊗ᴸ_{𝒪_{Spec R}} P̃' ≅ (Tot(P ⊗_R P'))~`** for K-flat complexes `P` and `P'` of
`R`-modules.  See also [Stacks, Tag 08DX], part (2). -/
def derivedTensorDerivedTildeIsoOfKFlat (R : CommRingCat.{u})
    (P P' : CochainComplex (ModuleCat.{u} R) ℤ)
    (hP : CochainComplex.KFlat.{u, u} P) (hP' : CochainComplex.KFlat.{u, u} P') :
    ((derivedTensor (Spec R)).obj
          ((derivedTildeFunctor R).obj (DerivedCategory.Q.obj P))).obj
        ((derivedTildeFunctor R).obj (DerivedCategory.Q.obj P')) ≅
      (derivedTildeFunctor R).obj (DerivedCategory.Q.obj (P ⊗ P')) :=
  ((derivedTensor (Spec R)).mapIso
      ((tilde.functor R).mapDerivedCategoryFactors.app P)).app _ ≪≫
    ((derivedTensor (Spec R)).obj
        (DerivedCategory.Q.obj (tildeComplexMod P))).mapIso
      ((tilde.functor R).mapDerivedCategoryFactors.app P') ≪≫
    (DCAG.Cohomology.TorAmplitude.derTensor (Spec R).toRingedSpace).comparison _ _
      (kFlat_tilde P hP) (kFlat_tilde P' hP') ≪≫
    DerivedCategory.Q.mapIso (affineTensorComplexIso R P P').1.symm ≪≫
    ((tilde.functor R).mapDerivedCategoryFactors.app (P ⊗ P')).symm

/-- **The derived tensor product of two derived sheafifications is a derived sheafification**: for
`M` and `N` in `D(R)` there is an object `W` of `D(R)` with `M̃ ⊗ᴸ_{𝒪_{Spec R}} Ñ ≅ W̃`. -/
theorem exists_iso_derivedTilde_derivedTensor (R : CommRingCat.{u})
    (M N : DerivedCategory (ModuleCat.{u} R)) :
    ∃ W : DerivedCategory (ModuleCat.{u} R),
      Nonempty ((((derivedTensor (Spec R)).obj ((derivedTildeFunctor R).obj M)).obj
        ((derivedTildeFunctor R).obj N)) ≅ (derivedTildeFunctor R).obj W) := by
  obtain ⟨P, hP, ⟨eP⟩⟩ := exists_kFlat_module_complex_iso R M
  obtain ⟨P', hP', ⟨eP'⟩⟩ := exists_kFlat_module_complex_iso R N
  refine ⟨DerivedCategory.Q.obj (P ⊗ P'), ⟨?_⟩⟩
  exact tensorIsoCongr ((derivedTildeFunctor R).mapIso eP.symm)
      ((derivedTildeFunctor R).mapIso eP'.symm) ≪≫
    derivedTensorDerivedTildeIsoOfKFlat R P P' hP hP'

/-- **The affine case of [Stacks, Tag 08DX], part (1)**: for `K` and `L` in
`D_QCoh(𝒪_{Spec R})`, the cohomology of `K ⊗ᴸ L` is quasi-coherent. -/
theorem isQuasicoherent_homology_derivedTensor_spec (R : CommRingCat.{u})
    (K L : quasiCoherentDerivedCategory (Spec R)) (i : ℤ) :
    ((DerivedCategory.homologyFunctor (Spec R).Modules i).obj
      (((derivedTensor (Spec R)).obj K.obj).obj L.obj)).IsQuasicoherent := by
  have key : ∀ K : quasiCoherentDerivedCategory (Spec R),
      ∃ M, Nonempty ((derivedTildeFunctor R).obj M ≅ K.obj) := fun K ↦ by
    obtain ⟨M, ⟨eM⟩⟩ := Functor.EssSurj.mem_essImage (F := derivedTilde R) K
    exact ⟨M, ⟨((derivedTildeCompι R).app M).symm ≪≫
      (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
        (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).ι.mapIso eM⟩⟩
  obtain ⟨M, ⟨eK⟩⟩ := key K
  obtain ⟨N, ⟨eL⟩⟩ := key L
  obtain ⟨W, ⟨eW⟩⟩ := exists_iso_derivedTilde_derivedTensor R M N
  have e : ((derivedTensor (Spec R)).obj K.obj).obj L.obj ≅ (derivedTildeFunctor R).obj W :=
    tensorIsoCongr eK.symm eL.symm ≪≫ eW
  exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
    ((DerivedCategory.homologyFunctor (Spec R).Modules i).mapIso e).symm
    (isQuasicoherent_homology_mapDerivedCategory_obj R W i)

/-! ### Restriction along an open immersion -/

section Restriction

variable {X Y : Scheme.{u}} (g : X ⟶ Y) [IsOpenImmersion g]

/-- The degreewise pullback of a complex of `𝒪_Y`-modules along `g : X ⟶ Y`. -/
abbrev pullbackComplex (P : TensorComplex Y) : TensorComplex X :=
  ((DCAG.KFlat.modulePullback g.toLRSHom.toShHom).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj P

/-- Pullback along an open immersion is left exact. -/
instance preservesFiniteLimits_schemeModulesPullback_of_isOpenImmersion :
    PreservesFiniteLimits (Scheme.Modules.pullback g) :=
  preservesFiniteLimits_of_natIso (Scheme.Modules.restrictFunctorIsoPullback g)

omit [IsOpenImmersion g] in
/-- Pullback of sheaves of modules along a morphism of schemes is right exact.  See also
[EGA, 0, 5.1.4]. -/
instance preservesFiniteColimits_schemeModulesPullback :
    PreservesFiniteColimits (Scheme.Modules.pullback g) :=
  have h : PreservesFiniteColimits
      (RingedSpaceModuleAdjunction.modulePullback g.toLRSHom.toShHom) :=
    RingedSpaceModuleAdjunction.preservesFiniteColimits_modulePullback _
  h

/-- **Pullback along an open immersion commutes with cohomology**: `g^*H^i(C) ≅ H^i(g^*C)` for a
complex `C` of `𝒪_Y`-modules. -/
def pullbackHomologyQIso (C : TensorComplex Y) (i : ℤ) :
    (Scheme.Modules.pullback g).obj
        ((DerivedCategory.homologyFunctor Y.Modules i).obj (DerivedCategory.Q.obj C)) ≅
      (DerivedCategory.homologyFunctor X.Modules i).obj
        (DerivedCategory.Q.obj (pullbackComplex g C)) :=
  derivedHomologyMapIso (Scheme.Modules.pullback g) (DerivedCategory.Q.obj C) i ≪≫
    (DerivedCategory.homologyFunctor X.Modules i).mapIso
      ((Scheme.Modules.pullback g).mapDerivedCategoryFactors.app C)

omit [IsOpenImmersion g] in
/-- **The degreewise pullback of a K-flat complex is K-flat** ([Stacks, Tag 06YC]). -/
theorem kFlatComplex_pullbackComplex {P : TensorComplex Y} (hP : KFlatComplex P) :
    KFlatComplex (pullbackComplex g P) :=
  DCAG.SheafOfModules.KFlatPullback.kFlat_modulePullback g.toLRSHom.toShHom P hP

/-- For K-flat complexes `P` and `Q` of `𝒪_Y`-modules and an open immersion `g : X ⟶ Y`,
`g^*H^i(Tot(P ⊗_{𝒪_Y} Q)) ≅ H^i(g^*P ⊗ᴸ_{𝒪_X} g^*Q)`. -/
def pullbackHomologyDerivedTensorIso (P Q : TensorComplex Y)
    (hP : KFlatComplex P) (hQ : KFlatComplex Q) (i : ℤ) :
    (Scheme.Modules.pullback g).obj
        ((DerivedCategory.homologyFunctor Y.Modules i).obj
          (DerivedCategory.Q.obj (totalTensorComplex P Q))) ≅
      (DerivedCategory.homologyFunctor X.Modules i).obj
        (((derivedTensor X).obj (DerivedCategory.Q.obj (pullbackComplex g P))).obj
          (DerivedCategory.Q.obj (pullbackComplex g Q))) :=
  pullbackHomologyQIso g (totalTensorComplex P Q) i ≪≫
    (DerivedCategory.homologyFunctor X.Modules i).mapIso
      (DerivedCategory.Q.mapIso
        (DCAG.Cohomology.DerivedPullbackTensor.pullbackTensorComplexIsoOfIsIso
          g.toLRSHom.toShHom P Q)) ≪≫
    (DerivedCategory.homologyFunctor X.Modules i).mapIso
      ((DCAG.Cohomology.TorAmplitude.derTensor X.toRingedSpace).comparison
        (pullbackComplex g P) (pullbackComplex g Q)
        (kFlatComplex_pullbackComplex g hP) (kFlatComplex_pullbackComplex g hQ)).symm

/-- For an open immersion `g : X ⟶ Y` and a complex `P` representing an object of `D_QCoh(𝒪_Y)`,
the cohomology of `g^*P` is quasi-coherent. -/
theorem isQuasicoherent_homology_Q_pullbackComplex (P : TensorComplex Y)
    (E : DerivedCategory Y.Modules)
    (eP : (DerivedCategory.Q.obj P : DerivedCategory Y.Modules) ≅ E)
    (hE : ∀ j : ℤ, ((DerivedCategory.homologyFunctor Y.Modules j).obj E).IsQuasicoherent)
    (j : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules j).obj
      (DerivedCategory.Q.obj (pullbackComplex g P))).IsQuasicoherent :=
  have hP : ((DerivedCategory.homologyFunctor Y.Modules j).obj
      (DerivedCategory.Q.obj P)).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
      ((DerivedCategory.homologyFunctor Y.Modules j).mapIso eP).symm (hE j)
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (pullbackHomologyQIso g P j) (DCAG.Modules.isQuasicoherent_pullback g _ hP)

end Restriction

/-! ### The derived tensor product on `D_QCoh` -/

/-- **`D_QCoh(𝒪_X)` is closed under the derived tensor product** ([Stacks, Tag 08DX], part (1)):
for `K` and `L` in `D_QCoh(𝒪_X)`, the cohomology of `K ⊗ᴸ_{𝒪_X} L` is quasi-coherent. -/
@[stacks 08DX "part (1)"]
theorem isQuasicoherent_homology_derivedTensor (X : Scheme.{u})
    (K L : quasiCoherentDerivedCategory X) (i : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      (((derivedTensor X).obj K.obj).obj L.obj)).IsQuasicoherent := by
  obtain ⟨P, hP, ⟨eP⟩⟩ := exists_kFlatComplex_iso X K.obj
  obtain ⟨Q, hQ, ⟨eQ⟩⟩ := exists_kFlatComplex_iso X L.obj
  refine (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    ((DerivedCategory.homologyFunctor X.Modules i).mapIso
      (derivedTensorIsoQTensorComplex X K.obj L.obj P Q hP hQ eP eQ)).symm ?_
  refine isQuasicoherent_of_restrict_spec X _ fun R g _ ↦ ?_
  refine (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
    ((Scheme.Modules.restrictFunctorIsoPullback g).app _).symm ?_
  exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
    (pullbackHomologyDerivedTensorIso g P Q hP hQ i).symm
    (isQuasicoherent_homology_derivedTensor_spec R
      ⟨DerivedCategory.Q.obj (pullbackComplex g P),
        isQuasicoherent_homology_Q_pullbackComplex g P K.obj eP K.property⟩
      ⟨DerivedCategory.Q.obj (pullbackComplex g Q),
        isQuasicoherent_homology_Q_pullbackComplex g Q L.obj eQ L.property⟩ i)

/-- **The derived tensor product `D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_X)`.**  See also
[Stacks, Tag 08DX], part (1). -/
def quasiCoherentDerivedTensor (X : Scheme.{u}) :
    quasiCoherentDerivedCategory X ⥤ quasiCoherentDerivedCategory X ⥤
      quasiCoherentDerivedCategory X :=
  Functor.curryObj (ObjectProperty.lift
    (DerivedCategoryB.derivedCategoryB (A := X.Modules)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf))
    ((ObjectProperty.ι _).prod (ObjectProperty.ι _) ⋙ Functor.uncurry.obj (derivedTensor X))
    fun p i ↦ isQuasicoherent_homology_derivedTensor X p.1 p.2 i)

end DCAG.Duality

end

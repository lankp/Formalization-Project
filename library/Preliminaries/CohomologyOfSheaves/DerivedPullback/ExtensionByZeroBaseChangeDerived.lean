/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/ExtensionByZeroBaseChangeDerived.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExtensionByZeroBaseChange
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.CohomologyOfSheaves.KFlat.PullbackOnRingedSpaces
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZeroExact

/-!
# Derived base change of extension by zero along a morphism of ringed spaces

Let `f : X ⟶ Y` be a morphism of ringed spaces, `U` an open subspace of `Y` and `U' = f^{-1} U`. The
functors `j_{U,!} j_U^*` and `j_{U',!} j_{U'}^*` are exact and preserve K-flat complexes. Hence they
commute with the derived pullback `Lf^*`.

## Main definitions

* `DCAG.Cohomology.ExtensionByZeroBaseChangeDerived.derivedPullbackExtensionRestrictionIso`: the
  isomorphism `D(j_{U,!} j_U^*) ⋙ Lf^* ≅ Lf^* ⋙ D(j_{U',!} j_{U'}^*)`.

## Main results

* `DCAG.Cohomology.ExtensionByZeroBaseChangeDerived.kFlatComplex_extensionRestriction`: the functor
  `j_{U,!} j_U^*` preserves K-flat complexes.

## References

* [Stacks Project, Tag 06YB](https://stacks.math.columbia.edu/tag/06YB)
* [Stacks Project, Tag 06YJ](https://stacks.math.columbia.edu/tag/06YJ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction ExtensionByZeroModules
open DCAG.Cohomology.ExtensionByZeroBaseChange
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u


namespace DCAG.Cohomology.ExtensionByZeroBaseChangeDerived

/-! ### K-flatness -/

/-- A complex of modules whose terms are zero is K-flat. -/
theorem kFlat_of_forall_isZero {R : Type u} [CommRing R]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (h : ∀ i, IsZero (K.X i)) : K.KFlat := by
  have hLE : K.IsStrictlyLE 0 := ⟨fun i _ ↦ h i⟩
  have hflat : ∀ n : ℤ, Module.Flat R (K.X n) := by
    intro n
    have : Subsingleton (K.X n) := by
      rw [← ModuleCat.isZero_iff_subsingleton]; exact h n
    infer_instance
  exact CochainComplex.KFlat.kFlat_of_flat.{u, u} K 0

/-! ### `j_{W,!}j_W^*` preserves K-flat complexes -/

section KFlat

variable {Y : RingedSpace.{u, u}} (W : Opens Y.carrier)

/-- The counit of `j_{W,!} ⊣ j_W^*` applied in each degree: a morphism of cochain complexes
`j_{W,!}j_W^*K ⟶ K`. -/
def extensionRestrictionComplexCounit
    (K : CochainComplex (SheafOfModules.{u} (structureSheafRing Y)) ℤ) :
    ((jStar W (structureSheafRing Y) ⋙ jShriek W (structureSheafRing Y)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K ⟶ K where
  f i := (jShriekAdjunction W (structureSheafRing Y)).counit.app (K.X i)
  comm' i j _ := ((jShriekAdjunction W (structureSheafRing Y)).counit.naturality (K.d i j)).symm

/-- The stalks of the counit `j_{W,!} j_W^* K ⟶ K` at the points of `W` are isomorphisms. -/
lemma isIso_stalkMap_extensionRestrictionComplexCounit
    (K : CochainComplex (SheafOfModules.{u} (structureSheafRing Y)) ℤ)
    (x : Y.carrier) (hx : x ∈ W) (i : ℤ) :
    IsIso ((AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafRing Y) x).map
      ((extensionRestrictionComplexCounit W K).f i)) :=
  (isIso_stalkMap_iff (structureSheafRing Y) x _).2
    (isIso_stalk_of_isIso_jStar_map (structureSheafRing Y) W _
      (isIso_jStar_map_counit (structureSheafRing Y) W (K.X i)) x hx)

/-- At a point of `W` the stalk complex of `j_{W,!}j_W^*K` is the stalk complex of `K`. -/
def stalkComplexExtensionRestrictionIso
    (K : CochainComplex (SheafOfModules.{u} (structureSheafRing Y)) ℤ) (x : Y.carrier)
    (hx : x ∈ W) :
    AlgebraicGeometry.SheafOfModules.stalkComplex Y.sheaf x
        (((jStar W (structureSheafRing Y) ⋙ jShriek W (structureSheafRing Y)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) ≅
      AlgebraicGeometry.SheafOfModules.stalkComplex Y.sheaf x K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ @asIso _ _ _ _ _ (isIso_stalkMap_extensionRestrictionComplexCounit W K x hx i))
    (fun i j hij ↦
      (((AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafRing Y)
        x).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (extensionRestrictionComplexCounit W K)).comm' i j hij)

/-- Outside `W`, each term of the stalk complex of `j_{W,!} j_W^* K` is zero. -/
lemma isZero_stalkObj_extensionRestriction
    (K : CochainComplex (SheafOfModules.{u} (structureSheafRing Y)) ℤ) (x : Y.carrier) (hx : x ∉ W)
    (i : ℤ) :
    IsZero ((AlgebraicGeometry.SheafOfModules.stalkComplex Y.sheaf x
      (((jStar W (structureSheafRing Y) ⋙ jShriek W (structureSheafRing Y)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K)).X i) :=
  (isZero_stalkObj_iff (structureSheafRing Y) x _).2
    (isZero_stalk_jShriek W (structureSheafRing Y) ((jStar W (structureSheafRing Y)).obj (K.X i))
      x hx)

/-- If `K` is a K-flat complex of `O_Y`-modules, then so is `j_{W,!} j_W^* K`. -/
theorem kFlatComplex_extensionRestriction
    (K : CochainComplex (SheafOfModules.{u} (structureSheafRing Y)) ℤ)
    (hK : DCAG.Cohomology.KFlatDerivedPullback.KFlatComplex Y K) :
    DCAG.Cohomology.KFlatDerivedPullback.KFlatComplex Y
      (((jStar W (structureSheafRing Y) ⋙ jShriek W (structureSheafRing Y)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K) := by
  have hst : AlgebraicGeometry.SheafOfModules.KFlatStalkwise Y.sheaf K :=
    (DCAG.SheafOfModules.KFlatStalkCriterion.kFlat_iff_stalkwise Y.sheaf K).1 hK
  refine (DCAG.SheafOfModules.KFlatStalkCriterion.kFlat_iff_stalkwise Y.sheaf _).2 ?_
  intro x
  let := DCAG.StalkTensor.commRingStalkRingSheaf Y.sheaf x
  by_cases hx : x ∈ W
  · exact CochainComplex.KFlat.of_iso (stalkComplexExtensionRestrictionIso W K x hx).symm (hst x)
  · exact kFlat_of_forall_isZero _ fun i ↦ isZero_stalkObj_extensionRestriction W K x hx i

/-- The functor that `j_{W,!} j_W^*` induces on the unbounded homotopy category preserves K-flat
objects. -/
theorem isKFlat_extensionRestriction
    (K : HomotopyCategory (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ))
    (hK : DCAG.Cohomology.KFlatDerivedPullback.IsKFlat Y K) :
    DCAG.Cohomology.KFlatDerivedPullback.IsKFlat Y
      (((jStar W (structureSheafRing Y) ⋙ jShriek W (structureSheafRing Y)).mapHomotopyCategory
        (ComplexShape.up ℤ)).obj K) :=
  kFlatComplex_extensionRestriction W K.as hK

end KFlat

/-! ### The derived base change isomorphism -/

attribute [local instance] HasDerivedCategory.standard

section Derived

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) (U : Opens Y.carrier)

/-- `K(j_{W,!}j_W^*)` carries quasi-isomorphisms of the homotopy category to
quasi-isomorphisms, because `j_{W,!}j_W^*` is exact. -/
lemma quasiIso_mapHomotopyCategory_extensionRestriction {Y : RingedSpace.{u, u}}
    (U : Opens Y.carrier)
    {K M : HomotopyCategory (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ)}
    (s : K ⟶ M)
    (hs : HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y))
      (ComplexShape.up ℤ) s) :
    HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ)
      (((jStar U (structureSheafRing Y) ⋙ jShriek U (structureSheafRing Y)).mapHomotopyCategory
        (ComplexShape.up ℤ)).map s) := by
  rw [← DerivedCategory.isIso_Qh_map_iff]
  have h1 : IsIso (DerivedCategory.Qh.map s) :=
    Localization.inverts DerivedCategory.Qh
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ))
      s hs
  have h2 : IsIso ((DerivedCategory.Qh ⋙
      (jStar U (structureSheafRing Y) ⋙
        jShriek U (structureSheafRing Y)).mapDerivedCategory).map s) := by
    dsimp only [Functor.comp_map]
    infer_instance
  exact (NatIso.isIso_map_iff
    (jStar U (structureSheafRing Y) ⋙
      jShriek U (structureSheafRing Y)).mapDerivedCategoryFactorsh s).1 h2

/-- The isomorphism of `K(j_{U,!} j_U^*) ⋙ K(f^*)` and `K(f^*) ⋙ D(j_{U',!} j_{U'}^*)` on the
homotopy category of `O_Y`-modules, for the open subset `U' = f⁻¹(U)`. -/
def extensionRestrictionHomotopyPullbackIso :
    (jStar U (structureSheafRing Y) ⋙ jShriek U (structureSheafRing Y)).mapHomotopyCategory
          (ComplexShape.up ℤ) ⋙
        pullbackOnHomotopy f ≅
      pullbackOnHomotopy f ⋙
        (jStar ((Opens.map f.hom.base).obj U) (structureSheafRing X) ⋙
          jShriek ((Opens.map f.hom.base).obj U) (structureSheafRing X)).mapDerivedCategory :=
  (Functor.associator _ _ DerivedCategory.Qh).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.mapHomotopyCategoryCompIso (modulePullbackExtensionRestrictionIso f U)
          (ComplexShape.up ℤ) ≪≫
        (Functor.mapHomotopyCategoryCompIso (Iso.refl (modulePullback f ⋙
          (jStar ((Opens.map f.hom.base).obj U) (structureSheafRing X) ⋙
            jShriek ((Opens.map f.hom.base).obj U) (structureSheafRing X))))
          (ComplexShape.up ℤ)).symm) DerivedCategory.Qh ≪≫
    Functor.associator _ _ DerivedCategory.Qh ≪≫
    Functor.isoWhiskerLeft _
      (jStar ((Opens.map f.hom.base).obj U) (structureSheafRing X) ⋙
        jShriek ((Opens.map f.hom.base).obj U)
          (structureSheafRing X)).mapDerivedCategoryFactorsh.symm ≪≫
    (Functor.associator _ DerivedCategory.Qh _).symm

/-- The canonical comparison exhibiting `D(j_{U,!}j_U^*) ⋙ Lf^*` as a left derived functor of
`K(j_{U,!}j_U^*) ⋙ K(f^*)`: push `Q` past `D(j_{U,!}j_U^*)`, then apply the comparison of
`Lf^*`. -/
def derivedExtensionRestrictionPullbackComparison :
    DerivedCategory.Qh ⋙
        ((jStar U (structureSheafRing Y) ⋙ jShriek U (structureSheafRing Y)).mapDerivedCategory ⋙
          derivedPullback f) ⟶
      (jStar U (structureSheafRing Y) ⋙ jShriek U (structureSheafRing Y)).mapHomotopyCategory
          (ComplexShape.up ℤ) ⋙ pullbackOnHomotopy f :=
  (Functor.associator DerivedCategory.Qh _ (derivedPullback f)).inv ≫
    Functor.whiskerRight
      (jStar U (structureSheafRing Y) ⋙
        jShriek U (structureSheafRing Y)).mapDerivedCategoryFactorsh.hom
      (derivedPullback f) ≫
    (Functor.associator _ DerivedCategory.Qh (derivedPullback f)).hom ≫
    Functor.whiskerLeft _ (derivedPullbackComparison f)

/-- The value of `derivedExtensionRestrictionPullbackComparison` at an object, written as a
composite of two maps: the two associators contribute identities. -/
theorem derivedExtensionRestrictionPullbackComparison_app
    (K : HomotopyCategory (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ)) :
    (derivedExtensionRestrictionPullbackComparison f U).app K =
      (derivedPullback f).map
          ((jStar U (structureSheafRing Y) ⋙
            jShriek U (structureSheafRing Y)).mapDerivedCategoryFactorsh.hom.app K) ≫
        (derivedPullbackComparison f).app
          (((jStar U (structureSheafRing Y) ⋙ jShriek U (structureSheafRing Y)).mapHomotopyCategory
            (ComplexShape.up ℤ)).obj K) := by
  simp [derivedExtensionRestrictionPullbackComparison]

/-- The composite `D(j_{U,!} j_U^*) ⋙ Lf^*` is a left derived functor of the composite of
`j_{U,!} j_U^*` and `f^*` on homotopy categories. -/
instance isLeftDerivedFunctor_derivedExtensionRestrictionPullback :
    ((jStar U (structureSheafRing Y) ⋙ jShriek U (structureSheafRing Y)).mapDerivedCategory ⋙
        derivedPullback f).IsLeftDerivedFunctor
      (derivedExtensionRestrictionPullbackComparison f U)
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y))
        (ComplexShape.up ℤ)) := by
  refine LeftDerivedByResolutions.isLeftDerivedFunctor_of_isIso_on_resolutions
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ))
    (DCAG.Cohomology.KFlatDerivedPullback.IsKFlat Y)
    (fun N ↦ by
      obtain ⟨K, hK, s, hs⟩ :=
        DCAG.Cohomology.KFlatDerivedPullback.hasResolutions_isKFlat Y N
      exact ⟨K, hK, s, hs⟩)
    _ (fun {K M} s hs hK hM ↦ ?_) DerivedCategory.Qh _
    (derivedExtensionRestrictionPullbackComparison f U) (fun K hK ↦ ?_)
  · exact pullbackInvertsQuasiIso_isKFlat f _
      (quasiIso_mapHomotopyCategory_extensionRestriction U s hs)
      (isKFlat_extensionRestriction U K hK) (isKFlat_extensionRestriction U M hM)
  · rw [derivedExtensionRestrictionPullbackComparison_app]
    have h2 : IsIso ((derivedPullbackComparison f).app
        (((jStar U (structureSheafRing Y) ⋙ jShriek U (structureSheafRing Y)).mapHomotopyCategory
          (ComplexShape.up ℤ)).obj K)) :=
      DCAG.Cohomology.KFlatDerivedPullback.isIso_derivedPullbackComparison_app_of_kFlat f
        (((jStar U (structureSheafRing Y) ⋙ jShriek U (structureSheafRing Y)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K.as)
        (kFlatComplex_extensionRestriction U K.as hK)
    infer_instance

/-- The canonical comparison exhibiting `Lf^* ⋙ D(j_{U',!}j_{U'}^*)` as a left derived functor
of `K(f^*) ⋙ D(j_{U',!}j_{U'}^*)`: the comparison of `Lf^*`, postcomposed with
`D(j_{U',!}j_{U'}^*)`. -/
def derivedPullbackExtensionRestrictionComparison :
    DerivedCategory.Qh ⋙ (derivedPullback f ⋙
        (jStar ((Opens.map f.hom.base).obj U) (structureSheafRing X) ⋙
          jShriek ((Opens.map f.hom.base).obj U) (structureSheafRing X)).mapDerivedCategory) ⟶
      pullbackOnHomotopy f ⋙
        (jStar ((Opens.map f.hom.base).obj U) (structureSheafRing X) ⋙
          jShriek ((Opens.map f.hom.base).obj U) (structureSheafRing X)).mapDerivedCategory :=
  (Functor.associator DerivedCategory.Qh (derivedPullback f) _).inv ≫
    Functor.whiskerRight (derivedPullbackComparison f) _

/-- The composite `Lf^* ⋙ D(j_{U',!} j_{U'}^*)` is a left derived functor of the composite of `f^*`
and `j_{U',!} j_{U'}^*` on homotopy categories. -/
instance isLeftDerivedFunctor_derivedPullbackExtensionRestriction :
    (derivedPullback f ⋙
        (jStar ((Opens.map f.hom.base).obj U) (structureSheafRing X) ⋙
          jShriek ((Opens.map f.hom.base).obj U)
            (structureSheafRing X)).mapDerivedCategory).IsLeftDerivedFunctor
      (derivedPullbackExtensionRestrictionComparison f U)
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ)) :=
  LeftDerivedByResolutions.isLeftDerivedFunctor_postcomp_of_resolutions
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ))
    (DCAG.Cohomology.KFlatDerivedPullback.IsKFlat Y)
    (fun N ↦ by
      obtain ⟨K, hK, s, hs⟩ :=
        DCAG.Cohomology.KFlatDerivedPullback.hasResolutions_isKFlat Y N
      exact ⟨K, hK, s, hs⟩)
    (pullbackOnHomotopy f) (fun s hs hK hM ↦ pullbackInvertsQuasiIso_isKFlat f s hs hK hM)
    DerivedCategory.Qh (derivedPullback f) (derivedPullbackComparison f) _

/-- Let `f : X ⟶ Y` be a morphism of ringed spaces, `U` an open subspace of `Y` and `U' = f^{-1} U`.
This is the isomorphism `D(j_{U,!} j_U^*) ⋙ Lf^* ≅ Lf^* ⋙ D(j_{U',!} j_{U'}^*)` of functors
`D(O_Y) ⥤ D(O_X)`. -/
def derivedPullbackExtensionRestrictionIso :
    (jStar U (structureSheafRing Y) ⋙ jShriek U (structureSheafRing Y)).mapDerivedCategory ⋙
        derivedPullback f ≅
      derivedPullback f ⋙
        (jStar ((Opens.map f.hom.base).obj U) (structureSheafRing X) ⋙
          jShriek ((Opens.map f.hom.base).obj U) (structureSheafRing X)).mapDerivedCategory :=
  Functor.leftDerivedNatIso _ _ (derivedExtensionRestrictionPullbackComparison f U)
    (derivedPullbackExtensionRestrictionComparison f U)
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ))
    (extensionRestrictionHomotopyPullbackIso f U)

end Derived

end DCAG.Cohomology.ExtensionByZeroBaseChangeDerived

end

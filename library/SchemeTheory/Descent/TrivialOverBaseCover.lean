/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/TrivialOverBaseCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.ProjectionFormula.LocalityRingedSpace
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModules
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.DerivedCategories.StrictlyPerfectRestrictionOfLE
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChange.BaseChange
public import SchemeTheory.CohomologyOfSchemes.ProjectionFormula.Basic
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.Descent.TrivialModulePullback
public import SchemeTheory.Divisors.ZeroSchemeData
public import SchemeTheory.LimitsOfSchemes.AffineClosedUnion.Global
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.AffineOpenHom
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.UnitStalk
public import SchemeTheory.Varieties.AmpleReducedDimensionOne.ExtensionByZero
public import SchemeTheory.Varieties.PicardBaseChange.MulIsomorphism

/-!
# A module trivial over a cover of the base and along a section is trivial

Let `p : P ⟶ S` be a morphism of schemes for which `𝒪_S ⟶ p_*𝒪_P` is an isomorphism, and `L` a sheaf
of modules on `P` that is trivial over `P ×[S] U` for a neighbourhood `U` of each point of `S`. Then
`p^*p_*L ⟶ L` is an isomorphism. If `L` is also trivial along a section of `p`, then `L` is trivial.

## Main results

* `RingedSpaceModuleAdjunction.isIso_counit_app_of_isIso_structureSheafHom`: the first statement,
  for morphisms of ringed spaces.
* `AlgebraicGeometry.SheafOfModules.isTrivial_of_isTrivial_modulePullback_fst_ι`: the second
  statement.

## References

* [Stacks Project, Tag 0BF4](https://stacks.math.columbia.edu/tag/0BF4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.SheafOfModules (IsTrivial)
open DCAG.Cohomology.HigherDirectImage DCAG.AffineProjectionFormula DCAG.RingedSpace

universe u

namespace RingedSpaceModuleAdjunction

variable {X Y : AlgebraicGeometry.RingedSpace.{u, u}} (f : X ⟶ Y)

/-- In a commutative square `f ≫ g = h ≫ k` with `f` and `k` invertible, `g` is invertible if and
only if `h` is. -/
private theorem isIso_iff_of_comp_eq_comp {C : Type*} [Category C] {A B A' B' : C} {f : A ⟶ B}
    {g : B ⟶ B'} {h : A ⟶ A'} {k : A' ⟶ B'} (w : f ≫ g = h ≫ k) [IsIso f] [IsIso k] :
    IsIso g ↔ IsIso h :=
  ⟨fun _ ↦ IsIso.of_isIso_fac_right w.symm, fun _ ↦ IsIso.of_isIso_fac_left w⟩

/-- If a morphism `k : A ⟶ B` of modules is invertible over `f⁻¹(V)`, then `f^*f_*A ⟶ A` is
invertible over `f⁻¹(V)` if and only if `f^*f_*B ⟶ B` is. -/
theorem isIso_moduleRestriction_counit_app_iff (V : Opens Y)
    {A B : SheafOfModules.{u} (structureSheafRing X)} (k : A ⟶ B)
    (hk : IsIso ((moduleRestriction X (preimageOpen f V)).map k)) :
    IsIso ((moduleRestriction X (preimageOpen f V)).map
        ((modulePullbackPushforwardAdjunction f).counit.app A)) ↔
      IsIso ((moduleRestriction X (preimageOpen f V)).map
        ((modulePullbackPushforwardAdjunction f).counit.app B)) := by
  have hpp : IsIso ((moduleRestriction X (preimageOpen f V)).map
      ((modulePullback f).map ((modulePushforward f).map k))) :=
    isIso_moduleRestriction_pullback_map f V _ (isIso_moduleRestriction_pushforward_map f V k hk)
  have hnat := congrArg (moduleRestriction X (preimageOpen f V)).map
    ((modulePullbackPushforwardAdjunction f).counit.naturality k)
  simp only [Functor.map_comp, Functor.comp_map, Functor.id_map] at hnat
  exact (isIso_iff_of_comp_eq_comp hnat).symm

/-- If `𝒪_Y ⟶ f_*𝒪_X` is an isomorphism, then so is `f^*f_*𝒪_X ⟶ 𝒪_X`. -/
theorem isIso_counit_app_unit_of_isIso_structureSheafHom
    (hO : IsIso (structureSheafHom f)) :
    IsIso ((modulePullbackPushforwardAdjunction f).counit.app
      (SheafOfModules.unit (structureSheafRing X))) := by
  have hmod : IsIso (structureSheafModuleHom f) :=
    SheafOfModules.isIso_unitToPushforwardObjUnit (structureSheafHom f)
  have hη : IsIso ((modulePullbackPushforwardAdjunction f).unit.app
      (SheafOfModules.unit (structureSheafRing Y))) := by
    rw [unit_app_unit]
    infer_instance
  have htri := (modulePullbackPushforwardAdjunction f).left_triangle_components
    (SheafOfModules.unit (structureSheafRing Y))
  have hεF : IsIso ((modulePullbackPushforwardAdjunction f).counit.app
      ((modulePullback f).obj (SheafOfModules.unit (structureSheafRing Y)))) := by
    have : IsIso ((modulePullback f).map ((modulePullbackPushforwardAdjunction f).unit.app
        (SheafOfModules.unit (structureSheafRing Y))) ≫
        (modulePullbackPushforwardAdjunction f).counit.app
          ((modulePullback f).obj (SheafOfModules.unit (structureSheafRing Y)))) := by
      rw [htri]
      infer_instance
    exact IsIso.of_isIso_comp_left ((modulePullback f).map
      ((modulePullbackPushforwardAdjunction f).unit.app
        (SheafOfModules.unit (structureSheafRing Y)))) _
  have hnat := (modulePullbackPushforwardAdjunction f).counit.naturality
    (modulePullbackUnitIso f).hom
  simp only [Functor.comp_map, Functor.id_map] at hnat
  exact (isIso_iff_of_comp_eq_comp hnat).2 hεF

/-- Let `f : X ⟶ Y` be a morphism of ringed spaces for which `𝒪_Y ⟶ f_*𝒪_X` is an isomorphism,
and `L` a module on `X` that is trivial over the preimage of each member of an open cover of `Y`.
Then `f^*f_*L ⟶ L` is an isomorphism. -/
theorem isIso_counit_app_of_isIso_structureSheafHom (hO : IsIso (structureSheafHom f))
    {ι : Type*} (V : ι → Opens Y) (hV : iSup V = ⊤)
    (L : SheafOfModules.{u} (structureSheafRing X))
    (hL : ∀ i, Nonempty ((moduleRestriction X (preimageOpen f (V i))).obj L ≅
      (moduleRestriction X (preimageOpen f (V i))).obj
        (SheafOfModules.unit (structureSheafRing X)))) :
    IsIso ((modulePullbackPushforwardAdjunction f).counit.app L) := by
  have hεO := isIso_counit_app_unit_of_isIso_structureSheafHom f hO
  refine isIso_of_isIso_moduleRestriction X (fun i ↦ preimageOpen f (V i)) ?_ _ fun i ↦ ?_
  · refine eq_top_iff.2 fun x _ ↦ ?_
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hV ▸ trivial : f.hom.base x ∈ iSup V)
    exact Opens.mem_iSup.2 ⟨i, hi⟩
  · have h1 := isIso_moduleRestriction_moduleRestrictUnit X (preimageOpen f (V i)) L
    have h2 : IsIso ((moduleRestriction X (preimageOpen f (V i))).map
        ((pushforwardFunctor (openSubspaceInclusion X (preimageOpen f (V i)))).map
          (hL i).some.hom)) :=
      Functor.map_isIso _ _
    have hkL : IsIso ((moduleRestriction X (preimageOpen f (V i))).map
        (moduleRestrictUnit X (preimageOpen f (V i)) L ≫
          (pushforwardFunctor (openSubspaceInclusion X (preimageOpen f (V i)))).map
            (hL i).some.hom)) := by
      have hc := Functor.map_comp (moduleRestriction X (preimageOpen f (V i)))
        (moduleRestrictUnit X (preimageOpen f (V i)) L)
        ((pushforwardFunctor (openSubspaceInclusion X (preimageOpen f (V i)))).map
          (hL i).some.hom)
      exact hc ▸ IsIso.comp_isIso
    exact (isIso_moduleRestriction_counit_app_iff f (V i) _ hkL).2
      ((isIso_moduleRestriction_counit_app_iff f (V i) _
        (isIso_moduleRestriction_moduleRestrictUnit X (preimageOpen f (V i))
          (SheafOfModules.unit (structureSheafRing X)))).1 inferInstance)

end RingedSpaceModuleAdjunction

namespace AlgebraicGeometry.SheafOfModules

open RingedSpaceModuleAdjunction

/-- A module on `P` that is trivial over `P ×[S] U` is trivial over the open `p⁻¹(U)`. -/
theorem nonempty_moduleRestriction_iso_of_isTrivial_modulePullback_fst_ι {S P : Scheme.{u}}
    (p : P ⟶ S) (U : S.Opens)
    (L : _root_.SheafOfModules.{u} (structureSheafRing P.toRingedSpace))
    (hU : DCAG.SheafOfModules.IsTrivial (pullback p U.ι).presheaf
      (Presheaf.isSheaf_comp_of_isSheaf _ _ (forget₂ CommRingCat RingCat)
        (pullback p U.ι).IsSheaf)
      ((modulePullback (pullback.fst p U.ι).toLRSHom.toShHom).obj L)) :
    Nonempty ((moduleRestriction P.toRingedSpace (preimageOpen p.toLRSHom.toShHom U)).obj L ≅
      (moduleRestriction P.toRingedSpace (preimageOpen p.toLRSHom.toShHom U)).obj
        (_root_.SheafOfModules.unit (structureSheafRing P.toRingedSpace))) := by
  have hfac : (pullbackRestrictIsoRestrict p U).inv.toLRSHom.toShHom ≫
      (pullback.fst p U.ι).toLRSHom.toShHom =
      openSubspaceInclusion P.toRingedSpace (preimageOpen p.toLRSHom.toShHom U) :=
    congrArg (fun φ : _ ⟶ P ↦ φ.toLRSHom.toShHom) (pullbackRestrictIsoRestrict_inv_fst p U)
  have hj := isTrivial_modulePullback_of_comp _ _ _ hfac hU
  exact ⟨(moduleRestrictionIsoPullback _ _).app L ≪≫ hj.some ≪≫
    (modulePullbackUnitIso _).symm ≪≫ ((moduleRestrictionIsoPullback _ _).app _).symm⟩

/-- Let `p : P ⟶ S` be a morphism of schemes for which `𝒪_S ⟶ p_*𝒪_P` is an isomorphism. A module
on `P` that is trivial over `P ×[S] U` for a neighbourhood `U` of each point of `S`, and trivial
along a section of `p`, is trivial. -/
theorem isTrivial_of_isTrivial_modulePullback_fst_ι {S P : Scheme.{u}} (p : P ⟶ S)
    (hO : IsIso (structureSheafHom p.toLRSHom.toShHom))
    (δ : S ⟶ P) (hδ : δ ≫ p = 𝟙 S)
    (L : _root_.SheafOfModules.{u} (structureSheafRing P.toRingedSpace))
    (hδL : DCAG.SheafOfModules.IsTrivial S.presheaf
      (Presheaf.isSheaf_comp_of_isSheaf _ _ (forget₂ CommRingCat RingCat) S.IsSheaf)
      ((modulePullback δ.toLRSHom.toShHom).obj L))
    (hloc : ∀ s : S, ∃ U : S.Opens, s ∈ U ∧
      DCAG.SheafOfModules.IsTrivial (pullback p U.ι).presheaf
        (Presheaf.isSheaf_comp_of_isSheaf _ _ (forget₂ CommRingCat RingCat)
          (pullback p U.ι).IsSheaf)
        ((modulePullback (pullback.fst p U.ι).toLRSHom.toShHom).obj L)) :
    DCAG.SheafOfModules.IsTrivial P.presheaf
      (Presheaf.isSheaf_comp_of_isSheaf _ _ (forget₂ CommRingCat RingCat) P.IsSheaf) L := by
  choose U hsU hU using hloc
  have hε := isIso_counit_app_of_isIso_structureSheafHom p.toLRSHom.toShHom hO U
    (eq_top_iff.2 fun s _ ↦ Opens.mem_iSup.2 ⟨s, hsU s⟩) L
    fun s ↦ nonempty_moduleRestriction_iso_of_isTrivial_modulePullback_fst_ι p (U s) L (hU s)
  let N := (modulePushforward p.toLRSHom.toShHom).obj L
  let e : (modulePullback p.toLRSHom.toShHom).obj N ≅ L :=
    asIso ((modulePullbackPushforwardAdjunction p.toLRSHom.toShHom).counit.app L)
  have hcomp : δ.toLRSHom.toShHom ≫ p.toLRSHom.toShHom = 𝟙 S.toRingedSpace :=
    congrArg (fun φ : S ⟶ S ↦ φ.toLRSHom.toShHom) hδ
  have hN₁ : Nonempty ((modulePullback (δ.toLRSHom.toShHom ≫ p.toLRSHom.toShHom)).obj N ≅
      _root_.SheafOfModules.unit (structureSheafRing S.toRingedSpace)) :=
    ⟨(modulePullbackComp δ.toLRSHom.toShHom p.toLRSHom.toShHom).app N ≪≫
      (modulePullback δ.toLRSHom.toShHom).mapIso e ≪≫ hδL.some⟩
  rw [hcomp] at hN₁
  exact ⟨e.symm ≪≫ (isTrivial_modulePullback p.toLRSHom.toShHom
    ⟨((modulePullbackId S.toRingedSpace).app N).symm ≪≫ hN₁.some⟩).some⟩

end AlgebraicGeometry.SheafOfModules

end

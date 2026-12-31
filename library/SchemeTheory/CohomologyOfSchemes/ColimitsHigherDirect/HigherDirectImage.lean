/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/ColimitsHigherDirect/HigherDirectImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.AbelianHigherDirectImage
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.CohomologyOverAnOpenSubset
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationIsomorphisms
public import Preliminaries.CohomologyOnSites.HigherDirectImage.FilteredColimits
public import Preliminaries.CohomologyOnSites.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.SitesAndSheaves.LocallyBijective
public import SchemeTheory.CohomologyOfSchemes.TopDegreeBaseChange.CohomologyDirectSums

/-!
# Higher direct images and colimits

The higher direct images of abelian sheaves along a quasi-compact and quasi-separated morphism of
schemes commute with filtered colimits and with direct sums.

An abelian sheaf is a module over the constant sheaf `ℤ`, and its cohomology over an open is the
cohomology of the restricted module. So the statement for the cohomology of modules applies to the
inverse images of the affine opens of the target.

## Main results

* `higherDirectImage_preservesFilteredColimits`: the statement for filtered colimits.
* `higherDirectImage_preservesColimitsOfShape_discrete`: the statement for direct sums.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01E1, 01FF, 03FD, 07TB, 0H7A
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

universe u

namespace DCAG.Cohomology.SchemeColimits

/-- The compact opens of a scheme form a basis. -/
private theorem hasBasisOfCompactOpens_of_quasiSeparatedScheme (T : AlgebraicGeometry.Scheme.{u})
    [QuasiSeparatedSpace T.carrier] : PrespectralSpace T.carrier := by
  refine PrespectralSpace.of_isTopologicalBasis (B := (↑) '' T.affineOpens) ?_ ?_
  · exact T.isBasis_affineOpens
  · rintro _ ⟨U, hU, rfl⟩
    exact hU.isCompact

/-- The constant presheaf of rings `ℤ` on a space. -/
private abbrev integerPresheaf (X : TopCat.{u}) : (Opens X)ᵒᵖ ⥤ RingCat.{u} :=
  (Functor.const (Opens X)ᵒᵖ).obj (RingCat.of (ULift.{u, 0} ℤ))

/-- The ring isomorphism `ULift ℤ →+* ℤ` used to view an abelian group as a `ULift ℤ`-module. -/
private def integerScalarMap : ULift.{u, 0} ℤ →+* ℤ where
  toFun := ULift.down
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A presheaf of abelian groups as a presheaf of modules over the constant presheaf `ULift ℤ`. -/
private noncomputable def integerModulePresheaf (X : TopCat.{u})
    (F : X.Presheaf AddCommGrpCat.{u}) : PresheafOfModules (integerPresheaf X) := by
  refine @PresheafOfModules.ofPresheaf _ _ (integerPresheaf X) F ?_ ?_
  · intro U
    exact Module.compHom (F.obj U) integerScalarMap
  · intro A B f r m
    change (F.map f).hom (integerScalarMap r • m) = integerScalarMap r • (F.map f).hom m
    exact map_zsmul (F.map f).hom (integerScalarMap r) m

/-- `integerModulePresheaf` as a functor on presheaves of abelian groups. -/
private noncomputable def integerModulePresheafFunctor (X : TopCat.{u}) :
    X.Presheaf AddCommGrpCat.{u} ⥤ PresheafOfModules.{u} (integerPresheaf X) where
  obj := integerModulePresheaf X
  map {F G} φ := {
    app := fun U ↦ by
      letI : Module ((integerPresheaf X).obj U) (F.obj U) :=
        Module.compHom (F.obj U) integerScalarMap
      letI : Module ((integerPresheaf X).obj U) (G.obj U) :=
        Module.compHom (G.obj U) integerScalarMap
      exact ModuleCat.ofHom {
        toFun := φ.app U
        map_add' := by simp
        map_smul' := by
          intro r m
          change φ.app U (integerScalarMap r • m) = integerScalarMap r • φ.app U m
          exact map_zsmul (φ.app U).hom (integerScalarMap r) m }
    naturality := by
      intro U V f
      ext m
      exact congrArg (fun g ↦ g m) (φ.naturality f) }
  map_id F := by ext U m; rfl
  map_comp φ ψ := by ext U m; rfl

/-- The constant sheaf of rings `ULift ℤ` on a space: the structure sheaf used to see abelian
sheaves as sheaves of modules. -/
private noncomputable def integerRingSheaf (X : TopCat.{u}) :
    Sheaf (Opens.grothendieckTopology X) RingCat.{u} :=
  (constantSheaf (Opens.grothendieckTopology X) RingCat.{u}).obj
    (RingCat.of (ULift.{u, 0} ℤ))

/-- The space `X` with `integerRingSheaf X` as its structure sheaf. -/
private noncomputable def integerSheafedSpace (X : TopCat.{u}) :
    AlgebraicGeometry.SheafedSpace RingCat.{u} :=
  { carrier := X
    presheaf := (integerRingSheaf X).obj
    IsSheaf := (integerRingSheaf X).property }

/-- The sheafification map from the constant presheaf to the constant sheaf of rings `ULift ℤ`. -/
private noncomputable def integerSheafificationMap (X : TopCat.{u}) :
    integerPresheaf X ⟶ (integerRingSheaf X).obj := by
  change integerPresheaf X ⟶
    (sheafToPresheaf (Opens.grothendieckTopology X) RingCat).obj
      ((presheafToSheaf (Opens.grothendieckTopology X) RingCat).obj
        (integerPresheaf X))
  exact toSheafify (Opens.grothendieckTopology X) (integerPresheaf X)

private instance integerSheafificationMap_locallyInjective (X : TopCat.{u}) :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology X)
      (integerSheafificationMap X) := by
  change Presheaf.IsLocallyInjective (Opens.grothendieckTopology X)
    (toSheafify (Opens.grothendieckTopology X) (integerPresheaf X))
  infer_instance

private instance integerSheafificationMap_locallySurjective (X : TopCat.{u}) :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
      (integerSheafificationMap X) := by
  change Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
    (toSheafify (Opens.grothendieckTopology X) (integerPresheaf X))
  infer_instance

/-- An abelian sheaf as a module over the constant sheaf of rings `ℤ`. -/
private noncomputable def abelianSheafToIntegerModule (X : TopCat.{u}) :
    X.Sheaf AddCommGrpCat.{u} ⥤ SheafOfModules.{u} (integerRingSheaf X) := by
  let J := Opens.grothendieckTopology X
  letI : Presheaf.IsLocallyInjective J (integerSheafificationMap X) :=
    integerSheafificationMap_locallyInjective X
  letI : Presheaf.IsLocallySurjective J (integerSheafificationMap X) :=
    integerSheafificationMap_locallySurjective X
  exact sheafToPresheaf J AddCommGrpCat.{u} ⋙ integerModulePresheafFunctor X ⋙
    PresheafOfModules.sheafification
      (J := J) (R := integerRingSheaf X) (integerSheafificationMap X)

/-- The abelian sheaf of the module over `ℤ` given by an abelian sheaf is this sheaf. -/
private noncomputable def abelianSheafToIntegerModuleUnderlyingIso
    (X : TopCat.{u}) :
    abelianSheafToIntegerModule X ⋙
        SheafOfModules.toSheaf (integerRingSheaf X) ≅
      𝟭 (X.Sheaf AddCommGrpCat.{u}) := by
  let J := Opens.grothendieckTopology X
  letI : Presheaf.IsLocallyInjective J (integerSheafificationMap X) :=
    integerSheafificationMap_locallyInjective X
  letI : Presheaf.IsLocallySurjective J (integerSheafificationMap X) :=
    integerSheafificationMap_locallySurjective X
  change sheafToPresheaf J AddCommGrpCat ⋙ presheafToSheaf J AddCommGrpCat ≅ _
  refine NatIso.ofComponents
    (fun F ↦ asIso ((sheafificationAdjunction J AddCommGrpCat).counit.app F)) ?_
  intro F G φ
  exact (sheafificationAdjunction J AddCommGrpCat).counit.naturality φ

/-- The functor from modules to abelian sheaves preserves small colimits. -/
private theorem moduleToSheaf_preservesColimitsOfShape (X : TopCat.{u})
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (I : Type u) [SmallCategory I] :
    PreservesColimitsOfShape I (SheafOfModules.toSheaf.{u,u,u,u} R) := by
  refine ⟨fun {D} ↦ ⟨fun {c} hc ↦ ?_⟩⟩
  let L := PresheafOfModules.sheafification.{u,u,u,u} (𝟙 R.obj)
  let adj : L ⊣ _ := PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)
  let G := SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)
  have hL : PreservesColimitsOfShape I L :=
    adj.leftAdjoint_preservesColimits.preservesColimitsOfShape
  have hP : PreservesColimitsOfShape I
      (PresheafOfModules.toPresheaf.{u,u,u,u} R.obj) := inferInstance
  have hS : PreservesColimitsOfShape I
      (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
    (sheafificationAdjunction (Opens.grothendieckTopology X)
      AddCommGrpCat.{u}).leftAdjoint_preservesColimits.preservesColimitsOfShape
  have hLT : PreservesColimitsOfShape I
      (L ⋙ SheafOfModules.toSheaf.{u,u,u,u} R) :=
    preservesColimitsOfShape_of_natIso
      (PresheafOfModules.sheafificationCompToSheaf (𝟙 R.obj)).symm
  have e : (D ⋙ G) ⋙ L ≅ D :=
    NatIso.ofComponents (fun j ↦ (asIso adj.counit).app (D.obj j)) (by
      intro i j f
      exact (asIso adj.counit).hom.naturality (D.map f))
  have hpc : PreservesColimit ((D ⋙ G) ⋙ L)
      (SheafOfModules.toSheaf.{u,u,u,u} R) :=
    preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves L (colimit.isColimit (D ⋙ G)))
      (isColimitOfPreserves (L ⋙ SheafOfModules.toSheaf.{u,u,u,u} R)
        (colimit.isColimit (D ⋙ G)))
  exact (preservesColimit_of_iso_diagram
    (SheafOfModules.toSheaf.{u,u,u,u} R) e).preserves hc

/-- A functor isomorphic to `F ⋙ G` preserves the colimits that `F` and `G` preserve. -/
private theorem preservesColimitsOfShape_of_iso_comp {I C D E : Type*} [Category* I] [Category* C]
    [Category* D] [Category* E] {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E} (e : H ≅ F ⋙ G)
    (_ : PreservesColimitsOfShape I F) (_ : PreservesColimitsOfShape I G) :
    PreservesColimitsOfShape I H :=
  preservesColimitsOfShape_of_natIso e.symm

/-- The functor from abelian sheaves to modules over `ℤ` preserves small colimits. -/
private theorem abelianSheafToIntegerModule_preservesColimitsOfShape (X : TopCat.{u})
    (I : Type u) [SmallCategory I] :
    PreservesColimitsOfShape I (abelianSheafToIntegerModule X) := by
  have hU : PreservesColimitsOfShape I
      (SheafOfModules.toSheaf.{u,u,u,u} (integerRingSheaf X)) :=
    moduleToSheaf_preservesColimitsOfShape X (integerRingSheaf X) I
  have hLU : PreservesColimitsOfShape I
      (abelianSheafToIntegerModule X ⋙
        SheafOfModules.toSheaf.{u,u,u,u} (integerRingSheaf X)) := by
    refine ⟨fun {D} ↦ ⟨fun {c} hc ↦ ?_⟩⟩
    have hId : PreservesColimit D (𝟭 (TopCat.Sheaf AddCommGrpCat.{u} X)) :=
      ⟨fun {c} hc ↦ ⟨hc⟩⟩
    exact (preservesColimit_of_natIso D
      (abelianSheafToIntegerModuleUnderlyingIso X).symm).preserves hc
  have : ReflectsColimitsOfShape I
      (SheafOfModules.toSheaf.{u,u,u,u} (integerRingSheaf X)) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms (J := I)
  exact preservesColimitsOfShape_of_reflects_of_preserves
    (abelianSheafToIntegerModule X)
    (SheafOfModules.toSheaf.{u,u,u,u} (integerRingSheaf X))

/-- The restriction of modules to an open subspace preserves small colimits. -/
private theorem restMod_preservesColimitsOfShape
    (X : TopCat.{u}) (U : Opens X) (I : Type u) [SmallCategory I] :
    PreservesColimitsOfShape I (restMod (integerSheafedSpace X) U) := by
  let T := integerSheafedSpace X
  let X' := (Opens.toTopCat X).obj U
  let j := Opens.inclusion' U
  let R := integerRingSheaf X
  let R' := OUSh T U
  let pull := TopCat.Sheaf.pullback AddCommGrpCat.{u} j
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} j
  have hUnderlyingNaive :
      restMod T U ⋙ SheafOfModules.toSheaf R' ≅
        SheafOfModules.toSheaf R ⋙ U.isOpenEmbedding.sheafPullback AddCommGrpCat.{u} :=
    NatIso.ofComponents (fun M ↦ Iso.refl _) (fun φ ↦ rfl)
  have hUnderlying :
      restMod T U ⋙ SheafOfModules.toSheaf R' ≅
        SheafOfModules.toSheaf R ⋙ pull :=
    hUnderlyingNaive.trans
      (Functor.isoWhiskerLeft (SheafOfModules.toSheaf R)
        (U.isOpenEmbedding.sheafPullbackIso AddCommGrpCat.{u}).symm)
  have hSource : PreservesColimitsOfShape I (SheafOfModules.toSheaf R) :=
    moduleToSheaf_preservesColimitsOfShape X R I
  have hTarget : PreservesColimitsOfShape I (SheafOfModules.toSheaf R') :=
    moduleToSheaf_preservesColimitsOfShape X' R' I
  have hPull : PreservesColimitsOfShape I pull :=
    adj.leftAdjoint_preservesColimits.preservesColimitsOfShape
  have : PreservesColimitsOfShape I (restMod T U ⋙ SheafOfModules.toSheaf R') :=
    preservesColimitsOfShape_of_iso_comp hUnderlying hSource hPull
  have : ReflectsColimitsOfShape I (SheafOfModules.toSheaf R') :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms (J := I)
  exact preservesColimitsOfShape_of_reflects_of_preserves
    (restMod T U) (SheafOfModules.toSheaf R')

/-- The cohomology of an abelian sheaf over an open `U` is that of the corresponding module over `ℤ`
on the subspace `U`. -/
private theorem nonempty_integerCohomologyToRestrictedModulesIso
    (X : TopCat.{u}) (U : Opens X) (p : ℕ)
    [EnoughInjectives (SheafOfModules
      (OUSh (integerSheafedSpace X) U))] :
    Nonempty (DCAG.Cohomology.AbelianSheaf.cohomologyOver.{u, u} U p ≅
      abelianSheafToIntegerModule X ⋙
        restMod (integerSheafedSpace X) U ⋙
          Hfunctor (OUSh (integerSheafedSpace X) U) ⊤ p) := by
  obtain ⟨-, -, hOpens⟩ := ModuleSheafCohomology.moduleSheafCohomologyIsoUnderlying
    (J := Opens.grothendieckTopology X) (integerRingSheaf X)
  obtain ⟨eSite, -⟩ := hOpens U
  have eSite' :
    Hfunctor (integerRingSheaf X) U p ≅
        SheafOfModules.toSheaf (integerRingSheaf X) ⋙
          DCAG.Cohomology.AbelianSheaf.cohomologyOver.{u, u} U p :=
    eSite p
  exact ⟨calc
    DCAG.Cohomology.AbelianSheaf.cohomologyOver.{u, u} U p ≅
        (abelianSheafToIntegerModule X ⋙
          SheafOfModules.toSheaf (integerRingSheaf X)) ⋙
            DCAG.Cohomology.AbelianSheaf.cohomologyOver.{u, u} U p :=
      (Functor.leftUnitor _).symm ≪≫
        Functor.isoWhiskerRight (abelianSheafToIntegerModuleUnderlyingIso X).symm _
    _ ≅ abelianSheafToIntegerModule X ⋙
        (SheafOfModules.toSheaf (integerRingSheaf X) ⋙
          DCAG.Cohomology.AbelianSheaf.cohomologyOver.{u, u} U p) :=
      Functor.associator _ _ _
    _ ≅ abelianSheafToIntegerModule X ⋙ Hfunctor (integerRingSheaf X) U p :=
      Functor.isoWhiskerLeft _ eSite'.symm
    _ ≅ abelianSheafToIntegerModule X ⋙
        (restMod (integerSheafedSpace X) U ⋙
          Hfunctor (OUSh (integerSheafedSpace X) U) ⊤ p) :=
      Functor.isoWhiskerLeft _ (AlgebraicGeometry.SheafedSpace.cohomologyIsoRestriction
        (X := integerSheafedSpace X) (U := U) (p := p))
    _ ≅ abelianSheafToIntegerModule X ⋙
        restMod (integerSheafedSpace X) U ⋙
          Hfunctor (OUSh (integerSheafedSpace X) U) ⊤ p :=
      (Functor.associator _ _ _).symm⟩

/-- The direct image of abelian sheaves is an additive functor. -/
noncomputable instance pushforwardAbelianSheaf_additive
    {X S : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ S) :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f.base).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- If the cohomology of modules on an open subspace `U` commutes with colimits of shape `I`, then
so does the cohomology of abelian sheaves over `U`. -/
private theorem preservesColimitsOfShape_cohomologyOver
    (X : TopCat.{u}) (U : Opens X) (p : ℕ) (I : Type u) [SmallCategory I]
    (h : PreservesColimitsOfShape I (Hfunctor (OUSh (integerSheafedSpace X) U) ⊤ p)) :
    PreservesColimitsOfShape I (DCAG.Cohomology.AbelianSheaf.cohomologyOver.{u, u} U p) := by
  obtain ⟨e⟩ := nonempty_integerCohomologyToRestrictedModulesIso X U p
  exact preservesColimitsOfShape_of_iso_comp e
    (abelianSheafToIntegerModule_preservesColimitsOfShape X I)
    (preservesColimitsOfShape_of_iso_comp (Iso.refl _) (restMod_preservesColimitsOfShape X U I) h)

/-- Let `f` be a quasi-compact and quasi-separated morphism of schemes.  If the cohomology of
modules on compact spaces with a basis of compact opens stable under intersection commutes with
colimits of shape `I`, then so do the higher direct images of abelian sheaves. -/
private theorem preservesColimitsOfShape_higherDirectImage
    {X S : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ S)
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.QuasiSeparated f] (p : ℕ)
    (I : Type u) [SmallCategory I]
    (h : ∀ (Y : TopCat.{u}) (R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u})
      [CompactSpace Y] [PrespectralSpace Y] [QuasiSeparatedSpace Y],
      PreservesColimitsOfShape I (Hfunctor R ⊤ p)) :
    PreservesColimitsOfShape I
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f.base).rightDerived p) := by
  refine ⟨fun {F} ↦ DCAG.Cohomology.AbelianSheaf.preservesColimit_higherDirectImage_of_isBasis
    (f := f.base) F p (Opens.isBasis_iff_nbhd.2 fun {U x} hx ↦ ?_)⟩
  obtain ⟨(V : S.Opens), hV, hxV, hVU⟩ := Opens.isBasis_iff_nbhd.1 S.isBasis_affineOpens hx
  refine ⟨V, ?_, hxV, hVU⟩
  let W : X.Opens := f ⁻¹ᵁ V
  have : QuasiSeparatedSpace V.toScheme :=
    (isQuasiSeparated_iff_quasiSeparatedSpace _ V.isOpen).1 hV.isQuasiSeparated
  have hW : QuasiSeparatedSpace W.toScheme :=
    AlgebraicGeometry.quasiSeparatedSpace_of_quasiSeparated (f.resLE V W le_rfl)
  let Y : TopCat.{u} := (Opens.toTopCat (integerSheafedSpace X).carrier).obj W
  have : CompactSpace Y := isCompact_iff_compactSpace.mp (f.isCompact_preimage hV.isCompact)
  have : PrespectralSpace Y := hasBasisOfCompactOpens_of_quasiSeparatedScheme W.toScheme
  have : QuasiSeparatedSpace Y := hW
  exact (preservesColimitsOfShape_cohomologyOver X.toTopCat W p I (h Y _)).preservesColimit

/-- The higher direct images of abelian sheaves along a quasi-compact and quasi-separated morphism
of schemes commute with filtered colimits. -/
@[stacks 07TB]
instance higherDirectImage_preservesFilteredColimits
    {X S : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ S)
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.QuasiSeparated f] (p : ℕ) :
    PreservesFilteredColimits
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f.base).rightDerived p) :=
  ⟨fun I _ _ ↦ preservesColimitsOfShape_higherDirectImage f p I fun _ R _ _ _ ↦
    DCAG.Cohomology.DirectSum.preservesColimitsOfShape_Hfunctor_of_isFiltered R
      inferInstance inferInstance ⊤ isCompact_univ p I⟩

/-- The higher direct images of abelian sheaves along a quasi-compact and quasi-separated morphism
of schemes commute with direct sums. -/
instance higherDirectImage_preservesColimitsOfShape_discrete
    {X S : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ S)
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.QuasiSeparated f] (p : ℕ)
    (α : Type u) :
    PreservesColimitsOfShape (Discrete α)
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f.base).rightDerived p) :=
  preservesColimitsOfShape_higherDirectImage f p (Discrete α) fun _ R _ _ _ ↦
    DCAG.Cohomology.DirectSum.preservesColimitsOfShape_discrete_Hfunctor R
      inferInstance inferInstance ⊤ isCompact_univ p α

end DCAG.Cohomology.SchemeColimits

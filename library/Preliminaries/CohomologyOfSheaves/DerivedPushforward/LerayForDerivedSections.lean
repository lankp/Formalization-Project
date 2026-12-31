/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/LerayForDerivedSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompositionUnconditional

/-!
# Derived sections of a derived pushforward

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. Let `V` be an open subset of `Y`. The
sections of `f_* F` over `V` are the sections of `F` over `f⁻¹(V)`. Correspondingly
`RΓ(f⁻¹(V), -) ≅ RΓ(V, Rf_*(-))` on `D(O_X)`.

## Main definitions

* `DCAG.Cohomology.DerivedSectionsLeray.derivedSectionsOverOpen`: the functor
  `RΓ(U, -) : D(O_X) ⥤ D(Γ(U, O_X))`.
* `DCAG.Cohomology.DerivedSectionsLeray.derivedPreimageSections`: the functor
  `RΓ(f⁻¹(V), -) : D(O_X) ⥤ D(Γ(V, O_Y))`.
* `DCAG.Cohomology.DerivedSectionsLeray.lerayComparison`: the comparison
  `RΓ(f⁻¹(V), -) ⟶ RΓ(V, Rf_*(-))`.

## Main results

* `DCAG.Cohomology.DerivedSectionsLeray.isIso_lerayComparison`: the comparison is an isomorphism.

## References

* [Stacks Project, Tag 0D5W](https://stacks.math.columbia.edu/tag/0D5W)
* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
  (derivedPushforward derivedPushforwardUnit exists_quasiIso_isKInjective
    isIso_derivedPushforwardUnit_app_of_isKInjective
    isRightDerivedFunctor_of_isIso_app_isKInjective)

namespace DCAG.Cohomology.DerivedSectionsLeray

universe u

attribute [local instance] HasDerivedCategory.standard

/-! ### Sections over an open and over its inverse image -/

/-- The sections over `U` of a sheaf of `O_X`-modules, as a module over `Γ(U, O_X)`. It is reducible
since it only abbreviates an evaluation functor. -/
abbrev sectionsOverOpen (X : RingedSpace.{u, u}) (U : Opens X.carrier) :
    SheafOfModules.{u} (structureSheafRing X) ⥤
      ModuleCat.{u} ((structureSheafRing X).obj.obj (op U)) :=
  SheafOfModules.evaluation (structureSheafRing X) (op U)

/-- Sections over an open form an additive functor: addition of sections of a sheaf of modules is
computed open by open. -/
instance sectionsOverOpen_additive (X : RingedSpace.{u, u}) (U : Opens X.carrier) :
    (sectionsOverOpen X U).Additive where
  map_add := rfl

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) (V : Opens Y.carrier)

/-- The sections over `f⁻¹(V)` of a sheaf of `O_X`-modules, as a module over `Γ(V, O_Y)`. It is
reducible since it only abbreviates a composite of functors. -/
abbrev preimageSections :
    SheafOfModules.{u} (structureSheafRing X) ⥤
      ModuleCat.{u} ((structureSheafRing Y).obj.obj (op V)) :=
  sectionsOverOpen X ((opensMap f).obj V) ⋙
    ModuleCat.restrictScalars ((structureSheafHom f).hom.app (op V)).hom

/-- Sections over an inverse image, with scalars restricted, form an additive functor. -/
instance preimageSections_additive : (preimageSections f V).Additive where
  map_add := rfl

/-! ### The derived functors -/

/-- The sections over `U` on the homotopy category of complexes of `O_X`-modules, with values in
`D(Γ(U, O_X))`. It is reducible since it only abbreviates a composite of functors. -/
abbrev homotopySectionsOverOpen (X : RingedSpace.{u, u}) (U : Opens X.carrier) :
    HomotopyCategory (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ) ⥤
      DerivedCategory (ModuleCat.{u} ((structureSheafRing X).obj.obj (op U))) :=
  (sectionsOverOpen X U).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

/-- The sections over `f⁻¹(V)` on the homotopy category of complexes of `O_X`-modules, with values
in `D(Γ(V, O_Y))`. It is reducible since it only abbreviates a composite of functors. -/
abbrev homotopyPreimageSections :
    HomotopyCategory (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ) ⥤
      DerivedCategory (ModuleCat.{u} ((structureSheafRing Y).obj.obj (op V))) :=
  (preimageSections f V).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

/-- Each functor on the homotopy category of complexes of modules on a ringed space has a pointwise
right derived functor. It is computed by K-injective resolutions. See [Stacks, Tag 079P]. -/
instance moduleSheaves_hasPointwiseRightDerivedFunctor (Z : RingedSpace.{u, u}) {H : Type (u + 1)}
    [Category.{u + 1} H]
    (F : HomotopyCategory (SheafOfModules.{u} (structureSheafRing Z)) (ComplexShape.up ℤ) ⥤ H) :
    F.HasPointwiseRightDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Z)) (ComplexShape.up ℤ)) :=
  (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{
      u, u + 1, u + 1, u + 1, u + 1, u + 1} F (exists_quasiIso_isKInjective Z)).1

/-- Every functor out of the homotopy category of complexes of modules on a ringed space has an
unbounded right derived functor. -/
instance moduleSheaves_hasRightDerivedFunctor (Z : RingedSpace.{u, u}) {H : Type (u + 1)}
    [Category.{u + 1} H]
    (F : HomotopyCategory (SheafOfModules.{u} (structureSheafRing Z)) (ComplexShape.up ℤ) ⥤ H) :
    F.HasRightDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Z)) (ComplexShape.up ℤ)) :=
  Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor _ _

/-- The derived sections `RΓ(U, -) : D(O_X) ⥤ D(Γ(U, O_X))` over an open subset. It is reducible
since it only abbreviates a right derived functor. -/
abbrev derivedSectionsOverOpen (X : RingedSpace.{u, u}) (U : Opens X.carrier) :
    DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
      DerivedCategory (ModuleCat.{u} ((structureSheafRing X).obj.obj (op U))) :=
  (homotopySectionsOverOpen X U).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ))

/-- The canonical morphism from the sections over `U` to the derived sections. It is reducible since
it only abbreviates the unit of a derived functor. -/
abbrev derivedSectionsOverOpenUnit (X : RingedSpace.{u, u}) (U : Opens X.carrier) :
    homotopySectionsOverOpen X U ⟶ DerivedCategory.Qh ⋙ derivedSectionsOverOpen X U :=
  (homotopySectionsOverOpen X U).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ))

/-- The derived sections `RΓ(f⁻¹(V), -) : D(O_X) ⥤ D(Γ(V, O_Y))`. It is reducible since it only
abbreviates a right derived functor. -/
abbrev derivedPreimageSections :
    DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
      DerivedCategory (ModuleCat.{u} ((structureSheafRing Y).obj.obj (op V))) :=
  (homotopyPreimageSections f V).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ))

/-- The canonical morphism from the sections over `f⁻¹(V)` to the derived sections. It is reducible
since it only abbreviates the unit of a derived functor. -/
abbrev derivedPreimageSectionsUnit :
    homotopyPreimageSections f V ⟶ DerivedCategory.Qh ⋙ derivedPreimageSections f V :=
  (homotopyPreimageSections f V).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ))

/-! ### Sections as a direct image to the Sierpiński space -/

/-- The classifying map of an open `V ⊆ Y`: the continuous map to the Sierpiński space sending a
point to the proposition that it lies in `V`. -/
private def openClassifierMap (Y : RingedSpace.{u, u}) (V : Opens Y.carrier) :
    Y.carrier ⟶ TopCat.of (ULift.{u} Prop) :=
  TopCat.ofHom ⟨fun y ↦ ⟨y ∈ V⟩, continuous_uliftUp.comp (continuous_Prop.mpr V.isOpen)⟩

/-- The Sierpiński space with the direct image of `O_Y` along the morphism given by `V`. -/
private def openClassifierSpace (Y : RingedSpace.{u, u}) (V : Opens Y.carrier) :
    RingedSpace.{u, u} where
  carrier := TopCat.of (ULift.{u} Prop)
  presheaf := (Opens.map (openClassifierMap Y V)).op ⋙ Y.presheaf
  IsSheaf := TopCat.Sheaf.pushforward_sheaf_of_sheaf (openClassifierMap Y V) Y.IsSheaf

/-- The morphism of ringed spaces classifying `V ⊆ Y`, with the identity on structure sheaves. -/
private def toOpenClassifier (Y : RingedSpace.{u, u}) (V : Opens Y.carrier) :
    Y ⟶ openClassifierSpace Y V :=
  ⟨{ base := openClassifierMap Y V, c := 𝟙 _ }⟩

/-- The proper nonempty open of the Sierpiński space.  Its inverse image under the classifying
map of `V` is `V`. -/
private def openClassifierPoint (Y : RingedSpace.{u, u}) (V : Opens Y.carrier) :
    Opens (openClassifierSpace Y V).carrier :=
  ⟨{p | p.down}, continuous_Prop.mp continuous_uliftDown⟩

private lemma openClassifierPoint_eq {Y : RingedSpace.{u, u}} {V : Opens Y.carrier}
    (p : openClassifierPoint Y V) : p = ⟨⟨True⟩, trivial⟩ :=
  Subtype.ext <| ULift.ext <| propext ⟨fun _ ↦ trivial, fun _ ↦ p.property⟩

private instance (Y : RingedSpace.{u, u}) (V : Opens Y.carrier) :
    Subsingleton (openClassifierPoint Y V) :=
  ⟨fun a b ↦ openClassifierPoint_eq a |>.trans (openClassifierPoint_eq b).symm⟩

private instance (Y : RingedSpace.{u, u}) (V : Opens Y.carrier) :
    Nonempty (openClassifierPoint Y V) := ⟨⟨⟨True⟩, trivial⟩⟩

/-- The functor of sections over an open subset with exactly one point preserves epimorphisms of
sheaves of modules. -/
private theorem preservesEpimorphisms_evaluation_of_subsingleton {Z : RingedSpace.{u, u}}
    (W : Opens Z.carrier) [Subsingleton W] [Nonempty W] :
    (SheafOfModules.evaluation.{u} (structureSheafRing Z) (op W)).PreservesEpimorphisms where
  preserves {M N} φ hφ := by
    rw [ModuleCat.epi_iff_surjective]
    intro t
    have hloc := (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u}
      ((SheafOfModules.toSheaf.{u} (structureSheafRing Z)).map φ)).mpr inferInstance
    obtain ⟨x, hx⟩ := ‹Nonempty W›
    obtain ⟨U, i, ⟨s, hs⟩, hxU⟩ := Presheaf.imageSieve_mem (Opens.grothendieckTopology Z.carrier)
      ((SheafOfModules.toSheaf.{u} (structureSheafRing Z)).map φ).hom t x hx
    have hUW : U = W := le_antisymm (leOfHom i) fun y hy ↦ by
      obtain rfl : y = x := congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : W) ⟨x, hx⟩)
      exact hxU
    subst U
    obtain rfl : i = 𝟙 W := Subsingleton.elim _ _
    exact ⟨s, by
      change φ.val.app (op W) s = t
      rwa [op_id, (((SheafOfModules.toSheaf.{u} (structureSheafRing Z)).obj N).obj).map_id] at hs⟩

/-- The sections over the open point of the Sierpiński space attached to `V`. It is reducible since
it only abbreviates `sectionsOverOpen`. -/
private abbrev openClassifierSections (Y : RingedSpace.{u, u}) (V : Opens Y.carrier) :
    SheafOfModules.{u} (structureSheafRing (openClassifierSpace Y V)) ⥤
      ModuleCat.{u} ((structureSheafRing Y).obj.obj (op V)) :=
  sectionsOverOpen (openClassifierSpace Y V) (openClassifierPoint Y V)

private instance openClassifierSections_additive
    (Y : RingedSpace.{u, u}) (V : Opens Y.carrier) :
    (openClassifierSections Y V).Additive where
  map_add := rfl

private instance openClassifierSections_preservesEpimorphisms
    (Y : RingedSpace.{u, u}) (V : Opens Y.carrier) :
    (openClassifierSections Y V).PreservesEpimorphisms :=
  preservesEpimorphisms_evaluation_of_subsingleton _

private instance openClassifierSections_preservesHomology
    (Y : RingedSpace.{u, u}) (V : Opens Y.carrier) :
    (openClassifierSections Y V).PreservesHomology :=
  have : ∀ {M N : SheafOfModules.{u} (structureSheafRing (openClassifierSpace Y V))} (φ : M ⟶ N),
      PreservesLimit (parallelPair φ 0) (openClassifierSections Y V) := fun {_ _} φ ↦
    show PreservesLimit (parallelPair φ 0)
      (sectionsOverOpen (openClassifierSpace Y V) (openClassifierPoint Y V)) from inferInstance
  Functor.preservesHomology_of_preservesEpis_and_kernels _

private instance openClassifierSections_preservesFiniteColimits
    (Y : RingedSpace.{u, u}) (V : Opens Y.carrier) :
    PreservesFiniteColimits (openClassifierSections Y V) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

private instance openClassifierSections_preservesFiniteLimits
    (Y : RingedSpace.{u, u}) (V : Opens Y.carrier) :
    PreservesFiniteLimits (openClassifierSections Y V) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

/-- Let `g` be the morphism from `Y` to the Sierpiński space given by `V`. The sections over `V` are
the sections of the direct image along `g` over the open point. -/
private def openClassifierSectionsIso (Y : RingedSpace.{u, u}) (V : Opens Y.carrier) :
    modulePushforward (toOpenClassifier Y V) ⋙ openClassifierSections Y V ≅
      sectionsOverOpen Y V :=
  Iso.refl _

private def openClassifierHomotopyIso (Y : RingedSpace.{u, u}) (V : Opens Y.carrier) :
    homotopySectionsOverOpen Y V ≅
      DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.pushforwardToDerivedCategory
          (toOpenClassifier Y V) ⋙
        (openClassifierSections Y V).mapDerivedCategory :=
  (Functor.isoWhiskerRight
      (Functor.mapHomotopyCategoryCompIso (openClassifierSectionsIso Y V) (ComplexShape.up ℤ))
      DerivedCategory.Qh).symm ≪≫
    Functor.isoWhiskerLeft
      ((modulePushforward (toOpenClassifier Y V)).mapHomotopyCategory (ComplexShape.up ℤ))
      (openClassifierSections Y V).mapDerivedCategoryFactorsh.symm

/-- The canonical morphism from the sections over `V` to `Rg_*` followed by the sections over the
open point. -/
private def openClassifierDerivedUnit (Y : RingedSpace.{u, u}) (V : Opens Y.carrier) :
    homotopySectionsOverOpen Y V ⟶ DerivedCategory.Qh ⋙
      (derivedPushforward (toOpenClassifier Y V) ⋙
        (openClassifierSections Y V).mapDerivedCategory) :=
  (openClassifierHomotopyIso Y V).hom ≫
    Functor.whiskerRight (derivedPushforwardUnit (toOpenClassifier Y V))
      (openClassifierSections Y V).mapDerivedCategory

/-- Wherever the unit of `Rg_*` is invertible, so is `openClassifierDerivedUnit`. -/
private theorem isIso_openClassifierDerivedUnit_app
    (Y : RingedSpace.{u, u}) (V : Opens Y.carrier)
    (K : HomotopyCategory (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ))
    (hK : IsIso ((derivedPushforwardUnit (toOpenClassifier Y V)).app K)) :
    IsIso ((openClassifierDerivedUnit Y V).app K) :=
  IsIso.comp_isIso' inferInstance
    (inferInstance : IsIso ((openClassifierSections Y V).mapDerivedCategory.map
      ((derivedPushforwardUnit (toOpenClassifier Y V)).app K)))

private theorem isRightDerivedFunctor_openClassifier
    (Y : RingedSpace.{u, u}) (V : Opens Y.carrier) :
    (derivedPushforward (toOpenClassifier Y V) ⋙
        (openClassifierSections Y V).mapDerivedCategory).IsRightDerivedFunctor
      (openClassifierDerivedUnit Y V)
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ)) :=
  isRightDerivedFunctor_of_isIso_app_isKInjective.{u, u + 1, u + 1, u + 1, u + 1, u + 1}
    _ (exists_quasiIso_isKInjective Y) DerivedCategory.Qh _ _ fun J hJ ↦
      isIso_openClassifierDerivedUnit_app Y V _
        (isIso_derivedPushforwardUnit_app_of_isKInjective (toOpenClassifier Y V) J hJ)

/-- For a K-injective complex `I` of `O_X`-modules, the morphism `Γ(V, f_* I) ⟶ RΓ(V, f_* I)` is an
isomorphism. -/
private theorem isIso_derivedSectionsOverOpenUnit_app_pushforward
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ) (hI : I.IsKInjective) :
    IsIso ((derivedSectionsOverOpenUnit Y V).app
      (((modulePushforward f).mapHomotopyCategory (ComplexShape.up ℤ)).obj
        ((HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing X))
          (ComplexShape.up ℤ)).obj I))) := by
  have hfac := fun K ↦ (derivedSectionsOverOpen Y V).rightDerived_fac_app
    (derivedSectionsOverOpenUnit Y V)
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ)) _
    (openClassifierDerivedUnit Y V) K
  have hdesc : IsIso ((derivedSectionsOverOpen Y V).rightDerivedDesc
      (derivedSectionsOverOpenUnit Y V)
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ)) _
      (openClassifierDerivedUnit Y V)) :=
    (Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc _ _ _ _
      (openClassifierDerivedUnit Y V)).1 (isRightDerivedFunctor_openClassifier Y V)
  have hunit := isIso_openClassifierDerivedUnit_app Y V _
    (DCAG.Cohomology.DerivedPushforwardComposition.pushforwardComputesDerived
      f (toOpenClassifier Y V) (derivedPushforward (toOpenClassifier Y V))
      (derivedPushforwardUnit (toOpenClassifier Y V)) I hI)
  exact (isIso_comp_right_iff _ _).mp (hfac _ ▸ hunit)

/-! ### The Leray comparison -/

/-- The equality `Γ(V, f_* F) = Γ(f⁻¹(V), F)` of `Γ(V, O_Y)`-modules, as an isomorphism of
functors. -/
def pushforwardPreimageSectionsIso :
    modulePushforward f ⋙ sectionsOverOpen Y V ≅ preimageSections f V :=
  Iso.refl _

/-- The canonical morphism from `Γ(f⁻¹(V), -) = Γ(V, f_*(-))` to `RΓ(V, Rf_*(-))`. -/
def lerayUnit :
    homotopyPreimageSections f V ⟶
      DerivedCategory.Qh ⋙ (derivedPushforward f ⋙ derivedSectionsOverOpen Y V) :=
  Functor.whiskerRight
      (Functor.mapHomotopyCategoryCompIso (pushforwardPreimageSectionsIso f V)
        (ComplexShape.up ℤ)).inv DerivedCategory.Qh ≫
    Functor.whiskerLeft ((modulePushforward f).mapHomotopyCategory (ComplexShape.up ℤ))
      (derivedSectionsOverOpenUnit Y V) ≫
    Functor.whiskerRight (derivedPushforwardUnit f) (derivedSectionsOverOpen Y V)

/-- The comparison `RΓ(f⁻¹(V), -) ⟶ RΓ(V, Rf_*(-))`. It is given by `lerayUnit` and the universal
property of the derived functor. -/
def lerayComparison :
    derivedPreimageSections f V ⟶ derivedPushforward f ⋙ derivedSectionsOverOpen Y V :=
  (derivedPreimageSections f V).rightDerivedDesc (derivedPreimageSectionsUnit f V)
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ)) _
    (lerayUnit f V)

/-- Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. For each open subset `V` of `Y`,
the comparison `RΓ(f⁻¹(V), -) ⟶ RΓ(V, Rf_*(-))` of functors `D(O_X) ⥤ D(Γ(V, O_Y))` is an
isomorphism. See [Stacks, Tag 0D5W]. -/
@[stacks 0D5W "over an open"]
theorem isIso_lerayComparison : IsIso (lerayComparison f V) := by
  have hderived : (derivedPushforward f ⋙ derivedSectionsOverOpen Y V).IsRightDerivedFunctor
      (lerayUnit f V)
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X))
        (ComplexShape.up ℤ)) := by
    refine isRightDerivedFunctor_of_isIso_app_isKInjective.{u, u + 1, u + 1, u + 1, u + 1, u + 1}
      _ (exists_quasiIso_isKInjective X) DerivedCategory.Qh _ _ fun I hI ↦ ?_
    have h₂ := isIso_derivedSectionsOverOpenUnit_app_pushforward f V I hI
    have h₃ := isIso_derivedPushforwardUnit_app_of_isKInjective f I hI
    change IsIso (DerivedCategory.Qh.map _ ≫ (derivedSectionsOverOpenUnit Y V).app _ ≫
      (derivedSectionsOverOpen Y V).map ((derivedPushforwardUnit f).app _))
    infer_instance
  exact (Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc _
    (derivedPreimageSectionsUnit f V) _ _ (lerayUnit f V)).1 hderived

/-- The canonical natural isomorphism `RΓ(V, -) ∘ Rf_* ≅ RΓ(f⁻¹ V, -)` ([Stacks, Tag 0D5W]). -/
def derivedSectionsPushforwardIso :
    derivedPushforward f ⋙ derivedSectionsOverOpen Y V ≅ derivedPreimageSections f V :=
  have := isIso_lerayComparison f V
  (asIso (lerayComparison f V)).symm

end DCAG.Cohomology.DerivedSectionsLeray

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/InternalHomAndFlatness/
InternalHomFilteredColimitsSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.InternalHomAndFlatness.InternalHomFilteredColimits
public import Preliminaries.SitesAndSheaves.QuasiCompact.LocallySurjectiveTransfer
public import Preliminaries.SitesAndSheaves.QuasiCompact.ObjectsAndColimits
import Preliminaries.Tags.StacksAttribute

/-!
# Homomorphisms from a finitely presented module and filtered colimits

## References

* [Stacks Project, Tag 0GN0](https://stacks.math.columbia.edu/tag/0GN0)
* [Stacks Project, Tag 0GMR](https://stacks.math.columbia.edu/tag/0GMR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

noncomputable section

namespace DCAG.SheafOfModules.InternalHom

universe u

section Sections

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (O : Sheaf J CommRingCat.{u})

attribute [local instance] _root_.SheafOfModules.monoidalCategorySheafTensor

/-- The global sections of a sheaf of modules are the morphisms from `O`, naturally. -/
def sectionsFunctorIsoCoyonedaUnit :
    _root_.SheafOfModules.sectionsFunctor.{u} (Tensor.ringSheaf O) ≅
      coyoneda.obj (Opposite.op (_root_.SheafOfModules.unit (Tensor.ringSheaf O))) :=
  NatIso.ofComponents (fun M ↦ (_root_.SheafOfModules.unitHomEquiv M).symm.toIso) (fun f ↦ by
    ext s
    exact (_root_.SheafOfModules.unitHomEquiv_symm_comp s f).symm)

variable (F : _root_.SheafOfModules.{u} (Tensor.ringSheaf O))

/-- Morphisms from `F ⊗ O` are morphisms from `O` to the internal Hom. -/
def coyonedaTensorUnitIsoInternalHomCoyoneda :
    coyoneda.obj (Opposite.op ((tensorLeft F).obj (𝟙_ _))) ≅
      internalHomSecondFunctor.{u, u, u, u} J O F ⋙
        coyoneda.obj (Opposite.op
          (𝟙_ (_root_.SheafOfModules.{u} (Tensor.ringSheaf O)))) :=
  NatIso.ofComponents
    (fun G ↦ ((reseatedTensorLeftAdjunction O F).homEquiv _ G).toIso)
    (fun g ↦ by
      ext φ
      exact (reseatedTensorLeftAdjunction O F).homEquiv_naturality_right φ g)

/-- Morphisms from `F` are the global sections of the internal Hom. -/
@[sga "3 III 0.6" "more general"]
def coyonedaIsoInternalHomSections :
    coyoneda.obj (Opposite.op F) ≅
      internalHomSecondFunctor.{u, u, u, u} J O F ⋙
        _root_.SheafOfModules.sectionsFunctor.{u} (Tensor.ringSheaf O) :=
  coyoneda.mapIso (ρ_ F).op ≪≫ coyonedaTensorUnitIsoInternalHomCoyoneda O F ≪≫
    Functor.isoWhiskerLeft _
      (eqToIso (congrArg (fun Z ↦ coyoneda.obj (Opposite.op Z))
          (_root_.SheafOfModules.tensorUnit_sheafTensor O)) ≪≫
        (sectionsFunctorIsoCoyonedaUnit O).symm)

end Sections

section RingedSite

variable (X : RingedSite.{u, u, u})

/-- The site is essentially small. -/
local instance essentiallySmallSite_sections : EssentiallySmall.{u} X.C :=
  essentiallySmallSelf.{u, u, u} X.C

/-- Presheaves of abelian groups have a sheafification. -/
local instance hasSheafifyAbelian_sections : HasSheafify X.J AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite.{u, u, u, u + 1, u} X.J _

/-- Sheafification inverts the locally bijective morphisms. -/
local instance wEqualsLocallyBijectiveAbelian_sections :
    X.J.WEqualsLocallyBijective AddCommGrpCat.{u} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{u, u, u, u + 1, u} X.J

/-- The functor from sheaves of modules to sheaves of abelian groups preserves colimits. -/
theorem toSheaf_preservesColimitsOfShape (K : Type u) [Category.{u} K] :
    PreservesColimitsOfShape K (_root_.SheafOfModules.toSheaf.{u} (Tensor.ringSheaf X.O)) := by
  rw [(PresheafOfModules.sheafificationAdjunction
    (𝟙 (Tensor.ringSheaf X.O).obj)).preservesColimitsOfShape_iff]
  exact preservesColimitsOfShape_of_natIso
    (PresheafOfModules.sheafificationCompToSheaf (𝟙 (Tensor.ringSheaf X.O).obj)).symm

/-- The functor from sheaves of abelian groups to sheaves of sets preserves filtered colimits. -/
theorem sheafCompose_forget_preservesColimitsOfShape (K : Type u) [Category.{u} K]
    [IsFiltered K] :
    PreservesColimitsOfShape K (sheafCompose X.J (forget AddCommGrpCat.{u})) := by
  rw [(sheafificationAdjunction X.J AddCommGrpCat.{u}).preservesColimitsOfShape_iff]
  exact preservesColimitsOfShape_of_natIso
    (sheafComposeNatIso X.J (forget AddCommGrpCat.{u})
      (sheafificationAdjunction X.J AddCommGrpCat.{u})
      (sheafificationAdjunction X.J (Type u)))

/-- Global sections of sheaves of modules commute with filtered colimits, if the site satisfies the
condition of Stacks, Tag 0GMR, part (4). -/
theorem sectionsFunctor_preservesColimitsOfShape (K : Type u) [Category.{u} K] [IsFiltered K]
    (hX : ∃ S : Set (Sheaf X.J (Type u)),
      (∀ H : Sheaf X.J (Type u), Sheaf.IsLocallySurjective (terminal.from H) →
          ∃ L ∈ S, Nonempty (L ⟶ H) ∧ Sheaf.IsLocallySurjective (terminal.from L)) ∧
        ∀ L ∈ S, Sheaf.IsQuasiCompact (L ⨯ L)) :
    PreservesColimitsOfShape K
      (_root_.SheafOfModules.sectionsFunctor.{u} (Tensor.ringSheaf X.O)) := by
  have hΓ : PreservesColimitsOfShape K (Sheaf.Γ X.J (Type u)) := by
    constructor
    intro D
    have : IsIso (colimit.post D (Sheaf.Γ X.J (Type u))) :=
      (isIso_iff_bijective _).mpr
        ((Sheaf.injective_and_bijective_colimit_post_globalSections X.J D).2.2.2 hX)
    exact preservesColimit_of_isIso_post _ _
  have _ := toSheaf_preservesColimitsOfShape X K
  have _ := sheafCompose_forget_preservesColimitsOfShape X K
  exact preservesColimitsOfShape_of_natIso
    (Functor.isoWhiskerLeft
      (_root_.SheafOfModules.toSheaf.{u} (Tensor.ringSheaf X.O) ⋙
        sheafCompose X.J (forget AddCommGrpCat.{u}))
      (Sheaf.ΓNatIsoSectionsFunctor X.J))

/-- If `F` is of finite presentation and the site satisfies the condition of Stacks, Tag 0GMR, part
(4), then `Hom(F, -)` commutes with filtered colimits. -/
@[stacks 0GN0, sga "4 VI 5.8" "special case"]
theorem coyoneda_preservesColimitsOfShape_of_isFinitePresentation
    (F : _root_.SheafOfModules.{u} (Tensor.ringSheaf X.O)) [F.IsFinitePresentation]
    (K : Type u) [Category.{u} K] [IsFiltered K]
    (hX : ∃ S : Set (Sheaf X.J (Type u)),
      (∀ H : Sheaf X.J (Type u), Sheaf.IsLocallySurjective (terminal.from H) →
          ∃ L ∈ S, Nonempty (L ⟶ H) ∧ Sheaf.IsLocallySurjective (terminal.from L)) ∧
        ∀ L ∈ S, Sheaf.IsQuasiCompact (L ⨯ L)) :
    PreservesColimitsOfShape K (coyoneda.obj (Opposite.op F)) := by
  have _ := internalHomSecondFunctor_preservesFilteredColimits X F K
  have _ := sectionsFunctor_preservesColimitsOfShape X K hX
  exact preservesColimitsOfShape_of_natIso (coyonedaIsoInternalHomSections X.O F).symm

end RingedSite

end DCAG.SheafOfModules.InternalHom

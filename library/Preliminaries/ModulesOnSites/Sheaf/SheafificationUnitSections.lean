/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SheafificationUnitSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.CommutativeAlgebra.TensorAlgebra.ToTensorPowerRange
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorExteriorSymmetricConstruction
public import Preliminaries.SitesAndSheaves.SheafSymmetricAlgebra.SheafifyRestrict

/-!
# The unit of sheafification on sections over an object
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite PresheafOfModules

namespace DCAG.PresheafOfModules

universe v u t a

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R₀ : Cᵒᵖ ⥤ RingCat.{t}} {R : Sheaf J RingCat.{t}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{a}] [HasWeakSheafify J AddCommGrpCat.{a}]

/-- The isomorphism of the sheafification of `M` with `N` sends the image of a section `s` to
`u(s)`. -/
theorem sheafificationIsoOfIsLocallyBijective_hom_sheafifyUnit
    {M : _root_.PresheafOfModules.{a} R₀} (N : SheafOfModules.{a} R)
    (u : M ⟶ (SheafOfModules.forget R ⋙ restrictScalars α).obj N)
    (hinj : _root_.PresheafOfModules.IsLocallyInjective J u)
    (hsurj : _root_.PresheafOfModules.IsLocallySurjective J u)
    (X : Cᵒᵖ) (s : M.obj X) :
    (sheafificationIsoOfIsLocallyBijective α N u hinj hsurj).hom.val.app X
        (Hom.app (sheafifyUnit α M) X s) = Hom.app u X s :=
  sheafifyCounitIso_map_comp_apply α N u X s

/-- If a locally bijective `u : M ⟶ N` to a sheaf is surjective over `X`, then so is the unit of
sheafification. -/
theorem surjective_sheafifyUnit_app_of_surjective
    {M : _root_.PresheafOfModules.{a} R₀} (N : SheafOfModules.{a} R)
    (u : M ⟶ (SheafOfModules.forget R ⋙ restrictScalars α).obj N)
    (hinj : _root_.PresheafOfModules.IsLocallyInjective J u)
    (hsurj : _root_.PresheafOfModules.IsLocallySurjective J u)
    (X : Cᵒᵖ) (hu : Function.Surjective (Hom.app u X)) :
    Function.Surjective (Hom.app (sheafifyUnit α M) X) := by
  set e := sheafificationIsoOfIsLocallyBijective α N u hinj hsurj with he
  intro y
  obtain ⟨s, hs⟩ := hu (e.hom.val.app X y)
  exact ⟨s, (Function.LeftInverse.injective (SheafOfModules.iso_inv_hom_app_apply e X))
    ((sheafificationIsoOfIsLocallyBijective_hom_sheafifyUnit α N u hinj hsurj X s).trans hs)⟩

/-- If the unit of sheafification is surjective over `X`, then so is each locally bijective `u : M ⟶
N` to a sheaf. -/
theorem surjective_app_of_surjective_sheafifyUnit_app
    {M : _root_.PresheafOfModules.{a} R₀} (N : SheafOfModules.{a} R)
    (u : M ⟶ (SheafOfModules.forget R ⋙ restrictScalars α).obj N)
    (hinj : _root_.PresheafOfModules.IsLocallyInjective J u)
    (hsurj : _root_.PresheafOfModules.IsLocallySurjective J u)
    (X : Cᵒᵖ) (h : Function.Surjective (Hom.app (sheafifyUnit α M) X)) :
    Function.Surjective (Hom.app u X) := by
  set e := sheafificationIsoOfIsLocallyBijective α N u hinj hsurj with he
  intro y
  obtain ⟨z, rfl⟩ := SheafOfModules.iso_hom_app_surjective e X y
  obtain ⟨s, rfl⟩ := h z
  exact ⟨s, (sheafificationIsoOfIsLocallyBijective_hom_sheafifyUnit α N u hinj hsurj X s).symm⟩

/-- A locally bijective `w : M ⟶ M'` that is surjective over `X` carries surjectivity of the unit
over `X`. -/
theorem surjective_sheafifyUnit_app_of_isLocallyBijective
    {M M' : _root_.PresheafOfModules.{a} R₀} (w : M ⟶ M')
    (hinj : _root_.PresheafOfModules.IsLocallyInjective J w)
    (hsurj : _root_.PresheafOfModules.IsLocallySurjective J w)
    (X : Cᵒᵖ) (h : Function.Surjective (Hom.app (sheafifyUnit α M) X)) :
    Function.Surjective (Hom.app (sheafifyUnit α M') X) := by
  have _hi := hinj
  have _hs := hsurj
  have _hiso := isIso_sheafification_map_of_isLocallyBijective α w
  set e : (_root_.PresheafOfModules.sheafification.{a} α).obj M ≅
      (_root_.PresheafOfModules.sheafification.{a} α).obj M' :=
    asIso ((_root_.PresheafOfModules.sheafification.{a} α).map w) with he
  intro y
  obtain ⟨z, rfl⟩ := SheafOfModules.iso_hom_app_surjective e X y
  obtain ⟨s, rfl⟩ := h z
  exact ⟨Hom.app w X s, (unit_naturality_apply w X s).symm⟩

/-- If a locally bijective `u : M ⟶ N` to a sheaf is injective over `X`, then so is the unit of
sheafification. -/
theorem injective_sheafifyUnit_app_of_injective
    {M : _root_.PresheafOfModules.{a} R₀} (N : SheafOfModules.{a} R)
    (u : M ⟶ (SheafOfModules.forget R ⋙ restrictScalars α).obj N)
    (hinj : _root_.PresheafOfModules.IsLocallyInjective J u)
    (hsurj : _root_.PresheafOfModules.IsLocallySurjective J u)
    (X : Cᵒᵖ) (hu : Function.Injective (Hom.app u X)) :
    Function.Injective (Hom.app (sheafifyUnit α M) X) := fun a b hab ↦
  hu ((sheafificationIsoOfIsLocallyBijective_hom_sheafifyUnit α N u hinj hsurj X a).symm.trans
    ((congrArg
        (fun z ↦ (sheafificationIsoOfIsLocallyBijective α N u hinj hsurj).hom.val.app X z)
        hab).trans
      (sheafificationIsoOfIsLocallyBijective_hom_sheafifyUnit α N u hinj hsurj X b)))

/-- If the unit of sheafification is injective over `X`, then so is each locally bijective `u : M ⟶
N` to a sheaf. -/
theorem injective_app_of_injective_sheafifyUnit_app
    {M : _root_.PresheafOfModules.{a} R₀} (N : SheafOfModules.{a} R)
    (u : M ⟶ (SheafOfModules.forget R ⋙ restrictScalars α).obj N)
    (hinj : _root_.PresheafOfModules.IsLocallyInjective J u)
    (hsurj : _root_.PresheafOfModules.IsLocallySurjective J u)
    (X : Cᵒᵖ) (h : Function.Injective (Hom.app (sheafifyUnit α M) X)) :
    Function.Injective (Hom.app u X) := by
  set e := sheafificationIsoOfIsLocallyBijective α N u hinj hsurj with he
  intro a b hab
  exact h ((Function.LeftInverse.injective (SheafOfModules.iso_inv_hom_app_apply e X))
    ((sheafificationIsoOfIsLocallyBijective_hom_sheafifyUnit α N u hinj hsurj X a).trans
      (hab.trans
        (sheafificationIsoOfIsLocallyBijective_hom_sheafifyUnit α N u hinj hsurj X b).symm)))

/-- The unit of sheafification is bijective over `X` if and only if a locally bijective `u : M ⟶ N`
to a sheaf is. -/
theorem bijective_sheafifyUnit_app_iff
    {M : _root_.PresheafOfModules.{a} R₀} (N : SheafOfModules.{a} R)
    (u : M ⟶ (SheafOfModules.forget R ⋙ restrictScalars α).obj N)
    (hinj : _root_.PresheafOfModules.IsLocallyInjective J u)
    (hsurj : _root_.PresheafOfModules.IsLocallySurjective J u)
    (X : Cᵒᵖ) :
    Function.Bijective (Hom.app (sheafifyUnit α M) X) ↔ Function.Bijective (Hom.app u X) :=
  ⟨fun h ↦ ⟨injective_app_of_injective_sheafifyUnit_app α N u hinj hsurj X h.1,
      surjective_app_of_surjective_sheafifyUnit_app α N u hinj hsurj X h.2⟩,
    fun h ↦ ⟨injective_sheafifyUnit_app_of_injective α N u hinj hsurj X h.1,
      surjective_sheafifyUnit_app_of_surjective α N u hinj hsurj X h.2⟩⟩

/-- A locally bijective `w : M ⟶ M'` that is surjective over `X` carries bijectivity of the unit
over `X`. -/
theorem bijective_sheafifyUnit_app_of_isLocallyBijective
    {M M' : _root_.PresheafOfModules.{a} R₀} (w : M ⟶ M')
    (hinj : _root_.PresheafOfModules.IsLocallyInjective J w)
    (hsurj : _root_.PresheafOfModules.IsLocallySurjective J w)
    (X : Cᵒᵖ) (h : Function.Bijective (Hom.app (sheafifyUnit α M) X))
    (hw : Function.Surjective (Hom.app w X)) :
    Function.Bijective (Hom.app (sheafifyUnit α M') X) := by
  have _hi := hinj
  have _hs := hsurj
  have _hiso := isIso_sheafification_map_of_isLocallyBijective α w
  set e : (_root_.PresheafOfModules.sheafification.{a} α).obj M ≅
      (_root_.PresheafOfModules.sheafification.{a} α).obj M' :=
    asIso ((_root_.PresheafOfModules.sheafification.{a} α).map w) with he
  refine ⟨?_, surjective_sheafifyUnit_app_of_isLocallyBijective α w hinj hsurj X h.2⟩
  intro a b hab
  obtain ⟨a₀, rfl⟩ := hw a
  obtain ⟨b₀, rfl⟩ := hw b
  refine congrArg (Hom.app w X) (h.1 ?_)
  exact (Function.LeftInverse.injective (SheafOfModules.iso_inv_hom_app_apply e X))
    ((unit_naturality_apply w X a₀).trans (hab.trans (unit_naturality_apply w X b₀).symm))

end DCAG.PresheafOfModules

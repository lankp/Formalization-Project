/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/Meromorphic/DenominatorsInclusion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.Categories.Functor.Bifunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPower
public import SchemeTheory.Divisors.Meromorphic.Denominators

/-!
# The ideal of denominators is an ideal

For an invertible sheaf `L` on a scheme `X` the map `L ⟶ K_X(L)` is injective, and so is the map
from the ideal of denominators of a meromorphic section to `𝒪_X`.

## Main definitions

* `DCAG.Sheaves.RingedToposModules.toExtendScalars`: the map `x ↦ 1 ⊗ x` to the extension of
  scalars of a presheaf of modules.

## Main results

* `AlgebraicGeometry.mono_toMeromorphicSectionSheafAsModule`: `L ⟶ K_X(L)` is a monomorphism.
* `AlgebraicGeometry.denominatorIdeal_inclusion_mono`: the ideal of denominators maps injectively
  to `𝒪_X`.
* `CategoryTheory.Adjunction.mono_unit_app_of_map_injective`: the unit of an adjunction at `X` is a
  monomorphism if the left adjoint is injective on maps to `X`.
* `DCAG.Sheaves.RingedToposModules.mono_unit_of_isLocallyInjective`: the unit of extension of
  scalars is a monomorphism where `x ↦ 1 ⊗ x` is locally injective.
* `DCAG.Sheaves.RingedToposModules.isLocallyInjective_unitHom`: it is so for an invertible module
  and an injective map of rings.

## References

* [Stacks Project, Tag 02P0](https://stacks.math.columbia.edu/tag/02P0)
* [Stacks Project, Tag 03CU](https://stacks.math.columbia.edu/tag/03CU)
* [Stacks Project, Tag 03CZ](https://stacks.math.columbia.edu/tag/03CZ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MonoidalCategory TensorProduct

universe v u

namespace CategoryTheory.Adjunction

/-- The unit of an adjunction at `X` is a monomorphism as soon as the left adjoint is injective
on morphisms with target `X`. Both conditions say that `u ↦ u ≫ unit` is injective, the
hom-equivalence identifying that map with `F.map`. -/
theorem mono_unit_app_of_map_injective {A B : Type*} [Category A] [Category B]
    {F : A ⥤ B} {G : B ⥤ A} (adj : F ⊣ G) (X : A)
    (h : ∀ (W : A) (p q : W ⟶ X), F.map p = F.map q → p = q) :
    Mono (adj.unit.app X) where
  right_cancellation {W} p q hpq := by
    refine h W p q ((adj.homEquiv W (F.obj X)).injective ?_)
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, adj.unit_naturality p,
      adj.unit_naturality q]
    exact hpq

end CategoryTheory.Adjunction

namespace DCAG.PresheafOfModules.ChangeOfRings

/-- Extension of scalars acts on a pure tensor by acting on the second factor. -/
lemma changeOfRings_map_app_tmul {C : Type u} [Category.{v} C]
    {O₁ O₂ : Cᵒᵖ ⥤ CommRingCat.{u}} (θ : O₁ ⟶ O₂)
    {G H : DCAG.PresheafOfModules.ChangeOfRings.PMod O₁} (φ : G ⟶ H) (X : Cᵒᵖ) (a : O₂.obj X) (x :
      G.obj X) :
    letI := (θ.app X).hom.toAlgebra
    (((DCAG.PresheafOfModules.ChangeOfRings.changeOfRings θ).map φ).app X).hom (a ⊗ₜ[O₁.obj X] x)
      = a ⊗ₜ[O₁.obj X] ((φ.app X).hom x) :=
  DCAG.PresheafOfModules.ChangeOfRings.cofHom_app_tmul θ φ X a x

end DCAG.PresheafOfModules.ChangeOfRings

namespace DCAG.Sheaves.RingedToposModules

section General

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  {A₁ A₂ : Cᵒᵖ ⥤ CommRingCat.{u}} (θ : A₁ ⟶ A₂)
  (h₁ : Presheaf.IsSheaf J (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf A₁))
  (h₂ : Presheaf.IsSheaf J (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf A₂))
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify J AddCommGrpCat.{u}]

/-- The canonical map `N ⟶ (A₂ ⊗[A₁] N)^#` into the sheafified extension of scalars: `x ↦ 1 ⊗ x`
followed by the sheafification unit. -/
def toExtendScalars (N : DCAG.PresheafOfModules.ChangeOfRings.PMod A₁) :
    N ⟶ (DCAG.PresheafOfModules.ChangeOfRings.restrictScalars θ).obj
      ((SheafOfModules.forget (commRingSheaf J A₂ h₂) ⋙
        PresheafOfModules.restrictScalars (𝟙 (commRingSheaf J A₂ h₂).obj)).obj
          ((PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).obj
            ((DCAG.PresheafOfModules.ChangeOfRings.changeOfRings θ).obj N))) :=
  DCAG.PresheafOfModules.ChangeOfRings.unitHom θ
    ((PresheafOfModules.sheafificationAdjunction (R := commRingSheaf J A₂ h₂)
      (𝟙 _)).unit.app ((DCAG.PresheafOfModules.ChangeOfRings.changeOfRings θ).obj N))

/-- On sections over `V`, `toExtendScalars` sends `x` to the image of `1 ⊗ x` under the
sheafification unit. -/
lemma toExtendScalars_app_apply (N : DCAG.PresheafOfModules.ChangeOfRings.PMod A₁) (V : Cᵒᵖ) (x :
  N.obj V) :
    letI := (θ.app V).hom.toAlgebra
    ((toExtendScalars J θ h₂ N).app V).hom x =
      (((PresheafOfModules.sheafificationAdjunction (R := commRingSheaf J A₂ h₂)
        (𝟙 _)).unit.app ((DCAG.PresheafOfModules.ChangeOfRings.changeOfRings θ).obj N)).app V).hom
          ((1 : A₂.obj V) ⊗ₜ[A₁.obj V] x) := by
  let := (θ.app V).hom.toAlgebra
  exact DCAG.PresheafOfModules.ChangeOfRings.unitApp_apply θ _ V x

/-- `toExtendScalars` is the map `x ↦ 1 ⊗ x` followed by the restriction of scalars of the
sheafification unit. -/
lemma toExtendScalars_eq (N : DCAG.PresheafOfModules.ChangeOfRings.PMod A₁) :
    toExtendScalars J θ h₂ N = DCAG.PresheafOfModules.ChangeOfRings.unitHom θ (𝟙 _) ≫
      (DCAG.PresheafOfModules.ChangeOfRings.restrictScalars θ).map
        ((PresheafOfModules.sheafificationAdjunction
          (R := commRingSheaf J A₂ h₂) (𝟙 _)).unit.app
            ((DCAG.PresheafOfModules.ChangeOfRings.changeOfRings θ).obj N)) := rfl

/-- If `x ↦ 1 ⊗ x` into the sheafified extension of scalars is injective on sections over every
object, then extension of scalars is injective on morphisms with target `L`. -/
theorem extendScalars_map_injective
    {M L : SheafOfModules.{u} (commRingSheaf J A₁ h₁)}
    (hinj : ∀ V, Function.Injective ((toExtendScalars J θ h₂ L.val).app V).hom)
    (p q : M ⟶ L)
    (hpq : (extendScalars J θ h₁ h₂).map p = (extendScalars J θ h₁ h₂).map q) : p = q := by
  apply (SheafOfModules.fullyFaithfulForget (commRingSheaf J A₁ h₁)).map_injective
  refine PresheafOfModules.hom_ext fun V ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  let := (θ.app V).hom.toAlgebra
  set fp := (DCAG.PresheafOfModules.ChangeOfRings.changeOfRings θ).map
    ((SheafOfModules.forget (commRingSheaf J A₁ h₁)).map p) with hfp
  set fq := (DCAG.PresheafOfModules.ChangeOfRings.changeOfRings θ).map
    ((SheafOfModules.forget (commRingSheaf J A₁ h₁)).map q) with hfq
  set un := (PresheafOfModules.sheafificationAdjunction
    (R := commRingSheaf J A₂ h₂) (𝟙 _)).unit.app
      ((DCAG.PresheafOfModules.ChangeOfRings.changeOfRings θ).obj L.val) with hun
  have hpq' : (PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).map fp =
      (PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).map fq := hpq
  have h1 := (PresheafOfModules.sheafificationAdjunction
    (R := commRingSheaf J A₂ h₂) (𝟙 _)).unit_naturality fp
  have h2 := (PresheafOfModules.sheafificationAdjunction
    (R := commRingSheaf J A₂ h₂) (𝟙 _)).unit_naturality fq
  rw [hpq'] at h1
  have hC := congrArg (fun (m : _ ⟶ _) ↦ (m.app V).hom ((1 : A₂.obj V) ⊗ₜ[A₁.obj V] x))
    (h1.symm.trans h2)
  have hA : ∀ f : M ⟶ L, (un.app V).hom
      ((((DCAG.PresheafOfModules.ChangeOfRings.changeOfRings θ).map
        ((SheafOfModules.forget (commRingSheaf J A₁ h₁)).map f)).app V).hom
          ((1 : A₂.obj V) ⊗ₜ[A₁.obj V] x)) =
      (un.app V).hom ((1 : A₂.obj V) ⊗ₜ[A₁.obj V]
        (((SheafOfModules.forget (commRingSheaf J A₁ h₁)).map f).app V).hom x) := fun f ↦
    congrArg _ (DCAG.PresheafOfModules.ChangeOfRings.changeOfRings_map_app_tmul θ _ V 1 x)
  refine hinj V ((toExtendScalars_app_apply J θ h₂ L.val V _).trans
    (((hA p).symm.trans (hC.trans (hA q))).trans
      (toExtendScalars_app_apply J θ h₂ L.val V _).symm))

/-- The unit of the change-of-rings adjunction at `L` is a monomorphism as soon as `x ↦ 1 ⊗ x`
is injective on sections of `L` over every object. -/
theorem mono_extendRestrictScalarsAdjunction_unit_app
    (L : SheafOfModules.{u} (commRingSheaf J A₁ h₁))
    (hinj : ∀ V, Function.Injective ((toExtendScalars J θ h₂ L.val).app V).hom) :
    Mono ((extendRestrictScalarsAdjunction J θ h₁ h₂).unit.app L) :=
  Adjunction.mono_unit_app_of_map_injective _ L
    fun _ p q h ↦ extendScalars_map_injective J θ h₁ h₂ hinj p q h

/-- Over a sheaf `L`, local injectivity of the map into the sheafified extension of scalars is
injectivity on sections. -/
theorem toExtendScalars_app_injective (L : SheafOfModules.{u} (commRingSheaf J A₁ h₁))
    (h : Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf _).map (toExtendScalars J θ h₂ L.val))) (V : Cᵒᵖ) :
    Function.Injective ((toExtendScalars J θ h₂ L.val).app V).hom := by
  have hsep : Presieve.IsSeparated J
      ((PresheafOfModules.toPresheaf (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf A₁)).obj
        L.val ⋙
        forget AddCommGrpCat) := by
    refine Presieve.IsSheaf.isSeparated ((CategoryTheory.isSheaf_iff_isSheaf_of_type J _).mp ?_)
    exact ((sheafCompose J (forget AddCommGrpCat.{u})).obj
      (⟨(PresheafOfModules.toPresheaf (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf A₁)).obj
        L.val, L.isSheaf⟩ :
        Sheaf J AddCommGrpCat.{u})).2
  exact (Presheaf.isLocallyInjective_iff_injective_of_separated J _ hsep).mp h V

/-- The unit of the change-of-rings adjunction at `L` is a monomorphism as soon as the presheaf
map `x ↦ 1 ⊗ x` is locally injective. -/
theorem mono_unit_of_isLocallyInjective (L : SheafOfModules.{u} (commRingSheaf J A₁ h₁))
    (hnu : Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf _).map
      (DCAG.PresheafOfModules.ChangeOfRings.unitHom θ (𝟙
        ((DCAG.PresheafOfModules.ChangeOfRings.changeOfRings θ).obj L.val))))) :
    Mono ((extendRestrictScalarsAdjunction J θ h₁ h₂).unit.app L) := by
  have := hnu
  have hsh : Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf A₁)).map
        ((DCAG.PresheafOfModules.ChangeOfRings.restrictScalars θ).map
          ((PresheafOfModules.sheafificationAdjunction (R := commRingSheaf J A₂ h₂)
            (𝟙 _)).unit.app ((DCAG.PresheafOfModules.ChangeOfRings.changeOfRings θ).obj L.val))))
              := by
    change Presheaf.IsLocallyInjective J
      (CategoryTheory.toSheafify J ((DCAG.PresheafOfModules.ChangeOfRings.changeOfRings θ).obj
        L.val).presheaf)
    infer_instance
  refine mono_extendRestrictScalarsAdjunction_unit_app J θ h₁ h₂ L fun V ↦
    toExtendScalars_app_injective J θ h₁ h₂ L ?_ V
  rw [toExtendScalars_eq, Functor.map_comp]
  infer_instance

end General

section Small

open DCAG.PresheafOfModules.ChangeOfRings (ringPresheaf unitHom changeOfRings PMod restrictScalars
  unitApp_apply)
open DCAG.SheafOfModules.TensorSheafification (structureSheaf sheafify sheafifyAdjunction)

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
  {A₁ A₂ : Cᵒᵖ ⥤ CommRingCat.{u}} (θ : A₁ ⟶ A₂)
  (h₁ : Presheaf.IsSheaf J (ringPresheaf A₁))
  (h₂ : Presheaf.IsSheaf J (ringPresheaf A₂))
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify J AddCommGrpCat.{u}]

/-- The monoidal structure on presheaves of `A₁`-modules. -/
noncomputable local instance instMonoidalCategoryPresheafOfModulesRingPresheaf :
    MonoidalCategory (PresheafOfModules.{u} (ringPresheaf
      A₁)) := inferInstance

/-- `A₂`, read as a presheaf of `A₁`-modules along `θ`. -/
def ringMod : PMod A₁ :=
  (restrictScalars θ).obj (PresheafOfModules.unit
    (ringPresheaf A₂))

/-- The unit section of `A₂` read as a presheaf of `A₁`-modules. -/
def ringModOne : (ringMod θ).sections :=
  PresheafOfModules.sectionsMk (fun X ↦ (1 : A₂.obj X))
    (fun {_ _} f ↦ PresheafOfModules.unit_map_one
      (ringPresheaf A₂) f)

/-- `θ`, read as a morphism of presheaves of `A₁`-modules `A₁ ⟶ A₂`. -/
def ringModHom : PresheafOfModules.unit (ringPresheaf A₁) ⟶
  ringMod θ :=
  (ringMod θ).unitHomEquiv.symm (ringModOne θ)

/-- On sections over `X`, `ringModHom θ` is `θ`. -/
lemma ringModHom_app_apply (X : Cᵒᵖ) (a : A₁.obj X) :
    ((ringModHom θ).app X).hom a = (θ.app X).hom a := by
  have h : ((ringModHom θ).app X).hom a = (θ.app X).hom a * (1 : A₂.obj X) := rfl
  rw [h, mul_one]

/-- The map `x ↦ 1 ⊗ x` into the extension of scalars is the left unitor followed by tensoring
`θ` on the right by `N`. -/
lemma unitHom_eq (N : PMod A₁) :
    unitHom θ (𝟙
      ((changeOfRings θ).obj N)) =
      (λ_ N).inv ≫ (ringModHom θ ▷ N) := by
  refine PresheafOfModules.hom_ext fun V ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  let := (θ.app V).hom.toAlgebra
  have hL : ((unitHom θ (𝟙
    ((changeOfRings θ).obj N))).app V).hom x
      = (1 : A₂.obj V) ⊗ₜ[A₁.obj V] x := unitApp_apply θ (𝟙
        _) V x
  have hR : (((λ_ N).inv ≫ (ringModHom θ ▷ N)).app V).hom x
      = ((ringModHom θ).app V).hom (1 : A₁.obj V) ⊗ₜ[A₁.obj V] x := rfl
  rw [hL]
  exact (hR.trans (congrArg (fun z : A₂.obj V ↦ z ⊗ₜ[A₁.obj V] x)
    ((ringModHom_app_apply θ V 1).trans (map_one (θ.app V).hom)))).symm

/-- A morphism of presheaves of modules whose sheafification is a monomorphism is locally
injective. -/
theorem isLocallyInjective_of_mono_sheafify
    {M N : PresheafOfModules.{u} (structureSheaf A₁ h₁).obj} (f : M ⟶ N)
    (hf : Mono ((sheafify A₁ h₁).map f)) :
    Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf (structureSheaf A₁ h₁).obj).map f) := by
  let T := PresheafOfModules.toPresheaf (structureSheaf A₁ h₁).obj
  let G := SheafOfModules.forget (structureSheaf A₁ h₁) ⋙
    PresheafOfModules.restrictScalars (𝟙 (structureSheaf A₁ h₁).obj)
  have hA : Presheaf.IsLocallyInjective J (T.map ((sheafifyAdjunction A₁ h₁).unit.app M)) := by
    change Presheaf.IsLocallyInjective J (CategoryTheory.toSheafify J M.presheaf)
    infer_instance
  have hB : Presheaf.IsLocallyInjective J (T.map (G.map ((sheafify A₁ h₁).map f))) :=
    Presheaf.isLocallyInjective_of_injective J _ fun V ↦ SheafOfModules.app_injective_of_mono hf V
  have fac : T.map f ≫ T.map ((sheafifyAdjunction A₁ h₁).unit.app N) =
      T.map ((sheafifyAdjunction A₁ h₁).unit.app M) ≫ T.map (G.map ((sheafify A₁ h₁).map f)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ ((sheafifyAdjunction A₁ h₁).unit_naturality f).symm
  exact Presheaf.isLocallyInjective_of_isLocallyInjective_fac J fac

/-- `A₂`, read as a sheaf of `A₁`-modules along `θ`. -/
def ringModSheaf : SheafOfModules.{u} (commRingSheaf J A₁ h₁) :=
  (SheafOfModules.restrictScalars (commRingSheafMap J θ h₁ h₂)).obj
    (SheafOfModules.unit (commRingSheaf J A₂ h₂))

/-- `θ`, read as a morphism of sheaves of `A₁`-modules `A₁ ⟶ A₂`. -/
def ringModSheafHom :
    SheafOfModules.unit (commRingSheaf J A₁ h₁) ⟶ ringModSheaf J θ h₁ h₂ :=
  (SheafOfModules.fullyFaithfulForget (commRingSheaf J A₁ h₁)).preimage (ringModHom θ)

omit [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify J AddCommGrpCat.{u}] in
/-- The underlying morphism of presheaves of `ringModSheafHom` is `ringModHom θ`. -/
lemma forget_map_ringModSheafHom :
    (SheafOfModules.forget (commRingSheaf J A₁ h₁)).map (ringModSheafHom J θ h₁ h₂) =
      ringModHom θ :=
  (SheafOfModules.fullyFaithfulForget (commRingSheaf J A₁ h₁)).map_preimage _

omit [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify J AddCommGrpCat.{u}] in
/-- If `θ` is injective on sections over every object, then `ringModSheafHom` is a
monomorphism. -/
lemma mono_ringModSheafHom (hθ : ∀ V : Cᵒᵖ, Function.Injective (θ.app V).hom) :
    Mono (ringModSheafHom J θ h₁ h₂) := by
  refine SheafOfModules.mono_of_forall_app_injective _ fun V a b hab ↦ ?_
  refine hθ V ?_
  have ha : ((ringModHom θ).app V).hom a = (θ.app V).hom a := ringModHom_app_apply θ V a
  have hb : ((ringModHom θ).app V).hom b = (θ.app V).hom b := ringModHom_app_apply θ V b
  exact ha.symm.trans (hab.trans hb)

/-- A morphism of presheaves of modules becomes a monomorphism under the sealed sheafification iff
it does under Mathlib's sheafification: the two functors are isomorphic. -/
private lemma mono_sheafification_map_iff (R : Sheaf J CommRingCat.{u})
    {M N : PresheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj} (f : M ⟶ N) :
    Mono ((DCAG.SheafOfModules.Tensor.sheafification R).map f) ↔
      Mono ((PresheafOfModules.sheafification
        (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).map f) := by
  constructor <;> intro
  · rw [← NatIso.naturality_2 (DCAG.SheafOfModules.Tensor.sheafificationIso R) f]
    infer_instance
  · rw [← NatIso.naturality_1 (DCAG.SheafOfModules.Tensor.sheafificationIso R) f]
    infer_instance

/-- If `θ` is injective on sections and `L` is invertible, then the sheafification of `θ ⊗ L` is a
monomorphism. -/
private lemma mono_sheafify_map_ringModHom_whiskerRight
    (h₂ : Presheaf.IsSheaf J (ringPresheaf A₂)) (L : SheafOfModules.{u} (commRingSheaf J A₁ h₁))
    (hL : DCAG.SheafOfModules.IsInvertible A₁ h₁ L)
    (hθ : ∀ V : Cᵒᵖ, Function.Injective (θ.app V).hom) :
    Mono ((sheafify A₁ h₁).map (ringModHom θ ▷ L.val)) := by
  have := hL
  let tensorRing : Sheaf J CommRingCat.{u} :=
    ⟨A₁, Presheaf.isSheaf_of_isSheaf_comp _ A₁ (forget₂ CommRingCat RingCat) h₁⟩
  have : ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} tensorRing).flip.obj
      L).IsEquivalence :=
    (DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor_iff A₁ h₁ L).mpr
      (DCAG.SheafOfModules.tensorLeftFunctor_isEquivalence A₁ h₁ L)
  have hmono : Mono (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      tensorRing).flip.obj L).map (ringModSheafHom J θ h₁ h₂)) :=
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} tensorRing).flip.obj
      L).mono_map_iff_mono (ringModSheafHom J θ h₁ h₂)).mpr (mono_ringModSheafHom J θ h₁ h₂ hθ)
  rw [← forget_map_ringModSheafHom J θ h₁ h₂]
  exact (mono_sheafification_map_iff J tensorRing _).mp hmono

include h₂ in
/-- For an invertible sheaf of `A₁`-modules `L` and a morphism of sheaves of rings `θ` which is
injective on sections, the map `x ↦ 1 ⊗ x` from `L` into the extension of scalars is locally
injective. -/
theorem isLocallyInjective_unitHom
    (L : SheafOfModules.{u} (commRingSheaf J A₁ h₁))
    (hL : DCAG.SheafOfModules.IsInvertible A₁ h₁ L)
    (hθ : ∀ V : Cᵒᵖ, Function.Injective (θ.app V).hom) :
    Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf (structureSheaf A₁ h₁).obj).map
        (unitHom θ (𝟙 ((changeOfRings θ).obj L.val)))) := by
  let T := PresheafOfModules.toPresheaf (structureSheaf A₁ h₁).obj
  have h₃ : Presheaf.IsLocallyInjective J (T.map (ringModHom θ ▷ L.val)) :=
    isLocallyInjective_of_mono_sheafify J h₁ _
      (mono_sheafify_map_ringModHom_whiskerRight J θ h₁ h₂ L hL hθ)
  have h₄ : Presheaf.IsLocallyInjective J (T.map (λ_ L.val).inv) := by
    have hunit : ∀ (V : Cᵒᵖ) (z : L.val.obj V),
        (((λ_ L.val).hom).app V).hom ((((λ_ L.val).inv).app V).hom z) = z := fun V z ↦
      congrArg (fun (m : L.val ⟶ L.val) ↦ (m.app V).hom z) (λ_ L.val).inv_hom_id
    exact Presheaf.isLocallyInjective_of_injective J _ fun V a b hab ↦
      (hunit V a).symm.trans ((congrArg _ hab).trans (hunit V b))
  rw [show T.map (unitHom θ (𝟙 ((changeOfRings θ).obj L.val))) =
      T.map (λ_ L.val).inv ≫ T.map (ringModHom θ ▷ L.val) from
    (congrArg _ (unitHom_eq θ L.val)).trans (Functor.map_comp _ _ _)]
  exact Presheaf.isLocallyInjective_comp J (T.map (λ_ L.val).inv) (T.map (ringModHom θ ▷ L.val))

end Small

end DCAG.Sheaves.RingedToposModules

namespace AlgebraicGeometry

variable (X : Scheme.{u})

/-- The canonical map from an invertible sheaf of modules to its sheaf of meromorphic sections
is a monomorphism: it is the unit of extension of scalars along the injection
`𝒪_X ⟶ K_X`, and tensoring by an invertible module preserves that injectivity. -/
theorem mono_toMeromorphicSectionSheafAsModule
    (L : SheafOfModules.{u}
      (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X) X.sheaf))
    (hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj
      (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X) X.sheaf).property
        L) :
    Mono (toMeromorphicSectionSheafAsModule X L) :=
  DCAG.Sheaves.RingedToposModules.mono_unit_of_isLocallyInjective
    (Opens.grothendieckTopology X) X.toTotalQuotientSheaf.hom
    (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X) X.sheaf).property
    (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X)
      X.totalQuotientSheaf).property L
    (DCAG.Sheaves.RingedToposModules.isLocallyInjective_unitHom
      (Opens.grothendieckTopology X) X.toTotalQuotientSheaf.hom
      (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X) X.sheaf).property
      (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X)
        X.totalQuotientSheaf).property
      L hL fun V ↦ toTotalQuotientSheaf_app_injective X V.unop)

/-- For an invertible module `L` and a meromorphic section `s` of `L`, the ideal of denominators of
`s` embeds in the structure sheaf ([Stacks, Tag 02P0]). -/
@[stacks 02P0 "inclusion is injective"]
theorem denominatorIdeal_inclusion_mono
    (L : SheafOfModules.{u}
      (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X) X.sheaf))
    (s : MeromorphicSection X.sheaf L)
    (hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj
      (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X) X.sheaf).property
        L) :
    Mono (denominatorIdealι X L s) := by
  have := mono_toMeromorphicSectionSheafAsModule X L hL
  exact pullback.fst_of_mono

end AlgebraicGeometry

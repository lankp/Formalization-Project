/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ClosedImmersionRightAdjointSheafHomLocallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ClosedImmersionTwistedInverseImageLocallySmall
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportQuasicoherentAnyModel
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint

/-!
# The right adjoint of pushforward along a closed immersion is derived sheaf Hom

Let `i : Z ⟶ W` be a pseudo-coherent closed immersion of schemes and `a` a right adjoint of `Ri_* :
D_QCoh(𝒪_Z) ⥤ D_QCoh(𝒪_W)`.  Then `a(K) ≅ R𝓗om(𝒪_Z, K)` for all `K` in `D⁺_QCoh(𝒪_W)`: both
represent the same functor on `D_QCoh(𝒪_Z)`.

## Main definitions

* `DCAG.Duality.LocallySmall.rightAdjointToDerivedSheafHom`: the comparison map `a(K) ⟶ R𝓗om(𝒪_Z,
  K)`.

## Main results

* `DCAG.Duality.LocallySmall.derivedCategoryB_derivedSheafHomExactSupport_obj`: `R𝓗om(𝒪_Z, -)` maps
  `D⁺_QCoh(𝒪_W)` to `D_QCoh(𝒪_Z)`, [Stacks, Tag 0A78 (1)].
* `DCAG.Duality.LocallySmall.isDerivedSheafHomRightAdjoint_of_isClosedImmersion`: the theorem,
  [Stacks, Tag 0A9X].

## Implementation notes

The derived categories are the locally small models, at which the right adjoint exists ([Stacks,
Tag 0A9E]).  `Scheme.Modules W` and `SheafOfModules (structureSheafRing W.toRingedSpace)` are two
forms of the same category; the instances of the two models agree by `rfl`.

## References

* [Stacks Project, Tag 0A78](https://stacks.math.columbia.edu/tag/0A78)
* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
* [Stacks Project, Tag 0A9X](https://stacks.math.columbia.edu/tag/0A9X)
* [Stacks Project, Tag 0E2K](https://stacks.math.columbia.edu/tag/0E2K)
-/

@[expose] public noncomputable section

-- The locally small derived categories, which are not global instances.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory RingedSpaceModuleAdjunction

universe u

namespace DCAG.Duality.LocallySmall

variable {Z W : Scheme.{u}} (i : Z ⟶ W) [IsClosedImmersion i]

/-! ### Quasi-coherence of `R𝓗om(𝒪_Z, K)` -/

/-- For a pseudo-coherent closed immersion `i : Z ⟶ W` and `K` in `D⁺_QCoh(𝒪_W)`, the complex
`R𝓗om(𝒪_Z, K)` lies in `D_QCoh(𝒪_Z)` ([Stacks, Tag 0A78 (1)]). -/
theorem derivedCategoryB_derivedSheafHomExactSupport_obj (hi : PseudoCoherent i)
    (K : DerivedCategory (SheafOfModules.{u}
      (structureSheafRing W.toRingedSpace)))
    (hbdd : DerivedCategoryB.IsBoundedBelow K)
    (hcoh : ∀ n : ℤ, ((DerivedCategory.homologyFunctor (SheafOfModules.{u}
      (structureSheafRing W.toRingedSpace)) n).obj K).IsQuasicoherent) :
    DerivedCategoryB.derivedCategoryB
      (A := SheafOfModules.{u} (structureSheafRing Z.toRingedSpace))
      (SheafOfModules.isQuasicoherent Z.ringCatSheaf)
      ((derivedSheafHomExactSupport i).obj K) := by
  obtain ⟨b, hb⟩ := hbdd
  exact (DCAG.Duality.AnyModel.isBoundedBelow_isQuasicoherent_derivedSheafHomExactSupport_obj
    i hi K hcoh b hb).2

/-- `R𝓗om(𝒪_Z, K)` as an object of `D_QCoh(𝒪_Z)`, for `K` in `D⁺_QCoh(𝒪_W)`. -/
abbrev quasiCoherentDerivedSheafHomObj (hi : PseudoCoherent i)
    (K : (isBoundedBelowQuasiCoherent W).FullSubcategory) : quasiCoherentDerivedCategory Z :=
  ⟨(derivedSheafHomExactSupport i).obj K.obj.obj,
    derivedCategoryB_derivedSheafHomExactSupport_obj i hi K.obj.obj K.property K.obj.property⟩

/-! ### The two forms of `Ri_*` -/

/-- The functor on derived categories induced by the exact functor `i_*` is its total right derived
functor ([Stacks, Tag 0E2K]). -/
abbrev closedImmersionPushforwardModelIso :
    (modulePushforward (closedQuotient i).i).mapDerivedCategory ≅ derivedPushforward i :=
  DCAG.ClosedImmersion.mapDerivedCategoryIsoTotalRightDerived _

/-! ### The comparison map and its invertibility -/

section

variable
    (hpush : ∀ (K : quasiCoherentDerivedCategory Z) (n : ℤ),
      ((DerivedCategory.homologyFunctor W.Modules n).obj
        ((derivedPushforward i).obj K.obj)).IsQuasicoherent)
    (a : quasiCoherentDerivedCategory W ⥤ quasiCoherentDerivedCategory Z)
    (adj : quasiCoherentDerivedPushforward i hpush ⊣ a)

/-- The comparison map `a(K) ⟶ R𝓗om(𝒪_Z, K)`, natural in `K` in `D_QCoh(𝒪_W)`: the adjoint of the
counit `Ri_* a(K) ⟶ K` under `Ri_* ⊣ R𝓗om(𝒪_Z, -)`. -/
def rightAdjointToDerivedSheafHom :
    a ⋙ (DerivedCategoryB.derivedCategoryB (A := Z.Modules)
        (SheafOfModules.isQuasicoherent Z.ringCatSheaf)).ι ⟶
      (DerivedCategoryB.derivedCategoryB (A := W.Modules)
        (SheafOfModules.isQuasicoherent W.ringCatSheaf)).ι ⋙
        derivedSheafHomExactSupport i :=
  Functor.whiskerLeft
      (a ⋙ (DerivedCategoryB.derivedCategoryB (A := Z.Modules)
        (SheafOfModules.isQuasicoherent Z.ringCatSheaf)).ι)
      (derivedModulePushforwardSheafHomExactSupportAdjunction i).unit ≫
    Functor.whiskerRight
      (Functor.whiskerLeft a
          (Functor.whiskerLeft (DerivedCategoryB.derivedCategoryB (A := Z.Modules)
              (SheafOfModules.isQuasicoherent Z.ringCatSheaf)).ι
            (closedImmersionPushforwardModelIso i).hom) ≫
        Functor.whiskerRight adj.counit (DerivedCategoryB.derivedCategoryB (A := W.Modules)
          (SheafOfModules.isQuasicoherent W.ringCatSheaf)).ι)
      (derivedSheafHomExactSupport i)

/-- The comparison map at `K` is the adjoint of the counit `Ri_* a(K) ⟶ K`. -/
theorem rightAdjointToDerivedSheafHom_app (K : quasiCoherentDerivedCategory W) :
    (rightAdjointToDerivedSheafHom i hpush a adj).app K =
      (derivedModulePushforwardSheafHomExactSupportAdjunction i).homEquiv
        ((a.obj K).obj) K.obj
        ((closedImmersionPushforwardModelIso i).hom.app ((a.obj K).obj) ≫
          (adj.counit.app K).hom) :=
  rfl

/-- A morphism `M ⟶ a(K)` followed by the comparison map is the adjoint of the corresponding
morphism `Ri_* M ⟶ K`. -/
theorem hom_comp_rightAdjointToDerivedSheafHom_app
    (K : quasiCoherentDerivedCategory W) (M : quasiCoherentDerivedCategory Z) (g : M ⟶ a.obj K) :
    g.hom ≫ (rightAdjointToDerivedSheafHom i hpush a adj).app K =
      (derivedModulePushforwardSheafHomExactSupportAdjunction i).homEquiv M.obj K.obj
        ((closedImmersionPushforwardModelIso i).hom.app M.obj ≫
          ((adj.homEquiv M K).symm g).hom) := by
  have hu : (modulePushforward (closedQuotient i).i).mapDerivedCategory.map g.hom ≫
        ((closedImmersionPushforwardModelIso i).hom.app ((a.obj K).obj) ≫
          (adj.counit.app K).hom) =
      (closedImmersionPushforwardModelIso i).hom.app M.obj ≫
        ((adj.homEquiv M K).symm g).hom :=
    ((Category.assoc _ _ _).symm.trans
      (congrArg (fun t ↦ t ≫ (adj.counit.app K).hom)
        ((closedImmersionPushforwardModelIso i).hom.naturality g.hom))).trans
      (Category.assoc _ _ _)
  rw [rightAdjointToDerivedSheafHom_app, ← hu]
  exact (Adjunction.homEquiv_naturality_left _ g.hom _).symm

/-- Composition with the comparison map is a bijection on the morphisms out of every object of
`D_QCoh(𝒪_Z)`. -/
theorem bijective_comp_rightAdjointToDerivedSheafHom_app
    (K : quasiCoherentDerivedCategory W) (M : quasiCoherentDerivedCategory Z) :
    Function.Bijective (fun g : M.obj ⟶ (a.obj K).obj ↦
      g ≫ (rightAdjointToDerivedSheafHom i hpush a adj).app K) := by
  have hiso : Function.Bijective (fun f : (derivedPushforward i).obj M.obj ⟶ K.obj ↦
      (closedImmersionPushforwardModelIso i).hom.app M.obj ≫ f) :=
    ⟨fun _ _ h ↦ (cancel_epi ((closedImmersionPushforwardModelIso i).app M.obj).hom).1 h,
      fun f ↦ ⟨(closedImmersionPushforwardModelIso i).inv.app M.obj ≫ f,
        Iso.hom_inv_id_app_assoc _ _ _⟩⟩
  refine Eq.mpr (congrArg Function.Bijective (funext fun g ↦
    hom_comp_rightAdjointToDerivedSheafHom_app i hpush a adj K M (ObjectProperty.homMk g)))
    (((derivedModulePushforwardSheafHomExactSupportAdjunction i).homEquiv
      M.obj K.obj).bijective.comp <| hiso.comp <|
    (ObjectProperty.fullyFaithfulι _).homEquiv.bijective.comp <|
    (adj.homEquiv M K).symm.bijective.comp
      (ObjectProperty.fullyFaithfulι _).homEquiv.symm.bijective)

/-- The comparison map is an isomorphism at every object of `D⁺_QCoh(𝒪_W)`. -/
theorem isIso_rightAdjointToDerivedSheafHom_app (hpc : PseudoCoherent i)
    (K : (isBoundedBelowQuasiCoherent W).FullSubcategory) :
    IsIso ((rightAdjointToDerivedSheafHom i hpush a adj).app K.obj) := by
  obtain ⟨s, hs⟩ := (bijective_comp_rightAdjointToDerivedSheafHom_app i hpush a adj K.obj
    (quasiCoherentDerivedSheafHomObj i hpc K)).surjective (𝟙 _)
  refine ⟨s, ?_, hs⟩
  refine (bijective_comp_rightAdjointToDerivedSheafHom_app i hpush a adj K.obj
    (a.obj K.obj)).injective ?_
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun t ↦ (rightAdjointToDerivedSheafHom i hpush a adj).app K.obj ≫ t) hs).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))

end

/-! ### The theorem -/

/-- A right adjoint of `Ri_*` on `D_QCoh`, for a pseudo-coherent closed immersion `i : Z ⟶ W`, is
`R𝓗om(𝒪_Z, -)` on `D⁺_QCoh(𝒪_W)`.  Here `hpush` is any proof that `Ri_*` preserves quasi-coherent
cohomology. -/
theorem isDerivedSheafHomRightAdjoint_of_pseudoCoherent
    (hpc : PseudoCoherent i)
    (hpush : ∀ (K : quasiCoherentDerivedCategory Z) (n : ℤ),
      ((DerivedCategory.homologyFunctor W.Modules n).obj
        ((derivedPushforward i).obj K.obj)).IsQuasicoherent)
    (a : quasiCoherentDerivedCategory W ⥤ quasiCoherentDerivedCategory Z)
    (adj : quasiCoherentDerivedPushforward i hpush ⊣ a) :
    IsDerivedSheafHomRightAdjoint i a :=
  ⟨NatIso.ofComponents
    (fun K ↦
      have := isIso_rightAdjointToDerivedSheafHom_app i hpush a adj hpc K
      asIso ((rightAdjointToDerivedSheafHom i hpush a adj).app K.obj))
    fun _ ↦ (rightAdjointToDerivedSheafHom i hpush a adj).naturality _⟩

/-- **Stacks Project, Tag 0A9X.** Let `i : Z ⟶ W` be a pseudo-coherent closed immersion of schemes
and let `a : D_QCoh(𝒪_W) ⥤ D_QCoh(𝒪_Z)` be the right adjoint of `Ri_*`.  Then `a(K) ≅ R𝓗om(𝒪_Z,
K)`, functorially in `K` in `D⁺_QCoh(𝒪_W)`.

The source assumes that `W` is quasi-compact and quasi-separated, which gives the existence of `a`.
-/
@[stacks 0A9X]
theorem isDerivedSheafHomRightAdjoint_of_isClosedImmersion (hpc : PseudoCoherent i)
    (a : quasiCoherentDerivedCategory W ⥤ quasiCoherentDerivedCategory Z)
    (adj : affineHomQuasiCoherentDerivedPushforward i ⊣ a) :
    IsDerivedSheafHomRightAdjoint i a :=
  isDerivedSheafHomRightAdjoint_of_pseudoCoherent i hpc
    (isQuasicoherent_homology_derivedPushforward_of_isAffineHom i) a adj

end DCAG.Duality.LocallySmall

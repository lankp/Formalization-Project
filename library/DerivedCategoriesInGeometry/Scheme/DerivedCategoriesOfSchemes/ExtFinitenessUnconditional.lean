/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperSupportCoherent/ExtFinitenessUnconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedBelowUnconditional
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ExtFinitenessAffineBase
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ExtFinitenessGlobalSectionsForget
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ExtFinitenessLeray
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ExtFinitenessLinear
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SchemeCoherentDerivedHom
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorDualGlobalFunctoriality
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomLocalization
public import Preliminaries.DerivedCategories.DerivedHomologyLinear
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.TorIndependentBaseChange

/-!
# Finiteness of Ext on a proper scheme

Let `X` be a scheme proper over a Noetherian ring `A`, `K ∈ D⁻_Coh(𝒪_X)` and `L ∈ D⁺_Coh(𝒪_X)`. Then
the `A`-modules `Extⁿ(K, L)` are finite.

## Main results

In the namespace `DCAG.AlgebraicGeometry.ProperSupportCoherent`:

* `extAddEquiv_map_smul`: the isomorphism `H⁰(RΓ(X, R𝓗om(K, M))) ≅ Hom(K, M)` is `A`-linear.
* `moduleFinite_homologyZero_derivedGlobalSections_of_proper`: `H⁰(RΓ(X, H))` is a finite `A`-module
  for `H ∈ D⁺_Coh(𝒪_X)`.
* `moduleFinite_ext_of_proper`: `Extⁿ(K, L)` is a finite `A`-module on a scheme proper over a
  Noetherian ring `A` ([Stacks, Tag 0D0D]).

## References

* [Stacks Project, Tag 0D0D](https://stacks.math.columbia.edu/tag/0D0D)
* [Stacks Project, Tag 08DK](https://stacks.math.columbia.edu/tag/08DK)
* [Stacks Project, Tag 0D0C](https://stacks.math.columbia.edu/tag/0D0C)
* [Stacks Project, Tag 0D5W](https://stacks.math.columbia.edu/tag/0D5W)
* [Stacks Project, Tag 0D0B](https://stacks.math.columbia.edu/tag/0D0B)
* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Cohomology.ModuleSections (derivedModuleGlobalSections)

universe u

namespace DCAG.AlgebraicGeometry.ProperSupportCoherent

attribute [local instance 10000] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] (X : Over (Spec (CommRingCat.of A)))

/-! ### `D^+_Coh` is stable under the shift -/

/-- The subcategory `D⁺_Coh(𝒪_Y)` is stable under shifts. -/
theorem derivedCategoryBPlus_isCoherent_shift {Y : Scheme.{u}}
    (L : DerivedCategory Y.Modules)
    (hL : DerivedCategoryB.derivedCategoryBPlus (fun M : Y.Modules ↦ M.IsCoherent) L) (n : ℤ) :
    DerivedCategoryB.derivedCategoryBPlus (fun M : Y.Modules ↦ M.IsCoherent) (L⟦n⟧) := by
  refine ⟨DerivedCategoryB.isBoundedBelow_shift n hL.1, fun i ↦ ?_⟩
  have e : (DerivedCategory.homologyFunctor Y.Modules i).obj (L⟦n⟧) ≅
      (DerivedCategory.homologyFunctor Y.Modules (n + i)).obj L :=
    ((DerivedCategory.homologyFunctor Y.Modules 0).shiftIso n i (n + i) rfl).app L
  exact _root_.AlgebraicGeometry.isCoherent_of_modulesIso e.symm (hL.2 (n + i))

/-! ### The `A`-module `H^0(X, R𝓗om(K, -))` -/

/-- The functor `M ↦ H⁰(RΓ(X, R𝓗om(K, M)))` with values in `A`-modules. -/
def extModuleFunctor (K : DerivedCategory X.left.Modules) :
    DerivedCategory X.left.Modules ⥤ ModuleCat.{u} A :=
  _root_.AlgebraicGeometry.derivedSheafHomFunctor X K ⋙
    derivedGlobalSectionsOver X.hom ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0

/-! ### Global sections of the derived internal Hom, over the base ring -/

/-- The isomorphism of groups `H⁰(RΓ(X, R𝓗om(K, M))) ≅ Hom(K, M)` ([Stacks, Tag 08DK]). -/
def extAddEquiv (K M : DerivedCategory X.left.Modules) :
    ((extModuleFunctor X K).obj M : Type u) ≃+ (K ⟶ M) :=
  ((homologyZeroForgetIso X.hom
      ((_root_.AlgebraicGeometry.derivedSheafHomFunctor X K).obj
        M)).addCommGroupIsoToAddEquiv).trans
    (DCAG.SheafOfModules.derivedSheafHomGlobalSectionsEquiv X.left.sheaf K M)

/-- Finiteness of a module transfers along an isomorphism of groups compatible with the scalars. -/
private theorem moduleFinite_of_addEquiv {R : Type*} [Ring R] {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃+ N)
    (h : ∀ (r : R) (m : M), e (r • m) = r • e m) (hM : Module.Finite R M) :
    Module.Finite R N :=
  let := hM
  Module.Finite.equiv ({ __ := e, map_smul' := h } : M ≃ₗ[R] N)

/-- The isomorphism `homologyZeroForgetIso` is compatible with endomorphisms. -/
private theorem homologyZeroForget_naturality_apply (H : DerivedCategory X.left.Modules)
    (φ : H ⟶ H) (x : (DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).obj
      ((derivedGlobalSectionsOver X.hom).obj H)) :
    (homologyZeroForgetIso X.hom H).hom
        (((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map
          ((derivedGlobalSectionsOver X.hom).map φ)) x) =
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
        ((derivedModuleGlobalSections (DCAG.SheafOfModules.ringedSite X.left.sheaf)).map φ))
        ((homologyZeroForgetIso X.hom H).hom x) :=
  ((CategoryTheory.comp_apply
      ((derivedGlobalSectionsOver X.hom ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0 ⋙
        forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).map φ)
      ((homologyZeroForgetNatIso X.hom).hom.app H) x).symm.trans
    (ConcreteCategory.congr_hom ((homologyZeroForgetNatIso X.hom).hom.naturality φ) x)).trans
      (CategoryTheory.comp_apply ((homologyZeroForgetNatIso X.hom).hom.app H)
        ((derivedModuleGlobalSections (DCAG.SheafOfModules.ringedSite X.left.sheaf) ⋙
          DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map φ) x)

/-- Multiplication by `a ∈ A` on `M` induces multiplication by `a` on `H⁰(RΓ(X, R𝓗om(K, M)))`. -/
private theorem extModuleFunctor_map_smul_id_apply (K M : DerivedCategory X.left.Modules) (a : A)
    (x : (extModuleFunctor X K).obj M) :
    letI : Linear A X.left.Modules := modulesLinear A X
    ((extModuleFunctor X K).map (a • 𝟙 M)) x = a • x := by
  let : Linear A X.left.Modules := modulesLinear A X
  have h : (derivedGlobalSectionsOver X.hom).map
      ((_root_.AlgebraicGeometry.derivedSheafHomFunctor X K).map (a • 𝟙 M)) = a • 𝟙 _ := by
    rw [_root_.AlgebraicGeometry.derivedSheafHomFunctor_map_smul_id,
      _root_.AlgebraicGeometry.derivedGlobalSectionsOver_map_smul_id]
  have hfun : (extModuleFunctor X K).map (a • 𝟙 M) = a • 𝟙 _ :=
    (congrArg (DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map h).trans
      ((Functor.Linear.map_smul _ _).trans (congrArg (a • ·) (CategoryTheory.Functor.map_id _ _)))
  exact ConcreteCategory.congr_hom hfun x

/-- The isomorphism `H⁰(RΓ(X, R𝓗om(K, M))) ≅ Hom(K, M)` is `A`-linear. -/
theorem extAddEquiv_map_smul (K M : DerivedCategory X.left.Modules) (a : A)
    (x : (extModuleFunctor X K).obj M) :
    letI : Linear A X.left.Modules := modulesLinear A X
    extAddEquiv X K M (a • x) = a • extAddEquiv X K M x := by
  let : Linear A X.left.Modules := modulesLinear A X
  have key := homologyZeroForget_naturality_apply X
    ((_root_.AlgebraicGeometry.derivedSheafHomFunctor X K).obj M)
    (((DCAG.SheafOfModules.derivedSheafHom X.left.sheaf).obj (op K)).map (a • 𝟙 M)) x
  have key2 : (homologyZeroForgetIso X.hom
        ((_root_.AlgebraicGeometry.derivedSheafHomFunctor X K).obj M)).hom (a • x) =
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
        ((derivedModuleGlobalSections
          (DCAG.SheafOfModules.ringedSite X.left.sheaf)).map
            (((DCAG.SheafOfModules.derivedSheafHom X.left.sheaf).obj (op K)).map (a • 𝟙 M))))
        ((homologyZeroForgetIso X.hom
          ((_root_.AlgebraicGeometry.derivedSheafHomFunctor X K).obj M)).hom x) :=
    (congrArg (fun y ↦ (homologyZeroForgetIso X.hom
      ((_root_.AlgebraicGeometry.derivedSheafHomFunctor X K).obj M)).hom y)
        (extModuleFunctor_map_smul_id_apply X K M a x)).symm.trans key
  have h08DK := DCAG.SheafOfModules.derivedSheafHomGlobalSectionsEquiv_naturality_target
    X.left.sheaf K (a • 𝟙 M)
    ((homologyZeroForgetIso X.hom
      ((_root_.AlgebraicGeometry.derivedSheafHomFunctor X K).obj M)).hom x)
  have hlast : ∀ g : K ⟶ M, g ≫ (a • 𝟙 M) = a • g := fun g ↦ by
    rw [Linear.comp_smul, Category.comp_id]
  exact (congrArg (fun y ↦ DCAG.SheafOfModules.derivedSheafHomGlobalSectionsEquiv
    X.left.sheaf K M y) key2).trans (h08DK.trans (hlast _))

/-! ### Finiteness of the degree-zero hypercohomology of a bounded below coherent complex -/

/-- If `X` is proper over a Noetherian ring `A` and `H ∈ D⁺_Coh(𝒪_X)`, then `H⁰(RΓ(X, H))` is a
finite `A`-module. See also [EGA, III 3.2.3], [EGA, III 6.2.5]. -/
theorem moduleFinite_homologyZero_derivedGlobalSections_of_proper [IsNoetherianRing A]
    [IsProper X.hom] (H : DerivedCategory X.left.Modules)
    (hH : DerivedCategoryB.derivedCategoryBPlus (fun M : X.left.Modules ↦ M.IsCoherent) H) :
    Module.Finite A ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).obj
      ((derivedGlobalSectionsOver X.hom).obj H)) := by
  have : IsLocallyNoetherian (Spec (CommRingCat.of A)) := inferInstance
  have : IsNoetherian (Spec (CommRingCat.of A)) := inferInstance
  have : LocallyOfFiniteType X.hom := inferInstance
  have hsupp : ∀ j : ℤ, _root_.AlgebraicGeometry.IsProperOver X.hom
      ⟨SheafOfModules.supp ((DerivedCategory.homologyFunctor X.left.Modules j).obj H),
        @SheafOfModules.isClosed_supp _ _ _ (hH.2 j).isFiniteType⟩ := by
    intro j
    exact inferInstance
  have hpush := derivedCategoryBPlus_derivedPushforward_of_properSupp X.hom H hH hsupp
  have hfin := moduleFinite_homologyZero_derivedGlobalSections
    ((derivedPushforwardModules X.hom).obj H)
    (fun i ↦ have := hpush.2 i
      (CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _).1) (hpush.2 0)
  have hfin' : Module.Finite A ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).obj
      ((derivedPushforwardModules X.hom ⋙
        derivedGlobalSectionsOver (𝟙 (Spec (CommRingCat.of A)))).obj H)) := hfin
  let := hfin'
  exact Module.Finite.equiv
    (((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).mapIso
      ((_root_.AlgebraicGeometry.derivedGlobalSectionsOverPushforwardIso
        X.hom).app H)).toLinearEquiv).symm

/-! ### Finiteness of `Ext` -/

/-- **[Stacks, Tag 0D0D].** Let `A` be a Noetherian ring, `X` a scheme proper over `A`, `K ∈
D⁻_Coh(𝒪_X)` and `L ∈ D⁺_Coh(𝒪_X)`. Then the `A`-module `Extⁿ(K, L)` is finite for every `n`. -/
@[stacks 0D0D]
theorem moduleFinite_ext_of_proper {A : Type u} [CommRing A] [IsNoetherianRing A]
    (X : Over (Spec (CommRingCat.of A))) [IsProper X.hom]
    (K L : DerivedCategory X.left.Modules)
    (hK : DerivedCategoryB.derivedCategoryBMinus
      (fun M : X.left.Modules ↦ M.IsCoherent) K)
    (hL : DerivedCategoryB.derivedCategoryBPlus
      (fun M : X.left.Modules ↦ M.IsCoherent) L)
    (n : ℤ) :
    letI : Linear A X.left.Modules := modulesLinear A X
    Module.Finite A (DerivedCategory.Ext K L n) := by
  let : Linear A X.left.Modules := modulesLinear A X
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hM := derivedCategoryBPlus_isCoherent_shift L hL n
  have hH : DerivedCategoryB.derivedCategoryBPlus
      (fun M : X.left.Modules ↦ M.IsCoherent)
      ((_root_.AlgebraicGeometry.derivedSheafHomFunctor X K).obj (L⟦n⟧)) := by
    have e : (fun M : X.left.Modules ↦ M.IsCoherent) =
        DCAG.SheafOfModules.coherentModules X.left.ringCatSheaf :=
      rfl
    rw [e] at hK hM ⊢
    exact _root_.AlgebraicGeometry.derivedCategoryBPlus_isCoherent_derivedSheafHom X.left
      K (L⟦n⟧) hK hM
  have hfin := moduleFinite_homologyZero_derivedGlobalSections_of_proper X
    ((_root_.AlgebraicGeometry.derivedSheafHomFunctor X K).obj (L⟦n⟧)) hH
  exact moduleFinite_of_addEquiv (extAddEquiv X K (L⟦n⟧))
    (fun a x ↦ extAddEquiv_map_smul X K (L⟦n⟧) a x) hfin

end DCAG.AlgebraicGeometry.ProperSupportCoherent

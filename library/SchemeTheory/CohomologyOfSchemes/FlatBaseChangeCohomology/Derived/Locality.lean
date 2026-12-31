/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FlatBaseChangeCohomology/Derived/Locality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorPlusResolution
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChangeCohomology.Derived.MayerVietoris

/-!
# The derived base change morphism is local on the base

Let `f ∘ g' = g ∘ f'` be a cartesian square of schemes with `g` flat, and `ℱ` a module on the source
of `f`.  If the derived base change morphism is an isomorphism at `ℱ` for the restrictions of the
square to the members of an open cover of `S`, then it is an isomorphism at `ℱ`.

## Main results

* `isIso_schemeBaseChange_restrictSquare`: the morphism for the inclusion of an open is an
  isomorphism.
* `isIso_of_isIso_pullback_cover`: isomorphisms in `D⁺(𝒪_S)` are detected on an open cover.
* `isIso_schemeBaseChange_pasteBase_iff_left`, `isIso_schemeBaseChange_pasteBase_iff_right`: the
  morphism for two squares side by side.
* `isIso_schemeBaseChange_of_cover_base`: the statement above.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 02KH, 02N7
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry
  RingedSpaceModuleAdjunction

universe u

namespace DCAG.AlgebraicGeometry.FlatBaseChangeDerived

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] abelianModules enoughInjectivesModules

/-- Pullback of sheaves of modules along a morphism of schemes is right exact. -/
theorem preservesFiniteColimits_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) :
    PreservesFiniteColimits (modulePullback f.toLRSHom.toShHom) :=
  preservesFiniteColimits_modulePullback _

/-! ### The restriction square -/

section RestrictSquare

variable {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Opens)

/-- Let `f : X ⟶ S` be a morphism and `V` an open of `S`.  Then
`(Rf_* -)|_V ⟶ R(f|_V)_* (-|_{f⁻¹(V)})` is an isomorphism. -/
theorem isIso_schemeBaseChange_restrictSquare :
    IsIso (schemeBaseChange f (f ∣_ V) V.ι (f ⁻¹ᵁ V).ι
      (DCAG.AlgebraicGeometry.AffineBaseChange.restrictSquare f V)) := by
  have hτ : IsIso (schemeModuleBaseChange f (f ∣_ V) V.ι (f ⁻¹ᵁ V).ι
      (DCAG.AlgebraicGeometry.AffineBaseChange.restrictSquare f V)) := by
    rw [moduleBaseChange_eq]
    exact @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _
      (DCAG.AlgebraicGeometry.AffineBaseChange.isIso_baseChangeNatTrans_restrictSquare f V)
  have := isIso_pullbackUnit (f ⁻¹ᵁ V).ι
  have := DCAG.Cohomology.RelativeMayerVietoris.modulePullback_preservesInjectiveObjects
    (f ⁻¹ᵁ V).ι.toLRSHom.toShHom
  exact DCAG.Cohomology.ProperBaseChange.isIso_baseChangeDerived _ _ _ _ _
    (fun _ _ ↦ inferInstance) _
    (fun M hM ↦
      have := Functor.PreservesInjectiveObjects.injective_obj
        (F := modulePullback (f ⁻¹ᵁ V).ι.toLRSHom.toShHom) hM
      CategoryTheory.Functor.rightAcyclic_of_injective _ _)

end RestrictSquare

/-! ### Pasting along the base -/

section Paste

variable {X X' X'' S S' S'' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {f'' : X'' ⟶ S''}
  {g : S' ⟶ S} {g' : X' ⟶ X} {h : S'' ⟶ S'} {h' : X'' ⟶ X'}

/-- The isomorphism `h^* g^* ≅ (h ≫ g)^*` of functors on modules. -/
def pullbackCompIso (h : S'' ⟶ S') (g : S' ⟶ S) :
    modulePullback g.toLRSHom.toShHom ⋙ modulePullback h.toLRSHom.toShHom ≅
      modulePullback (h ≫ g).toLRSHom.toShHom :=
  Scheme.Modules.pullbackComp h g

/-- The base change morphisms of two squares side by side compose, at a module. -/
theorem baseChangeNatTrans_pasteBase_app (w₁ : g' ≫ f = f' ≫ g) (w₂ : h' ≫ f' = f'' ≫ h)
    (M : X.Modules) :
    (Scheme.Modules.pullbackComp h g).hom.app ((Scheme.Modules.pushforward f).obj M) ≫
      (AffinePushforward.baseChangeNatTrans
        (DCAG.AlgebraicGeometry.FlatBaseChangeCohomology.pasteBase w₁ w₂)).app M ≫
      (Scheme.Modules.pushforward f'').map ((Scheme.Modules.pullbackComp h' g').inv.app M) =
    (Scheme.Modules.pullback h).map ((AffinePushforward.baseChangeNatTrans w₁).app M) ≫
      (AffinePushforward.baseChangeNatTrans w₂).app ((Scheme.Modules.pullback g').obj M) := by
  have hM := congrArg (fun w ↦ NatTrans.app w M)
    (DCAG.AlgebraicGeometry.FlatBaseChangeCohomology.baseChangeSquare_pasteBase w₁ w₂)
  simp only [DCAG.AlgebraicGeometry.FlatBaseChangeCohomology.natTrans_baseChangeSquare,
    TwoSquare.whiskerRight_app, TwoSquare.whiskerLeft_app] at hM
  rw [hM]
  simp [TwoSquare.vComp]

/-- The base change morphisms for modules of two squares side by side compose. -/
theorem schemeModuleBaseChange_pasteBase (w₁ : g' ≫ f = f' ≫ g) (w₂ : h' ≫ f' = f'' ≫ h) :
    Functor.whiskerLeft (modulePushforward f.toLRSHom.toShHom) (pullbackCompIso h g).hom ≫
      schemeModuleBaseChange f f'' (h ≫ g) (h' ≫ g')
        (DCAG.AlgebraicGeometry.FlatBaseChangeCohomology.pasteBase w₁ w₂) ≫
      Functor.whiskerRight (pullbackCompIso h' g').inv
        (modulePushforward f''.toLRSHom.toShHom) =
    DCAG.Cohomology.BaseChange.pasteTrans (modulePushforward f.toLRSHom.toShHom)
      (modulePushforward f'.toLRSHom.toShHom) (modulePushforward f''.toLRSHom.toShHom)
      (modulePullback g.toLRSHom.toShHom) (modulePullback g'.toLRSHom.toShHom)
      (modulePullback h.toLRSHom.toShHom) (modulePullback h'.toLRSHom.toShHom)
      (schemeModuleBaseChange f f' g g' w₁) (schemeModuleBaseChange f' f'' h h' w₂) := by
  refine NatTrans.ext (funext fun M ↦ ?_)
  rw [moduleBaseChange_eq, moduleBaseChange_eq, moduleBaseChange_eq]
  exact baseChangeNatTrans_pasteBase_app w₁ w₂ M

variable [Flat g] [Flat g'] [Flat h] [Flat h'] (w₁ : g' ≫ f = f' ≫ g) (w₂ : h' ≫ f' = f'' ≫ h)
  (A : DerivedCategory.Plus (_root_.SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))

/-- Let the base change morphism of the second of two squares side by side be an isomorphism.  Then
the one of the rectangle is an isomorphism at `A` if and only if the inverse image of the one of the
first square is. -/
theorem isIso_schemeBaseChange_pasteBase_iff_left (h₂ : IsIso (schemeBaseChange f' f'' h h' w₂)) :
    IsIso ((schemeBaseChange f f'' (h ≫ g) (h' ≫ g')
        (DCAG.AlgebraicGeometry.FlatBaseChangeCohomology.pasteBase w₁ w₂)).app A) ↔
      IsIso ((modulePullback h.toLRSHom.toShHom).rightDerivedFunctorPlus.map
        ((schemeBaseChange f f' g g' w₁).app A)) :=
  have {A B : Scheme.{u}} (j : A ⟶ B) [Flat j] :
      PreservesFiniteLimits (modulePullback j.toLRSHom.toShHom) :=
    preservesFiniteLimits_pullback j
  have {A B : Scheme.{u}} (j : A ⟶ B) [Flat j] :
      PreservesFiniteColimits (modulePullback j.toLRSHom.toShHom) :=
    preservesFiniteColimits_pullback j
  (DCAG.Cohomology.BaseChange.isIso_derived_app_iff_paste _ _ _ _ _ _ _ _ _
    (pullbackCompIso h g) (pullbackCompIso h' g') _
    (schemeModuleBaseChange_pasteBase w₁ w₂) A).trans
  (DCAG.Cohomology.BaseChange.isIso_derived_paste_app_iff_left _ _ _ _ _ _ _ _ _ h₂ A)

/-- Let the base change morphism of the first of two squares side by side be an isomorphism at `A`.
Then the one of the rectangle is an isomorphism at `A` if and only if the one of the second square
is an isomorphism at the inverse image of `A`. -/
theorem isIso_schemeBaseChange_pasteBase_iff_right
    (h₁ : IsIso ((schemeBaseChange f f' g g' w₁).app A)) :
    IsIso ((schemeBaseChange f f'' (h ≫ g) (h' ≫ g')
        (DCAG.AlgebraicGeometry.FlatBaseChangeCohomology.pasteBase w₁ w₂)).app A) ↔
      IsIso ((schemeBaseChange f' f'' h h' w₂).app
        ((modulePullback g'.toLRSHom.toShHom).rightDerivedFunctorPlus.obj A)) :=
  have {A B : Scheme.{u}} (j : A ⟶ B) [Flat j] :
      PreservesFiniteLimits (modulePullback j.toLRSHom.toShHom) :=
    preservesFiniteLimits_pullback j
  have {A B : Scheme.{u}} (j : A ⟶ B) [Flat j] :
      PreservesFiniteColimits (modulePullback j.toLRSHom.toShHom) :=
    preservesFiniteColimits_pullback j
  (DCAG.Cohomology.BaseChange.isIso_derived_app_iff_paste _ _ _ _ _ _ _ _ _
    (pullbackCompIso h g) (pullbackCompIso h' g') _
    (schemeModuleBaseChange_pasteBase w₁ w₂) A).trans
  (DCAG.Cohomology.BaseChange.isIso_derived_paste_app_iff_right _ _ _ _ _ _ _ _ _ A h₁)

end Paste

/-! ### Invertibility in `D⁺` is local -/

/-- A morphism of `D⁺(𝒪_S)` is an isomorphism if its inverse images on the members of an open cover
are. -/
theorem isIso_of_isIso_pullback_cover {S : Scheme.{u}}
    {A B : DerivedCategory.Plus (_root_.SheafOfModules.{u} (structureSheafRing S.toRingedSpace))}
    (φ : A ⟶ B) {ι : Type*} (V : ι → S.Opens) (hV : IsOpenCover V)
    (h : ∀ i, IsIso ((modulePullback (V i).ι.toLRSHom.toShHom).rightDerivedFunctorPlus.map φ)) :
    IsIso φ := by
  rw [DerivedCategory.Plus.isIso_iff]
  intro n
  refine AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_restrict _ V hV (fun i ↦ ?_)
  have := preservesFiniteLimits_pullback (V i).ι
  have := preservesFiniteColimits_pullback (V i).ι
  have h₁ : IsIso ((DerivedCategory.Plus.homologyFunctor _ n).map
      ((modulePullback (V i).ι.toLRSHom.toShHom).rightDerivedFunctorPlus.map φ)) :=
    have := h i
    inferInstance
  have h₂ : IsIso ((modulePullback (V i).ι.toLRSHom.toShHom).map
      ((DerivedCategory.Plus.homologyFunctor _ n).map φ)) :=
    (NatIso.isIso_map_iff
      (DCAG.DerivedFunctor.exactRightDerivedPlusHomologyIso
        (modulePullback (V i).ι.toLRSHom.toShHom) n) φ).1 h₁
  exact (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback (V i).ι) _).2 h₂

/-! ### Locality on the base -/

section LocalityBase

/-- The base change map depends only on the morphisms of the square. -/
theorem isIso_schemeBaseChange_congr {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'}
    {b b' : S' ⟶ S} {t t' : X' ⟶ X} (hb : b = b') (ht : t = t') (w : t ≫ f = f' ≫ b)
    (w' : t' ≫ f = f' ≫ b') [Flat b] [Flat t] [Flat b'] [Flat t']
    (Y : DerivedCategory.Plus (_root_.SheafOfModules.{u} (structureSheafRing X.toRingedSpace))) :
    IsIso ((schemeBaseChange f f' b t w).app Y) ↔
      IsIso ((schemeBaseChange f f' b' t' w').app Y) := by
  subst hb ht
  rfl

/-- The derived pullback of a module along a flat morphism is its pullback. -/
def pullbackSingleIso {X Y : Scheme.{u}} (j : Y ⟶ X) [Flat j]
    (F : _root_.SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) :
    (modulePullback j.toLRSHom.toShHom).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj F) ≅
      (DerivedCategory.Plus.singleFunctor _ 0).obj ((modulePullback j.toLRSHom.toShHom).obj F) :=
  (modulePullback j.toLRSHom.toShHom).rightDerivedFunctorPlus.mapIso
      ((Functor.singleFunctorPlusIsoCompQh 0).app F) ≪≫
    (pullbackQhIso j _).symm ≪≫
    pullbackResolutionIso j F _ ((Functor.singleFunctorPlusIsoCompQh 0).app F).symm

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S} {g' : X' ⟶ X}
  (H : IsPullback g' f' f g) [Flat g] [Flat g']

include H in
/-- In a cartesian square with `g` flat, the derived base change morphism is an isomorphism at `ℱ`,
if it is for the restrictions to the members of an open cover of `S`. -/
theorem isIso_schemeBaseChange_of_cover_base {ι : Type*} (U : ι → S.Opens) (hU : IsOpenCover U)
    (F : _root_.SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    (h : ∀ i, IsIso ((schemeBaseChange (f ∣_ U i) (f' ∣_ g ⁻¹ᵁ U i)
        (g.resLE (U i) (g ⁻¹ᵁ U i) le_rfl)
        (g'.resLE (f ⁻¹ᵁ U i) (f' ⁻¹ᵁ g ⁻¹ᵁ U i)
          (DCAG.AlgebraicGeometry.FlatBaseChangeCohomology.preimage_le_of_comm H.w le_rfl))
        (DCAG.AlgebraicGeometry.FlatBaseChangeCohomology.restrictBasesSquare H.w (U i)
          le_rfl)).app
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        ((modulePullback (f ⁻¹ᵁ U i).ι.toLRSHom.toShHom).obj F)))) :
    IsIso ((schemeBaseChange f f' g g' H.w).app
      ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) := by
  refine isIso_of_isIso_pullback_cover _ (fun i ↦ g ⁻¹ᵁ U i) (hU.comap g.base.hom) (fun i ↦ ?_)
  let V := U i
  let W := g ⁻¹ᵁ V
  have hV := DCAG.AlgebraicGeometry.FlatBaseChangeCohomology.restrictBasesSquare H.w V (le_refl W)
  have hf := DCAG.AlgebraicGeometry.AffineBaseChange.restrictSquare f V
  have hf' := DCAG.AlgebraicGeometry.AffineBaseChange.restrictSquare f' W
  -- the rectangle over `W ⟶ S' ⟶ S`
  refine (isIso_schemeBaseChange_pasteBase_iff_left H.w hf' _
    (isIso_schemeBaseChange_restrictSquare f' W)).1 ?_
  -- it is the rectangle over `W ⟶ V ⟶ S`
  refine (isIso_schemeBaseChange_congr (Scheme.Hom.resLE_comp_ι g le_rfl).symm
    (Scheme.Hom.resLE_comp_ι g' _).symm _
    (DCAG.AlgebraicGeometry.FlatBaseChangeCohomology.pasteBase hf hV) _).2 ?_
  have := isIso_schemeBaseChange_restrictSquare f V
  refine (isIso_schemeBaseChange_pasteBase_iff_right hf hV _ inferInstance).2 ?_
  exact DCAG.Cohomology.RestrictionCover.isIso_app_of_iso _ (pullbackSingleIso (f ⁻¹ᵁ V).ι F) (h i)

end LocalityBase

end DCAG.AlgebraicGeometry.FlatBaseChangeDerived

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleSliceConservativity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Descent.AssociatedModule.SmallEtaleDerivedConservativity

/-!
# Vanishing on the small étale site of an open

Let `ε` be the morphism from the small étale site of a scheme `S` to its small Zariski site.  If
`ε^*𝓕` vanishes on the small étale site of an open `V`, then `𝓕|_V` vanishes.

## Main definitions

* `AlgebraicGeometry.SmallEtale.pushforwardOverIso`: `ε_*` commutes with restriction to an open

## Main results

* `AlgebraicGeometry.SmallEtale.mono_associatedModuleAdjunction_unit`: the unit `𝓕 ⟶ ε_*ε^*𝓕` is a
  monomorphism
* `AlgebraicGeometry.SmallEtale.isZero_over_of_isZero_over_associatedModule`
* `AlgebraicGeometry.SmallEtale.isZero_homology_over_of_isZero_homology_over_associatedModule`

## References

* [Stacks Project, Tag 08H7](https://stacks.math.columbia.edu/tag/08H7)
* [Stacks Project, Tag 08H8](https://stacks.math.columbia.edu/tag/08H8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u w w'

namespace DCAG.SheafOfModules

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- If the restriction of `𝓕` to the slice over `W.left` vanishes, then so does the restriction of
`𝓕|_U` to the slice over `W : Over U`. -/
public theorem isZero_over_over_of_isZero_over (M : _root_.SheafOfModules.{w} R) (U : C)
    (W : Over U) (h : IsZero (M.over W.left)) : IsZero ((M.over U).over W) := by
  refine isZero_of_forall_subsingleton_sections _ fun Z ↦ ?_
  exact DCAG.subsingleton_of_isZero h (op (Over.mk Z.unop.hom.left))

/-- If `𝓕|_T` vanishes and there is an
arrow `Z ⟶ T`, then `𝓕|_Z` vanishes: the sections of `𝓕|_Z` are sections of `𝓕` over objects
which, composing with that arrow, already lie over `T`. -/
public theorem isZero_over_of_hom (M : _root_.SheafOfModules.{w} R) {Z T : C} (g : Z ⟶ T)
    (h : IsZero (M.over T)) : IsZero (M.over Z) := by
  refine isZero_of_forall_subsingleton_sections _ fun W ↦ ?_
  exact DCAG.subsingleton_of_isZero h (op (Over.mk (W.unop.hom ≫ g)))

end DCAG.SheafOfModules

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### `ε_*` commutes with restriction to a slice -/

/-- The two functors `(S_Zar/V) ⥤ S_étale` which send an open `W ≤ V` to `W`, through `S_Zar` and
through the slice of the small étale site over `V`, are isomorphic. -/
public def forgetPostIso (V : S.Opens) :
    Over.forget V ⋙ opensToSmallEtale B S hS ≅
      Over.post (opensToSmallEtale B S hS) ⋙
        Over.forget ((opensToSmallEtale B S hS).obj V) :=
  Iso.refl _

/-- The route "restrict to the slice over `V`, then include the small Zariski site into the small
étale site" is continuous: it is a composite of continuous functors. -/
public instance isContinuous_forget_opensToSmallEtale (V : S.Opens) :
    (Over.forget V ⋙ opensToSmallEtale B S hS).IsContinuous
      ((Opens.grothendieckTopology ↥S).over V) (topology B S hS) :=
  Functor.isContinuous_comp _ _ _ (Opens.grothendieckTopology ↥S) _

/-- The route "intersect with `V` inside the small étale site, then forget down to the small
étale site" is continuous: it is a composite of continuous functors. -/
public instance isContinuous_post_forget (V : S.Opens) :
    (Over.post (opensToSmallEtale B S hS) ⋙
        Over.forget ((opensToSmallEtale B S hS).obj V)).IsContinuous
      ((Opens.grothendieckTopology ↥S).over V) (topology B S hS) :=
  Functor.isContinuous_comp _ _ _ ((topology B S hS).over
    ((opensToSmallEtale B S hS).obj V)) _

/-- For a module `M` on the small étale site of `S` and an open `V`, `(ε_V)_*(M|_V) ≅ (ε_*M)|_V`. -/
public def pushforwardOverIso (V : S.Opens) :
    SheafOfModules.overFunctor.{u} (structureSheaf B S hS)
          ((opensToSmallEtale B S hS).obj V) ⋙
        SheafOfModules.pushforward.{u} (sliceStructureMap B S hS V) ≅
      SheafOfModules.pushforward.{u} (structureMap B S hS) ⋙
        SheafOfModules.overFunctor.{u} S.ringCatSheaf V :=
  SheafOfModules.pushforwardComp.{u} (sliceStructureMap B S hS V) (𝟙 _) ≪≫
    SheafOfModules.pushforwardCongr₂.{u} _ (forgetPostIso B S hS V) (by ext : 2; rfl) ≪≫
    (SheafOfModules.pushforwardComp.{u} (𝟙 _) (structureMap B S hS)).symm

/-! ### The unit of `ε^* ⊣ ε_*` is a monomorphism -/

/-- The unit `𝓕 ⟶ ε_*ε^*𝓕` is a monomorphism for every `𝒪_S`-module `𝓕`. -/
public theorem mono_associatedModuleAdjunction_unit
    (𝓕 : SheafOfModules.{u} S.ringCatSheaf) :
    Mono ((SheafOfModules.pullbackPushforwardAdjunction.{u} (structureMap B S hS)).unit.app 𝓕) := by
  have hrefl : (SheafOfModules.pullback.{u} (structureMap B S hS)).ReflectsMonomorphisms :=
    reflectsMonomorphisms_associatedModule B S hS
  have hsplit : IsSplitMono ((SheafOfModules.pullback.{u} (structureMap B S hS)).map
      ((SheafOfModules.pullbackPushforwardAdjunction.{u} (structureMap B S hS)).unit.app 𝓕)) :=
    IsSplitMono.mk' ⟨(SheafOfModules.pullbackPushforwardAdjunction.{u}
        (structureMap B S hS)).counit.app _,
      (SheafOfModules.pullbackPushforwardAdjunction.{u}
        (structureMap B S hS)).left_triangle_components 𝓕⟩
  exact hrefl.reflects _ (IsSplitMono.mono _)

/-! ### Vanishing descends along `ε` on a slice -/

/-- If `ε^*𝓕` vanishes on the small étale site of an open `V` of `S`, then `𝓕|_V` vanishes. -/
public theorem isZero_over_of_isZero_over_associatedModule (V : S.Opens)
    (𝓕 : SheafOfModules.{u} S.ringCatSheaf)
    (h : IsZero (((SheafOfModules.pullback.{u} (structureMap B S hS)).obj 𝓕).over
      ((opensToSmallEtale B S hS).obj V))) :
    IsZero (𝓕.over V) := by
  have hpush : IsZero ((SheafOfModules.pushforward.{u} (sliceStructureMap B S hS V)).obj
      (((SheafOfModules.pullback.{u} (structureMap B S hS)).obj 𝓕).over
        ((opensToSmallEtale B S hS).obj V))) :=
    (SheafOfModules.pushforward.{u} (sliceStructureMap B S hS V)).map_isZero h
  have htgt : IsZero ((((SheafOfModules.pushforward.{u} (structureMap B S hS)).obj
      ((SheafOfModules.pullback.{u} (structureMap B S hS)).obj 𝓕))).over V) :=
    hpush.of_iso ((pushforwardOverIso B S hS V).app
      ((SheafOfModules.pullback.{u} (structureMap B S hS)).obj 𝓕)).symm
  let := mono_associatedModuleAdjunction_unit B S hS 𝓕
  let : PreservesFiniteLimits (SheafOfModules.overFunctor.{u} S.ringCatSheaf V) :=
    DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteLimits V
  let : (SheafOfModules.overFunctor.{u} S.ringCatSheaf V).PreservesMonomorphisms :=
    inferInstance
  exact IsZero.of_mono ((SheafOfModules.overFunctor.{u} S.ringCatSheaf V).map
    ((SheafOfModules.pullbackPushforwardAdjunction.{u} (structureMap B S hS)).unit.app 𝓕)) htgt

section Derived

variable [HasDerivedCategory.{w} (SheafOfModules.{u} S.ringCatSheaf)]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (structureSheaf B S hS))]

/-- Let `E` be an object of `D(𝒪_S)`.  If `Hⁿ(ε^*E)` vanishes on the small étale site of an open `V`
of `S`, then `Hⁿ(E)|_V` vanishes. -/
public theorem isZero_homology_over_of_isZero_homology_over_associatedModule (V : S.Opens)
    (E : DerivedCategory (SheafOfModules.{u} S.ringCatSheaf)) (n : ℤ)
    (h : IsZero (((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (structureSheaf B S hS)) n).obj
      ((associatedModuleOfSheaf B S hS).mapDerivedCategory.obj E)).over
        ((opensToSmallEtale B S hS).obj V))) :
    IsZero (((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} S.ringCatSheaf) n).obj E).over V) := by
  refine isZero_over_of_isZero_over_associatedModule B S hS V _ ?_
  exact h.of_iso ((SheafOfModules.overFunctor.{u} (structureSheaf B S hS)
    ((opensToSmallEtale B S hS).obj V)).mapIso
      ((associatedModuleDerivedHomologyIso B S hS n).app E).symm)

end Derived

end AlgebraicGeometry.SmallEtale

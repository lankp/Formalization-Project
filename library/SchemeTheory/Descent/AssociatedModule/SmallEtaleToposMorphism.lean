/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleToposMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.AssociatedModule.SmallEtaleImageSections

/-!
# The morphism of topoi `S_étale ⟶ S_Zar`

For a scheme `S`, the inclusion of the small Zariski site into the small étale site gives a morphism
of topoi `ε : S_étale ⟶ S_Zar`: the restriction `ε_*` of sheaves of sets has the left adjoint `ε⁻¹`,
and `ε⁻¹` is left exact. The sheaf `ε⁻¹F` is the sheafification of the presheaf that sends an object
`V` to the sections of `F` over the image of `V` in `S`.

## Main definitions

* `AlgebraicGeometry.SmallEtale.toposInverseImage`: the functor `ε⁻¹` on sheaves of sets.
* `AlgebraicGeometry.SmallEtale.toposInverseImageAuxIso`: the description of `ε⁻¹` as a
  sheafification.
* `AlgebraicGeometry.SmallEtale.toZariskiMorphismOfTopoi`: the morphism of topoi `ε`.

## Main results

* `AlgebraicGeometry.SmallEtale.preservesFiniteLimits_toposInverseImage`: the functor `ε⁻¹` is left
  exact.

## References

* [Stacks Project, Tag 070R](https://stacks.math.columbia.edu/tag/070R)
* [Stacks Project, Tag 00XA](https://stacks.math.columbia.edu/tag/00XA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Presheaves on the small étale site of `S` with values in `Type u` have a left exact
sheafification. -/
instance hasSheafify_smallType : HasSheafify (topology B S hS) (Type u) :=
  hasSheafifyEssentiallySmallSite.{u} _ _

/-- The functor that sends a sheaf of sets `F` on `S` to the sheafification of the presheaf
`V ↦ F(im V)` on the small étale site. -/
noncomputable def toposInverseImageAux :
    Sheaf (Opens.grothendieckTopology ↥S) (Type u) ⥤ Sheaf (topology B S hS) (Type u) :=
  sheafToPresheaf (Opens.grothendieckTopology ↥S) (Type u) ⋙
    (whiskeringLeft _ _ _).obj (imageOpenFunctor B S hS).op ⋙
      presheafToSheaf (topology B S hS) (Type u)

/-- The functor `toposInverseImageAux` is left adjoint to the restriction of sheaves of sets to
the small Zariski site. -/
noncomputable def toposInverseImageAuxAdjunction :
    toposInverseImageAux B S hS ⊣
      (opensToSmallEtale B S hS).sheafPushforwardContinuous (Type u)
        (Opens.grothendieckTopology ↥S) (topology B S hS) :=
  ((Adjunction.whiskerLeft (Type u) (imageOpenAdjunction B S hS).op).comp
      (sheafificationAdjunction (topology B S hS) (Type u))).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf _ _) (FullyFaithful.id _)
    (Iso.refl (sheafToPresheaf (Opens.grothendieckTopology ↥S) (Type u) ⋙
      ((whiskeringLeft _ _ _).obj (imageOpenFunctor B S hS).op ⋙
        presheafToSheaf (topology B S hS) (Type u))))
    (Iso.refl _)

/-- The restriction of sheaves of sets from the small étale site to the small Zariski site has a
left adjoint. -/
instance isRightAdjoint_sheafPushforwardContinuous_type :
    ((opensToSmallEtale B S hS).sheafPushforwardContinuous (Type u)
      (Opens.grothendieckTopology ↥S) (topology B S hS)).IsRightAdjoint :=
  (toposInverseImageAuxAdjunction B S hS).isRightAdjoint

/-- The inverse image `ε⁻¹` of sheaves of sets: the pullback along the inclusion of the small
Zariski site of `S` into the small étale site. -/
noncomputable def toposInverseImage :
    Sheaf (Opens.grothendieckTopology ↥S) (Type u) ⥤ Sheaf (topology B S hS) (Type u) :=
  (opensToSmallEtale B S hS).sheafPullback (Type u)
    (Opens.grothendieckTopology ↥S) (topology B S hS)

/-- The functor `ε⁻¹` is left adjoint to `ε_*` on sheaves of sets. -/
noncomputable def toposAdjunction :
    toposInverseImage B S hS ⊣
      (opensToSmallEtale B S hS).sheafPushforwardContinuous (Type u)
        (Opens.grothendieckTopology ↥S) (topology B S hS) :=
  Functor.sheafAdjunctionContinuous _ _ _ _

/-- The inverse image `ε⁻¹F` of a sheaf of sets is the sheafification of the presheaf
`V ↦ F(im V)`. -/
noncomputable def toposInverseImageAuxIso :
    toposInverseImageAux B S hS ≅ toposInverseImage B S hS :=
  Adjunction.leftAdjointUniq (toposInverseImageAuxAdjunction B S hS) (toposAdjunction B S hS)

/-- The functor `toposInverseImageAux` is left exact. -/
instance preservesFiniteLimits_toposInverseImageAux :
    PreservesFiniteLimits (toposInverseImageAux B S hS) :=
  have : PreservesFiniteLimits ((whiskeringLeft (SmallEtale B S hS)ᵒᵖ (S.Opens)ᵒᵖ
      (Type u)).obj (imageOpenFunctor B S hS).op ⋙
      presheafToSheaf (topology B S hS) (Type u)) :=
    comp_preservesFiniteLimits _ _
  comp_preservesFiniteLimits _ _

/-- The functor `ε⁻¹` is left exact on sheaves of sets. -/
instance preservesFiniteLimits_toposInverseImage :
    PreservesFiniteLimits (toposInverseImage B S hS) :=
  preservesFiniteLimits_of_natIso (toposInverseImageAuxIso B S hS)

/-! ### The morphism of topoi -/

/-- The morphism of topoi `ε : S_étale ⟶ S_Zar`, given by the adjunction `ε⁻¹ ⊣ ε_*`. -/
@[sga "4 VII 4.2.2"]
noncomputable def toZariskiMorphismOfTopoi :
    MorphismOfTopoi (ringedTopos B S hS).Topos S.zariskiRingedTopos.Topos where
  pushforward := (opensToSmallEtale B S hS).sheafPushforwardContinuous (Type u)
    (Opens.grothendieckTopology ↥S) (topology B S hS)
  inverseImage := toposInverseImage B S hS
  adj := toposAdjunction B S hS
  preservesFiniteLimits := preservesFiniteLimits_toposInverseImage B S hS

/-- The morphism of topoi `ε`, with the two categories of sheaves of sets in place of the topoi
of the ringed topoi. It is an abbreviation, so that the universes of the two sites are found by
unification. -/
noncomputable abbrev toposHom :
    MorphismOfTopoi (Sheaf (topology B S hS) (Type u))
      (Sheaf (Opens.grothendieckTopology ↥S) (Type u)) :=
  toZariskiMorphismOfTopoi B S hS

/-- The pushforward of `toZariskiMorphismOfTopoi` is the pushforward of sheaves of sets along
the continuous functor `opensToSmallEtale`. -/
@[simp]
theorem toZariskiMorphismOfTopoi_pushforward :
    (toZariskiMorphismOfTopoi B S hS).pushforward =
      (opensToSmallEtale B S hS).sheafPushforwardContinuous (Type u)
        (Opens.grothendieckTopology ↥S) (topology B S hS) := rfl

/-- The inverse image of `toZariskiMorphismOfTopoi` is `toposInverseImage`. -/
@[simp]
theorem toZariskiMorphismOfTopoi_inverseImage :
    (toZariskiMorphismOfTopoi B S hS).inverseImage = toposInverseImage B S hS := rfl

/-- The adjunction of `toZariskiMorphismOfTopoi` is `toposAdjunction`. -/
@[simp]
theorem toZariskiMorphismOfTopoi_adj :
    (toZariskiMorphismOfTopoi B S hS).adj = toposAdjunction B S hS := rfl

end AlgebraicGeometry.SmallEtale

end

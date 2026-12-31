/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NoetherianApproximation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.KernelPairRelation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite

/-!
# Noetherian approximations of an algebraic space

## Main definitions

* `AlgebraicGeometry.Space.NoetherianApproximation`: `X` as the limit of a directed system, with
  affine transition morphisms, of quasi-separated algebraic spaces of finite type over `Spec ℤ`.

## Main results

* `AlgebraicGeometry.Space.exists_iso_of_common_presentation`,
  `AlgebraicGeometry.Space.exists_iso_of_isomorphic_presentations`: two algebraic spaces with the
  same étale presentation are isomorphic.

## References

* [Stacks Project, Tag 07SU](https://stacks.math.columbia.edu/tag/07SU)
* [Stacks Project, Tag 0262](https://stacks.math.columbia.edu/tag/0262)
* [Stacks Project, Tag 03WF](https://stacks.math.columbia.edu/tag/03WF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The identity of a presheaf on the big fppf site is affine. -/
theorem isAffineHom_id (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :
    IsAffineHom B S hS (𝟙 F) :=
  fun Z k ↦ ⟨Z, k, 𝟙 _, by
    simpa using IsPullback.of_vert_isIso (fst := k) (snd := (𝟙 _ : _ ⟶ _)) ⟨by simp⟩⟩

/-- A Noetherian approximation of a presheaf `X` on the big fppf site of `S`: `X` as the limit of
an inverse system over a nonempty directed set, with affine transition morphisms, of algebraic
spaces that are quasi-separated and of finite type over `Spec ℤ`. -/
structure NoetherianApproximation (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) where
  /-- The directed set indexing the system. -/
  I : Type u
  /-- Its order. -/
  [preorder : Preorder I]
  /-- It is not empty. -/
  [nonempty : Nonempty I]
  /-- It is directed. -/
  [isDirected : IsDirected I (· ≤ ·)]
  /-- The inverse system. -/
  diagram : Iᵒᵖ ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u
  /-- Every stage is an algebraic space over `S`. -/
  isAlgebraicSpace (j : Iᵒᵖ) : IsAlgebraicSpace B S hS (diagram.obj j)
  /-- The transition morphisms are affine. -/
  isAffineHom_map {j j' : Iᵒᵖ} (g : j ⟶ j') : IsAffineHom B S hS (diagram.map g)
  /-- Every stage is quasi-separated. -/
  isAbsolutelyQuasiSeparated (j : Iᵒᵖ) :
    IsAbsolutelyQuasiSeparated B S hS (diagram.obj j)
  /-- Every stage is of finite type over `Spec ℤ`. -/
  isFiniteTypeOverIntegers (j : Iᵒᵖ) :
    IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal
      (terminal.from (viewOverIntegers B S hS (diagram.obj j)))
  /-- The projections from `X` to the stages. -/
  π : (Functor.const Iᵒᵖ).obj X ⟶ diagram
  /-- They exhibit `X` as the limit of the system. -/
  isLimit : IsLimit (Cone.mk X π)

namespace NoetherianApproximation

attribute [instance] preorder nonempty isDirected

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A Noetherian approximation of `X` as one of a presheaf isomorphic to `X`. -/
def ofIso (A : NoetherianApproximation B S hS X) (e : X ≅ Y) :
    NoetherianApproximation B S hS Y :=
  { I := A.I
    diagram := A.diagram
    isAlgebraicSpace := A.isAlgebraicSpace
    isAffineHom_map := A.isAffineHom_map
    isAbsolutelyQuasiSeparated := A.isAbsolutelyQuasiSeparated
    isFiniteTypeOverIntegers := A.isFiniteTypeOverIntegers
    π := (Functor.const _).map e.inv ≫ A.π
    isLimit := A.isLimit.ofIsoLimit (Cone.ext e (fun j ↦ by simp)) }

end NoetherianApproximation

/-! ### Uniqueness of the quotient -/

/-- Two algebraic spaces with surjective étale morphisms from the same `U` that have the same
kernel pair are isomorphic, compatibly with these morphisms. -/
theorem exists_iso_of_common_presentation
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X X' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {R U : BigFppfOver B S hS} {s t : R ⟶ U}
    {f : yoneda.obj U ⟶ X} {f' : yoneda.obj U ⟶ X'}
    (hR : IsPullback (yoneda.map s) (yoneda.map t) f f)
    (hR' : IsPullback (yoneda.map s) (yoneda.map t) f' f')
    (hX : IsAlgebraicSpace B S hS X) (hX' : IsAlgebraicSpace B S hS X')
    (hsurj : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f)
    (hetale : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f)
    (hsurj' : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f')
    (hetale' : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f') :
    ∃ e : X ≅ X', f ≫ e.hom = f' := by
  obtain ⟨hRsh, hUsh, hc⟩ := isCoequalizer_of_surjectiveEtale B S hS f s t hR hX hsurj hetale
  obtain ⟨hRsh', hUsh', hc'⟩ :=
    isCoequalizer_of_surjectiveEtale B S hS f' s t hR' hX' hsurj' hetale'
  set J := BigFppfOver.topology B S hS
  let RF : Sheaf J (Type u) := ⟨yoneda.obj R, hRsh⟩
  let UF : Sheaf J (Type u) := ⟨yoneda.obj U, hUsh⟩
  let FF : Sheaf J (Type u) := ⟨X, hX.isSheaf⟩
  let FF' : Sheaf J (Type u) := ⟨X', hX'.isSheaf⟩
  let sf : RF ⟶ UF := ⟨yoneda.map s⟩
  let tf : RF ⟶ UF := ⟨yoneda.map t⟩
  let ff : UF ⟶ FF := ⟨f⟩
  let ff' : UF ⟶ FF' := ⟨f'⟩
  have w : sf ≫ ff = tf ≫ ff := Sheaf.hom_ext hR.w
  have w' : sf ≫ ff' = tf ≫ ff' := Sheaf.hom_ext hR'.w
  obtain ⟨h1⟩ : Nonempty (IsColimit (Cofork.ofπ ff w)) := hc
  obtain ⟨h2⟩ : Nonempty (IsColimit (Cofork.ofπ ff' w')) := hc'
  refine ⟨(sheafToPresheaf J (Type u)).mapIso (h1.coconePointUniqueUpToIso h2), ?_⟩
  exact congrArg InducedCategory.Hom.hom
    (h1.comp_coconePointUniqueUpToIso_hom h2 WalkingParallelPair.one)

/-- Two algebraic spaces with surjective étale morphisms from the same `U` whose kernel pairs are
isomorphic over `U` are isomorphic, compatibly with these morphisms. -/
theorem exists_iso_of_isomorphic_presentations
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X X' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {R R' U : BigFppfOver B S hS}
    {s t : R ⟶ U} {s' t' : R' ⟶ U}
    {f : yoneda.obj U ⟶ X} {f' : yoneda.obj U ⟶ X'}
    (hR : IsPullback (yoneda.map s) (yoneda.map t) f f)
    (hR' : IsPullback (yoneda.map s') (yoneda.map t') f' f')
    (i : R ≅ R') (hs : i.hom ≫ s' = s) (ht : i.hom ≫ t' = t)
    (hX : IsAlgebraicSpace B S hS X) (hX' : IsAlgebraicSpace B S hS X')
    (hsurj : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f)
    (hetale : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f)
    (hsurj' : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f')
    (hetale' : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f') :
    ∃ e : X ≅ X', f ≫ e.hom = f' := by
  refine exists_iso_of_common_presentation B S hS hR
    (hR'.of_iso' (yoneda.mapIso i) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp)
      (by simp)) hX hX' hsurj hetale hsurj' hetale'
  · simpa [← Functor.map_comp] using congrArg yoneda.map hs
  · simpa [← Functor.map_comp] using congrArg yoneda.map ht

end AlgebraicGeometry.Space

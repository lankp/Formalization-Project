/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/RelativeApproximationEnlargement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, documentation, imports and
proofs revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSiteAffineReflects
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSiteFiniteType
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSiteLimits
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ArrowLimitComponents
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FullyFaithfulLimitDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.RelativeApproximation

/-!
# Relative approximations descend along an enlargement of the big fppf site

Let `B ⊆ B'` be big fppf sites and `f` a morphism of algebraic spaces over `Spec ℤ` on `B`. If the
inverse image of `f` on `B'` is the limit of an inverse system of morphisms of quasi-separated
algebraic spaces of finite type over `Spec ℤ` with affine transition morphisms, then so is `f`.

## Main results

* `AlgebraicGeometry.Space.isFiniteType_viewOverIntegers_of_iso`: the property that the view over
  `Spec ℤ` is of finite type is invariant under isomorphism.
* `AlgebraicGeometry.Space.isAffineHom_of_arrowIso`: Affineness of a morphism is invariant under
  conjugation by isomorphisms.
* `AlgebraicGeometry.Space.hasRelativeApproximation_of_changeBigSite`: Relative approximations
  descend along an enlargement of the big fppf site.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- The property of being of finite type over `Spec ℤ` is invariant under isomorphism. -/
theorem isFiniteType_terminal_of_iso {B : BigFppfSite.{u}}
    {F G : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u} (e : F ≅ G)
    (h : IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal (terminal.from F)) :
    IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal (terminal.from G) :=
  ⟨(isLocallyOfFiniteType_terminal_iff_of_iso B _ B.contains_terminal e).mp h.1,
    isQuasiCompact_of_isPullback B (⊤_ Scheme.{u}) B.contains_terminal
      (IsPullback.of_horiz_isIso (fst := e.inv) (snd := terminal.from G)
        (f := terminal.from F) (g := 𝟙 _) ⟨terminal.hom_ext _ _⟩) h.2⟩

/-- The property that the view over `Spec ℤ` is of finite type is invariant under isomorphism. -/
theorem isFiniteType_viewOverIntegers_of_iso {B : BigFppfSite.{u}}
    {F G : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u} (e : F ≅ G)
    (h : IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal
      (terminal.from (viewOverIntegers B (⊤_ Scheme.{u}) B.contains_terminal F))) :
    IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal
      (terminal.from (viewOverIntegers B (⊤_ Scheme.{u}) B.contains_terminal G)) :=
  isFiniteType_terminal_of_iso ((OverShriek.relocalizePresheafFunctor _).mapIso e) h

/-- Affineness of a morphism is invariant under conjugation by isomorphisms. -/
theorem isAffineHom_of_arrowIso {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F G F' G' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (g : F ⟶ G) (e₁ : F' ≅ F) (e₂ : G ≅ G')
    (hg : IsAffineHom B S hS g) : IsAffineHom B S hS (e₁.hom ≫ g ≫ e₂.hom) :=
  isAffineHom_comp B S hS _ _ (isAffineHom_of_isIso e₁.hom)
    (isAffineHom_comp B S hS _ _ hg (isAffineHom_of_isIso e₂.hom))

variable (B B' : BigFppfSite.{u}) (h : IsContained (τ := .fppf) B B')

/-- A quasi-separated algebraic space of finite type over `Spec ℤ` on the larger site is the inverse
image of an algebraic space on the smaller one. -/
theorem mem_essImage_changeBigSite_comp_ι
    {F : (BigFppfOver B' (⊤_ Scheme.{u}) (largerContains h B.contains_terminal))ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B' (⊤_ Scheme.{u}) (largerContains h B.contains_terminal) F)
    (hqs : IsAbsolutelyQuasiSeparated B' (⊤_ Scheme.{u}) (largerContains h B.contains_terminal) F)
    (hft : IsFiniteType B' (⊤_ Scheme.{u}) (largerContains h B.contains_terminal) (terminal.from
      (viewOverIntegers B' (⊤_ Scheme.{u}) (largerContains h B.contains_terminal) F))) :
    (changeBigSite B B' h (⊤_ Scheme.{u}) B.contains_terminal ⋙ ObjectProperty.ι _).essImage F := by
  obtain ⟨X, ⟨e⟩⟩ := mem_essImage_changeBigSite_of_isFiniteType B B' h ⟨F, hF⟩ hqs hft
  exact ⟨X, ⟨(ObjectProperty.ι _).mapIso e⟩⟩

/-- An algebraic space on the smaller site whose inverse image is isomorphic to a quasi-separated
algebraic space of finite type over `Spec ℤ` is itself quasi-separated and of finite type. -/
theorem isAbsolutelyQuasiSeparated_and_isFiniteType_of_changeBigSite_iso
    {F : (BigFppfOver B' (⊤_ Scheme.{u}) (largerContains h B.contains_terminal))ᵒᵖ ⥤ Type u}
    (hqs : IsAbsolutelyQuasiSeparated B' (⊤_ Scheme.{u}) (largerContains h B.contains_terminal) F)
    (hft : IsFiniteType B' (⊤_ Scheme.{u}) (largerContains h B.contains_terminal) (terminal.from
      (viewOverIntegers B' (⊤_ Scheme.{u}) (largerContains h B.contains_terminal) F)))
    (Z : AlgebraicSpaces B (⊤_ Scheme.{u}) B.contains_terminal)
    (e : ((changeBigSite B B' h (⊤_ Scheme.{u}) B.contains_terminal).obj Z).obj ≅ F) :
    IsAbsolutelyQuasiSeparated B (⊤_ Scheme.{u}) B.contains_terminal Z.obj ∧
      IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal
        (terminal.from (viewOverIntegers B (⊤_ Scheme.{u}) B.contains_terminal Z.obj)) :=
  isAbsolutelyQuasiSeparated_and_isFiniteType_of_changeBigSite B B' h Z
    (isQuasiSeparatedOver_of_iso B' (⊤_ Scheme.{u}) (largerContains h B.contains_terminal)
      ((OverShriek.relocalizePresheafFunctor _).mapIso e.symm) hqs)
    (isFiniteType_viewOverIntegers_of_iso e.symm hft)

/-- A morphism of algebraic spaces on the smaller site whose inverse image is isomorphic to an
affine morphism is affine. -/
theorem isAffineHom_of_changeBigSite_iso
    {X Y : AlgebraicSpaces B (⊤_ Scheme.{u}) B.contains_terminal} (f : X ⟶ Y)
    {F G : (BigFppfOver B' (⊤_ Scheme.{u}) (largerContains h B.contains_terminal))ᵒᵖ ⥤ Type u}
    (g : F ⟶ G)
    (e : ((changeBigSite B B' h (⊤_ Scheme.{u}) B.contains_terminal).obj X).obj ≅ F)
    (e' : ((changeBigSite B B' h (⊤_ Scheme.{u}) B.contains_terminal).obj Y).obj ≅ G)
    (w : e.hom ≫ g ≫ e'.inv =
      ((changeBigSite B B' h (⊤_ Scheme.{u}) B.contains_terminal).map f).hom)
    (hg : IsAffineHom B' (⊤_ Scheme.{u}) (largerContains h B.contains_terminal) g) :
    IsAffineHom B (⊤_ Scheme.{u}) B.contains_terminal f.hom :=
  isAffineHom_of_isAffineHom_changeBigSite B B' h _ B.contains_terminal f
    (w ▸ isAffineHom_of_arrowIso g e e'.symm hg)

/-- Let `B'` be a larger big fppf site and `f` a morphism of algebraic spaces on `B`. If a relative
approximation of the image of `f` on `B'` comes from a system on `B` with limit `f`, then `f` has a
relative approximation. -/
private theorem hasRelativeApproximation_of_iso_changeBigSite
    {X Y : AlgebraicSpaces B (⊤_ Scheme.{u}) B.contains_terminal} (f : X ⟶ Y)
    (R : RelativeApproximation B'
      ((changeBigSite B B' h (⊤_ Scheme.{u}) B.contains_terminal).map f).hom) :
    let _ := R.preorder
    let Ψ := changeBigSite B B' h (⊤_ Scheme.{u}) B.contains_terminal ⋙ ObjectProperty.ι _
    ∀ (K : R.Iᵒᵖ ⥤ Arrow (AlgebraicSpaces B (⊤_ Scheme.{u}) B.contains_terminal))
      (_ : K ⋙ Ψ.mapArrow ≅ R.diagram)
      (ρ : (Functor.const R.Iᵒᵖ).obj (Arrow.mk f) ⟶ K)
      (_ : IsLimit (Ψ.mapArrow.mapCone (Cone.mk (Arrow.mk f) ρ))),
      HasRelativeApproximation B f.hom := by
  intro _ Ψ K e ρ hρ
  let _ := R.nonempty
  let _ := R.isDirected
  have hl j := isAbsolutelyQuasiSeparated_and_isFiniteType_of_changeBigSite_iso B B' h
    (R.isAbsolutelyQuasiSeparated_left j) (R.isFiniteTypeOverIntegers_left j) (K.obj j).left
    (Arrow.leftFunc.mapIso (e.app j))
  have hr j := isAbsolutelyQuasiSeparated_and_isFiniteType_of_changeBigSite_iso B B' h
    (R.isAbsolutelyQuasiSeparated_right j) (R.isFiniteTypeOverIntegers_right j) (K.obj j).right
    (Arrow.rightFunc.mapIso (e.app j))
  let ι := ObjectProperty.ι (IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal)
  have hlim : IsLimit (ι.mapArrow.mapCone (Cone.mk _ ρ)) := Comma.fstSndJointlyReflectLimit
    (isLimitOfIsLimitChangeBigSite B B' h _ B.contains_terminal
      (Arrow.leftFunc.mapCone (Cone.mk _ ρ))
      (Arrow.isLimitLeftOfIsLimit hρ))
    (isLimitOfIsLimitChangeBigSite B B' h _ B.contains_terminal
      (Arrow.rightFunc.mapCone (Cone.mk _ ρ))
      (Arrow.isLimitRightOfIsLimit initialIsInitial hρ))
  exact ⟨RelativeApproximation.mk (I := R.I) (diagram := K ⋙ ι.mapArrow)
    (isAlgebraicSpace_left := fun j ↦ (K.obj j).left.property)
    (isAlgebraicSpace_right := fun j ↦ (K.obj j).right.property)
    (isAffineHom_left := fun {a b} g ↦ isAffineHom_of_changeBigSite_iso B B' h _ _
      (Arrow.leftFunc.mapIso (e.app a)) (Arrow.leftFunc.mapIso (e.app b))
      (congrArg CommaMorphism.left (NatIso.naturality_2 e g)) (R.isAffineHom_left g))
    (isAffineHom_right := fun {a b} g ↦ isAffineHom_of_changeBigSite_iso B B' h _ _
      (Arrow.rightFunc.mapIso (e.app a)) (Arrow.rightFunc.mapIso (e.app b))
      (congrArg CommaMorphism.right (NatIso.naturality_2 e g)) (R.isAffineHom_right g))
    (isAbsolutelyQuasiSeparated_left := fun j ↦ (hl j).1)
    (isAbsolutelyQuasiSeparated_right := fun j ↦ (hr j).1)
    (isFiniteTypeOverIntegers_left := fun j ↦ (hl j).2)
    (isFiniteTypeOverIntegers_right := fun j ↦ (hr j).2)
    (π := Functor.whiskerRight ρ ι.mapArrow) (isLimit := hlim)⟩

/-- Relative approximations descend along an enlargement of the big fppf site. -/
theorem hasRelativeApproximation_of_changeBigSite
    {X Y : AlgebraicSpaces B (⊤_ Scheme.{u}) B.contains_terminal}
    (f : X ⟶ Y)
    (hR : HasRelativeApproximation B'
      ((changeBigSite B B' h (⊤_ Scheme.{u}) B.contains_terminal).map f).hom) :
    HasRelativeApproximation B f.hom := by
  obtain ⟨R⟩ := hR
  let _ := R.preorder
  obtain ⟨hF⟩ := changeBigSite_fullyFaithful B B' h (⊤_ Scheme.{u}) B.contains_terminal
  have _ := hF.full
  have _ := hF.faithful
  let Ψ := changeBigSite B B' h (⊤_ Scheme.{u}) B.contains_terminal ⋙ ObjectProperty.ι _
  obtain ⟨K, e, ρ, -, ⟨hρ⟩⟩ := Ψ.mapArrow.exists_isLimit_mapCone_of_essImage (X := Arrow.mk f)
    (fun j ↦ Ψ.mem_essImage_mapArrow
      (mem_essImage_changeBigSite_comp_ι B B' h (R.isAlgebraicSpace_left j)
        (R.isAbsolutelyQuasiSeparated_left j) (R.isFiniteTypeOverIntegers_left j))
      (mem_essImage_changeBigSite_comp_ι B B' h (R.isAlgebraicSpace_right j)
        (R.isAbsolutelyQuasiSeparated_right j) (R.isFiniteTypeOverIntegers_right j)))
    R.π R.isLimit
  exact hasRelativeApproximation_of_iso_changeBigSite B B' h f R K e ρ hρ

end AlgebraicGeometry.Space

end

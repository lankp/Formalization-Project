/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/EventualMonomorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, documentation, imports and
proofs revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.EventualIsomorphism
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Limits.LimitTail
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Separated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiSeparatedAbsolute
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.ClosedImmersion
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Immersion
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
public import SchemeTheory.LimitsOfSchemes.SmallDominantIndex

/-!
# Monomorphisms into a directed limit of algebraic spaces

Let `X = lim Xᵢ` be a directed limit of quasi-separated algebraic spaces over a base algebraic
space, with affine transition morphisms. Let `Y ⟶ X` be a monomorphism with `Y` quasi-compact and
locally of finite type over the base. Then `Y ⟶ Xᵢ` is a monomorphism for all sufficiently large
`i`.

## Main results

* `AlgebraicGeometry.Space.eventually_mono_comp_limitπ`: let `X = lim Xᵢ` be a directed limit of
  algebraic spaces over an algebraic space `Bspace`, with affine transition morphisms and
  quasi-separated stages, and let `f : Y ⟶ X` be a monomorphism whose source is quasi-compact and
  locally of finite type over `Bspace`. Then `Y ⟶ Xᵢ` is a monomorphism for all sufficiently large
  `i`.

## References

* [Stacks Project, Tag 0828](https://stacks.math.columbia.edu/tag/0828)
* [Stacks Project, Tag 03KN](https://stacks.math.columbia.edu/tag/03KN)
* [Stacks Project, Tag 084P](https://stacks.math.columbia.edu/tag/084P)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Filter Opposite

universe u v

namespace CategoryTheory.Limits

variable {C : Type*} [Category* C] [HasPullbacks C]

/-- The comparison `Y ×_P Y' ⟶ Y ×_Q Y'` induced by a morphism `i : P ⟶ Q` is a base change of the
relative diagonal of `i`. -/
theorem isPullback_map_diagonal_of_comp_eq {Y Y' P Q : C} (a : Y ⟶ P) (b : Y' ⟶ P)
    (i : P ⟶ Q) (a' : Y ⟶ Q) (b' : Y' ⟶ Q) (ha : a ≫ i = a') (hb : b ≫ i = b') :
    IsPullback (pullback.fst a b ≫ a)
      (pullback.map a b a' b' (𝟙 Y) (𝟙 Y') i (by simp [ha]) (by simp [hb]))
      (pullback.diagonal i)
      (pullback.map a' b' i i a b (𝟙 Q) (by simp [ha]) (by simp [hb])) := by
  subst ha hb
  exact pullback_map_diagonal_isPullback a b i

namespace Cone

variable {J : Type*} [Category* J] {D : J ⥤ C} (c : Cone D) {Y : C} (f : Y ⟶ c.pt)

/-- The inverse system of the kernel pairs `Y ×_{D j} Y` of the composites `Y ⟶ c.pt ⟶ D j`, with
the transition morphisms induced by those of `D`. -/
noncomputable abbrev kernelPairDiagram : J ⥤ C where
  obj j := pullback (f ≫ c.π.app j) (f ≫ c.π.app j)
  map {j k} φ := pullback.map _ _ _ _ (𝟙 Y) (𝟙 Y) (D.map φ) (by simp) (by simp)
  map_id j := by apply pullback.hom_ext <;> simp
  map_comp φ ψ := by apply pullback.hom_ext <;> simp

/-- The transition morphisms of the system of kernel pairs commute with the first projections
`pullback.fst`. -/
@[reassoc (attr := simp)]
theorem kernelPairDiagram_map_fst {j k : J} (φ : j ⟶ k) :
    (c.kernelPairDiagram f).map φ ≫ pullback.fst _ _ = pullback.fst _ _ := by
  simp [kernelPairDiagram]

/-- The transition morphisms of the system of kernel pairs commute with the second projections
`pullback.snd`. -/
@[reassoc (attr := simp)]
theorem kernelPairDiagram_map_snd {j k : J} (φ : j ⟶ k) :
    (c.kernelPairDiagram f).map φ ≫ pullback.snd _ _ = pullback.snd _ _ := by
  simp [kernelPairDiagram]

/-- Each transition morphism of the system of kernel pairs is a base change of the relative diagonal
of the corresponding transition morphism of `D`. -/
theorem isPullback_kernelPairDiagram_map {j k : J} (φ : j ⟶ k) :
    IsPullback (pullback.fst _ _ ≫ f ≫ c.π.app j) ((c.kernelPairDiagram f).map φ)
      (pullback.diagonal (D.map φ))
      (pullback.map _ _ _ _ (f ≫ c.π.app j) (f ≫ c.π.app j) (𝟙 (D.obj k)) (by simp)
        (by simp)) :=
  isPullback_map_diagonal_of_comp_eq (f ≫ c.π.app j) (f ≫ c.π.app j) (D.map φ)
    (f ≫ c.π.app k) (f ≫ c.π.app k) (by simp) (by simp)

/-- The cone of relative diagonals `Y ⟶ Y ×_{D j} Y` over the system of kernel pairs. -/
noncomputable abbrev kernelPairDiagonalCone : Cone (c.kernelPairDiagram f) where
  pt := Y
  π :=
    { app := fun j ↦ pullback.diagonal (f ≫ c.π.app j)
      naturality := fun j k φ ↦ by apply pullback.hom_ext <;> simp [kernelPairDiagram] }

/-- Over a cofiltered index category, the relative diagonals of a monomorphism into the cone point
of a limiting cone form a limiting cone over the kernel pairs at the stages. -/
noncomputable def isLimitKernelPairDiagonalCone [IsCofiltered J] (hc : IsLimit c) [Mono f] :
    IsLimit (c.kernelPairDiagonalCone f) := by
  have j₀ : J := Classical.choice IsCofiltered.nonempty
  have hfst : ∀ (σ : Cone (c.kernelPairDiagram f)) (j : J),
      σ.π.app j ≫ pullback.fst _ _ = σ.π.app j₀ ≫ pullback.fst _ _ := fun σ j ↦ by
    rw [← σ.w (IsCofiltered.minToLeft j j₀), ← σ.w (IsCofiltered.minToRight j j₀),
      Category.assoc, Category.assoc, kernelPairDiagram_map_fst, kernelPairDiagram_map_fst]
  have hsnd : ∀ (σ : Cone (c.kernelPairDiagram f)) (j : J),
      σ.π.app j ≫ pullback.snd _ _ = σ.π.app j₀ ≫ pullback.snd _ _ := fun σ j ↦ by
    rw [← σ.w (IsCofiltered.minToLeft j j₀), ← σ.w (IsCofiltered.minToRight j j₀),
      Category.assoc, Category.assoc, kernelPairDiagram_map_snd, kernelPairDiagram_map_snd]
  have hfstsnd : ∀ σ : Cone (c.kernelPairDiagram f),
      σ.π.app j₀ ≫ pullback.fst _ _ = σ.π.app j₀ ≫ pullback.snd _ _ := fun σ ↦ by
    refine (cancel_mono f).1 (hc.hom_ext fun j ↦ ?_)
    have h := σ.π.app j ≫= pullback.condition (f := f ≫ c.π.app j) (g := f ≫ c.π.app j)
    rw [reassoc_of% (hfst σ j), reassoc_of% (hsnd σ j)] at h
    simpa only [Category.assoc] using h
  exact
    { lift := fun σ ↦ σ.π.app j₀ ≫ pullback.fst _ _
      fac := fun σ j ↦ by
        apply pullback.hom_ext
        · simpa using (hfst σ j).symm
        · simpa [hfstsnd σ] using (hsnd σ j).symm
      uniq := fun σ m hm ↦ by
        rw [← hm j₀]
        simp }

end Cone

end CategoryTheory.Limits

namespace AlgebraicGeometry.Space

/-- For an inverse system with affine transition morphisms, the transition morphisms of the system
of kernel pairs `Y ×_{Xᵢ} Y` are closed immersions. -/
theorem isClosedImmersion_kernelPairDiagram_map {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {J : Type*} [Category* J] {D : J ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hD : ∀ j, IsAlgebraicSpace B S hS (D.obj j)) (c : Cone D)
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : Y ⟶ c.pt) {j k : J} (φ : j ⟶ k)
    (hφ : IsAffineHom B S hS (D.map φ)) :
    IsClosedImmersion B S hS ((c.kernelPairDiagram f).map φ) :=
  have : MorphismProperty.IsStableUnderBaseChange (MorphismProperty.presheaf
      (MorphismProperty.inverseImage
        (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) := MorphismProperty.relative_isStableUnderBaseChange _
  MorphismProperty.of_isPullback (c.isPullback_kernelPairDiagram_map f φ)
    (isSeparated_of_isAffineHom B S hS (D.map φ) (hD j) (hD k) hφ)

/-- [Stacks Project, Tag 0828], part (4). Let `X = lim Xᵢ` be a directed limit of algebraic spaces
over an algebraic space `Bspace`, with affine transition morphisms and quasi-separated stages, and
let `f : Y ⟶ X` be a monomorphism whose source is quasi-compact and locally of finite type over
`Bspace`. Then `Y ⟶ Xᵢ` is a monomorphism for all sufficiently large `i`. -/
@[stacks 0828 "part (4): monomorphism"]
theorem eventually_mono_comp_limitπ
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (contains : B.Contains S)
    {I : Type v} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (Bspace : (BigFppfOver B S contains)ᵒᵖ ⥤ Type u)
    (algebraicBase : IsAlgebraicSpace B S contains Bspace)
    (D : Iᵒᵖ ⥤ (BigFppfOver B S contains)ᵒᵖ ⥤ Type u)
    (algebraicStage : ∀ i, IsAlgebraicSpace B S contains (D.obj (op i)))
    (t : D ⟶ (Functor.const Iᵒᵖ).obj Bspace)
    (c : Cone D) (isLimit : IsLimit c) (s : c.pt ⟶ Bspace)
    (commutes : c.π ≫ t = (Functor.const Iᵒᵖ).map s)
    (Y : (BigFppfOver B S contains)ᵒᵖ ⥤ Type u) (algebraic : IsAlgebraicSpace B S contains Y)
    (quasiCompact : IsQuasiCompactSpace B S contains Y)
    (f : Y ⟶ c.pt) [Mono f]
    (affine : ∀ ⦃i j : I⦄ (h : i ≤ j), IsAffineHom B S contains (D.map (homOfLE h).op))
    (quasiSeparated : ∀ i,
      IsAbsolutelyQuasiSeparated B S contains (D.obj (op i)))
    (finiteType : IsLocallyOfFiniteType B S contains (f ≫ s)) :
    ∀ᶠ i in atTop, Mono (f ≫ c.π.app (op i)) := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  let Z := c.kernelPairDiagram f
  let δ := c.kernelPairDiagonalCone f
  let G := limitTailForget i₀
  have hZclosed {a b : Iᵒᵖ} (φ : a ⟶ b) : IsClosedImmersion B S contains (Z.map φ) :=
    isClosedImmersion_kernelPairDiagram_map (fun a ↦ algebraicStage a.unop) c f φ
      (affine (leOfHom φ.unop))
  have hZalg (a : Iᵒᵖ) : IsAlgebraicSpace B S contains (Z.obj a) :=
    isAlgebraicSpace_pullback B S contains _ _ algebraic algebraic (algebraicStage a.unop)
  have hgFT : IsLocallyOfFiniteType B S contains (f ≫ c.π.app (op i₀)) := by
    refine isLocallyOfFiniteType_of_comp B S contains algebraic (algebraicStage i₀)
      algebraicBase _ (t.app (op i₀)) ?_
    rw [Category.assoc]
    exact (congrArg (fun η ↦ f ≫ η.app (op i₀)) commutes) ▸ finiteType
  have hdiag : IsLocallyOfFinitePresentation B S contains (𝟙 Y ≫ δ.π.app (op i₀)) := by
    rw [Category.id_comp]
    exact isLocallyOfFinitePresentation_pullbackDiagonal B S contains _ algebraic
      (algebraicStage i₀) hgFT
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 <| eventually_isIso_comp_limitπ B S contains
    (Z.obj (op i₀)) (hZalg (op i₀)) (G ⋙ Z) (fun j ↦ hZalg (op j.1))
      (limitTailToStage Z (le_refl i₀))
    (δ.whisker G)
    ((Functor.Initial.isLimitWhiskerEquiv G δ).symm (c.isLimitKernelPairDiagonalCone f isLimit))
    (δ.π.app (op i₀)) (whisker_limitTailForget_π_comp i₀ Z δ) Y algebraic (𝟙 Y) (IsIso.id Y)
    (fun j ↦ isQuasiCompactSpace_pullback B S contains _ _ algebraic
      (algebraicStage j.1) quasiCompact quasiCompact (quasiSeparated j.1))
    (fun j ↦ isLocallyOfFiniteType_of_isClosedImmersion B S contains _
      (hZclosed (homOfLE j.2).op))
    (fun x y h ↦ hZclosed (G.map (homOfLE h).op)) hdiag
  exact eventually_atTop.2 ⟨j₀.1, fun i hi ↦ (pullback.isIso_diagonal_iff (f ≫ c.π.app (op i))).1
    (Category.id_comp (pullback.diagonal (f ≫ c.π.app (op i))) ▸ hj₀ ⟨i, j₀.2.trans hi⟩ hi)⟩

end AlgebraicGeometry.Space

end

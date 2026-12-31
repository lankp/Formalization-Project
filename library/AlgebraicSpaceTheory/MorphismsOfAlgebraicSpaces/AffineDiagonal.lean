/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/AffineDiagonal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBase
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtaleChartSmallerBase
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfae
public import Preliminaries.Tags.StacksAttribute
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Affine morphisms and affine diagonals

Let `X ⟶ Y ⟶ T` be morphisms of algebraic spaces such that `X` is affine over `T`. If the diagonal
of `Y ⟶ T` is affine, for example if `Y` is separated over `T`, then `X ⟶ Y` is affine. In
particular a morphism from an affine scheme to a separated algebraic space is affine.

## References

* [Stacks Project, Tag 03BS](https://stacks.math.columbia.edu/tag/03BS)
* [Stacks Project, Tag 03I5](https://stacks.math.columbia.edu/tag/03I5)
* [Stacks Project, Tag 03WH](https://stacks.math.columbia.edu/tag/03WH)
* [Stacks Project, Tag 03WI](https://stacks.math.columbia.edu/tag/03WI)
* [Stacks Project, Tag 07U2](https://stacks.math.columbia.edu/tag/07U2)
* [Stacks Project, Tag 08GB](https://stacks.math.columbia.edu/tag/08GB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-! ### Affine diagonals -/

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `X ⟶ Y ⟶ T` be morphisms of presheaves on the big fppf site of `S`. If the composite
`X ⟶ T` is affine and the relative diagonal of `Y ⟶ T` is affine, then `X ⟶ Y` is affine. -/
@[stacks 08GB "part (1)"]
theorem isAffineHom_of_isAffineHom_comp_of_isAffineHom_diagonal
    {X Y T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) (g : Y ⟶ T)
    (hfg : IsAffineHom B S hS (f ≫ g))
    (hΔ : IsAffineHom B S hS (pullback.diagonal g)) :
    IsAffineHom B S hS f := by
  have hsnd : IsAffineHom B S hS (pullback.snd (f ≫ g) g) :=
    IsAffineHom.of_isPullback (IsPullback.of_hasPullback (f ≫ g) g) hfg
  have hgraph := IsAffineHom.of_isPullback (pullback_lift_diagonal_isPullback f g) hΔ
  have hcomp := isAffineHom_comp B S hS _ _ hgraph hsnd
  rwa [pullback.lift_snd] at hcomp

/-- Let `X ⟶ Y ⟶ T` be morphisms of presheaves on the big fppf site of `S`. If the composite
`X ⟶ T` is affine and `Y ⟶ T` is separated, then `X ⟶ Y` is affine. -/
@[stacks 08GB "part (2)"]
theorem isAffineHom_of_isAffineHom_comp_of_isSeparated
    {X Y T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) (g : Y ⟶ T)
    (hfg : IsAffineHom B S hS (f ≫ g)) (hg : IsSeparated B S hS g) :
    IsAffineHom B S hS f :=
  isAffineHom_of_isAffineHom_comp_of_isAffineHom_diagonal B S hS f g hfg
    (isAffineHom_of_isClosedImmersion B S hS _ hg)

/-! ### Affineness over an affine base -/

/-- The Yoneda image of the terminal object is terminal. -/
private noncomputable def yonedaTerminalIsTerminal (C : Type*) [Category C] [HasTerminal C] :
    IsTerminal (yoneda.obj (⊤_ C)) :=
  terminalIsTerminal.isTerminalObj yoneda _

/-- If the base scheme is affine, then the structure morphism of an affine object of the big fppf
site is affine. -/
theorem isAffineHom_yoneda_map_terminal_from
    (hT : IsAffine ((BigFppfOver.toScheme B S hS).obj (⊤_ (BigFppfOver B S hS))))
    (V : BigFppfOver B S hS) (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj V)) :
    IsAffineHom B S hS (yoneda.map (terminal.from V)) := by
  have _ : PreservesLimitsOfShape WalkingCospan (BigFppfOver.toScheme B S hS) := by
    apply comp_preservesLimitsOfShape
  intro Z g
  let z := terminal.from ((BigAffineFppf.inclusion B S hS).obj Z)
  have hg : g = yoneda.map z := (yonedaTerminalIsTerminal _).hom_ext _ _
  have hsq : IsPullback (pullback.fst (terminal.from V) z) (pullback.snd (terminal.from V) z)
      (terminal.from V) z := .of_hasPullback _ _
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj ((BigAffineFppf.inclusion B S hS).obj Z)) :=
    Z.property
  have : _root_.AlgebraicGeometry.IsAffineHom ((BigFppfOver.toScheme B S hS).map z) :=
    _root_.AlgebraicGeometry.isAffineHom_of_isAffine _
  have hP : IsAffine ((BigFppfOver.toScheme B S hS).obj (Limits.pullback (terminal.from V) z)) :=
    _root_.AlgebraicGeometry.IsAffine.of_isPullback (hsq.map (BigFppfOver.toScheme B S hS))
  refine ⟨⟨_, hP⟩, yoneda.map (pullback.fst (terminal.from V) z),
    pullback.snd (terminal.from V) z, ?_⟩
  rw [hg]
  exact hsq.map yoneda

/-! ### Descent of affineness along the lower-shriek extension -/

/-- Let `W ⟶ S'` be a morphism of the site. A morphism from a scheme over `W` to a presheaf over `W`
is affine if it is affine as a morphism of presheaves over `S'`. -/
theorem isAffineHom_of_isAffineHom_relocalizeChart
    (W S' : Scheme.{u}) (hW : B.Contains W) (hS' : B.Contains S')
    (h : B.obj hW ⟶ B.obj hS')
    {F : (BigFppfOver B W hW)ᵒᵖ ⥤ Type u} {U : BigFppfOver B W hW} (a : yoneda.obj U ⟶ F)
    (ha : IsAffineHom B S' hS' (relocalizeChart B W S' hW hS' h a)) :
    IsAffineHom B W hW a := by
  intro Z g
  obtain ⟨W', p', q', hpb⟩ :=
    ha ⟨(Over.map h).obj ((BigAffineFppf.inclusion B W hW).obj Z), Z.property⟩
      (relocalizeChart B W S' hW hS' h g)
  obtain ⟨p₀, rfl⟩ := yoneda.map_surjective p'
  have hbase : p₀ ≫ relocalizeOverHom B W S' hW hS' h U
      = q' ≫ relocalizeOverHom B W S' hW hS' h
        ((BigAffineFppf.inclusion B W hW).obj Z) := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_comp,
      ← relocalizeChart_comp_relocalizeToYoneda B W S' hW hS' h a,
      ← relocalizeChart_comp_relocalizeToYoneda B W S' hW hS' h g,
      ← Category.assoc, ← Category.assoc, hpb.w]
  have hτ : (q'.left ≫ ((BigAffineFppf.inclusion B W hW).obj Z).hom) ≫ h
      = ((BigAffineFppf.inclusion B S' hS').obj W').hom :=
    (Category.assoc _ _ _).trans (Over.w q')
  let V : BigFppfOver B W hW := Over.mk (q'.left ≫ ((BigAffineFppf.inclusion B W hW).obj Z).hom)
  let pV : V ⟶ U := Over.homMk p₀.left (congrArg Over.Hom.left hbase)
  let qV : V ⟶ (BigAffineFppf.inclusion B W hW).obj Z := Over.homMk q'.left rfl
  let ι := relocalizeBaseHom B W S' hW hS' h hτ
  have h1 : ι ≫ (Over.map h).map pV = p₀ := Over.OverMorphism.ext (Category.id_comp _)
  have h2 : ι ≫ (Over.map h).map qV = q' := Over.OverMorphism.ext (Category.id_comp _)
  have hpullS : IsPullback (yoneda.map ((Over.map h).map pV)) (yoneda.map ((Over.map h).map qV))
      (relocalizeChart B W S' hW hS' h a) (relocalizeChart B W S' hW hS' h g) := by
    refine hpb.of_iso (yoneda.mapIso (asIso ι)) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ?_ ?_ ?_ ?_
    all_goals simp [← yoneda.map_comp, h1, h2]
  exact ⟨⟨V, W'.property⟩, yoneda.map pV, qV,
    isPullback_of_isPullback_relocalizeChart B W S' hW hS' h hpullS⟩

/-! ### Morphisms from an affine scheme -/


/-- The terminal object of the site over `Spec ℤ` is an affine scheme. -/
private theorem isAffine_toScheme_terminal :
    IsAffine ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj
      (⊤_ (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal))) := by
  have : IsAffine ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj
    (Over.mk (𝟙 (B.obj B.contains_terminal)))) :=
    inferInstanceAs (IsAffine (⊤_ Scheme.{u}))
  exact .of_isIso ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map
    (terminalIsTerminal.uniqueUpToIso Over.mkIdTerminal).hom)

/-- A morphism from an affine scheme over `S` to a presheaf whose diagonal over `ℤ` is affine is
affine. -/
@[stacks 08GB "part (3)", ega "II 1.6.3"]
theorem isAffineHom_of_affine_source_of_isAffineHom_diag
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (X : BigAffineFppf B S hS)
    (f : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj X) ⟶ Y)
    (hΔ : IsAffineHom B (⊤_ Scheme.{u}) B.contains_terminal (diag (viewOverIntegers B S hS Y))) :
    IsAffineHom B S hS f := by
  let m : B.obj hS ⟶ B.obj B.contains_terminal := ⟨terminal.from S⟩
  let F := viewOverIntegers B S hS Y
  let VZ : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal :=
    (Over.map m).obj ((BigAffineFppf.inclusion B S hS).obj X)
  refine isAffineHom_of_isAffineHom_relocalizeChart B S
    (⊤_ Scheme.{u}) hS B.contains_terminal m f ?_
  refine isAffineHom_of_isAffineHom_comp_of_isAffineHom_diagonal B
    (⊤_ Scheme.{u}) B.contains_terminal
    (relocalizeChart B S (⊤_ Scheme.{u}) hS B.contains_terminal m f) (terminal.from F) ?_ ?_
  · have hstruct : relocalizeChart B S (⊤_ Scheme.{u}) hS B.contains_terminal m f ≫ terminal.from F
        = yoneda.map (terminal.from VZ)
          ≫ (terminalIsTerminal.uniqueUpToIso (yonedaTerminalIsTerminal _)).inv :=
      (terminalIsTerminal (C :=
        (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u)).hom_ext _ _
    rw [hstruct]
    exact isAffineHom_comp_iso _
      (isAffineHom_yoneda_map_terminal_from B (⊤_ Scheme.{u}) B.contains_terminal
      (isAffine_toScheme_terminal B) VZ X.property)
  · have hd : diag F = pullback.diagonal (terminal.from F) ≫ (prodIsoPullback F F).inv := by
      refine prod.hom_ext ?_ ?_ <;> simp
    rw [(Iso.comp_inv_eq _).1 hd.symm]
    exact isAffineHom_comp_iso _ hΔ

/-- A morphism from an affine scheme over `S` to an algebraic space that is separated over `ℤ` is
affine. -/
@[stacks 08GB "part (4)", ega "II 1.6.3"]
theorem isAffineHom_of_affine_source_of_isAbsolutelySeparated
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (X : BigAffineFppf B S hS)
    (f : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj X) ⟶ Y)
    (hsep : IsAbsolutelySeparated B S hS Y) :
    IsAffineHom B S hS f :=
  isAffineHom_of_affine_source_of_isAffineHom_diag B S hS X f
    (isAffineHom_of_isClosedImmersion B (⊤_ Scheme.{u}) B.contains_terminal _ hsep)

end AlgebraicGeometry.Space

end

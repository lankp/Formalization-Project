/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NagataCompactification/DenseAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseAffineOpen
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.AffineEtaleEnlargementOfOpen.Enlargement
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.ZariskiMainTheorem

/-!
# Compactifications of affine schemes over an algebraic space of finite type over `ℤ`

Let `Y` be a quasi-compact and quasi-separated algebraic space of finite type over `Spec ℤ`.

## Main results

* `AlgebraicGeometry.Space.isLocallyOfFiniteType_of_isFiniteType_viewOverIntegers`: `Y` is locally
  of finite type over `S`
* `AlgebraicGeometry.Space.hasCompactification_yoneda_of_isLocallyOfFiniteType`: an affine scheme
  locally of finite type over `Y` has a compactification over `Y`
* `AlgebraicGeometry.Space.exists_dense_affine_openImmersion_hasCompactification`: a Noetherian
  algebraic space locally of finite type over `Y` has a dense affine open subspace with a
  compactification over `Y`

## References

* [Stacks Project, Tag 0F4D](https://stacks.math.columbia.edu/tag/0F4D)
* [Stacks Project, Tag 06NH](https://stacks.math.columbia.edu/tag/06NH)
* [Stacks Project, Tag 082K](https://stacks.math.columbia.edu/tag/082K)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- An algebraic space over `S` that is of finite type over `Spec ℤ` is locally of finite type over
`S`. -/
theorem isLocallyOfFiniteType_of_isFiniteType_viewOverIntegers
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y)
    (h : IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal
      (terminal.from (viewOverIntegers B S hS Y)))
    (t : Y ⟶ yoneda.obj (Over.mk (𝟙 (B.obj hS)))) : IsLocallyOfFiniteType B S hS t := by
  let k : B.obj hS ⟶ B.obj B.contains_terminal := ⟨terminal.from S⟩
  rw [← isLocallyOfFiniteType_relocalize_iff B S hS (⊤_ Scheme.{u}) B.contains_terminal k t]
  refine isLocallyOfFiniteType_of_comp B _ B.contains_terminal
    (isAlgebraicSpace_viewOver B S _ hS B.contains_terminal k Y hY)
    (isAlgebraicSpace_viewOver B S _ hS B.contains_terminal k _ (isAlgebraicSpace_yoneda B S hS _))
    (isAlgebraicSpace_terminal B _ B.contains_terminal) _ (terminal.from _) ?_
  rw [terminal.hom_ext ((OverShriek.relocalizePresheafFunctor k).map t ≫ terminal.from _)
    (terminal.from (viewOverIntegers B S hS Y))]
  exact h.1

/-- Let `Y` be a quasi-compact and quasi-separated algebraic space of finite type over `Spec ℤ`, and
`v : V ⟶ Y` a morphism locally of finite type from an affine scheme.  Then `v` has a
compactification. -/
theorem hasCompactification_yoneda_of_isLocallyOfFiniteType
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y)
    (hYqc : IsQuasiCompactSpace B S hS Y) (hYqs : IsAbsolutelyQuasiSeparated B S hS Y)
    (hYft : IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal
      (terminal.from (viewOverIntegers B S hS Y)))
    (V : BigFppfOver B S hS) (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj V))
    (v : yoneda.obj V ⟶ Y) (hv : IsLocallyOfFiniteType B S hS v) :
    HasCompactification B S hS v := by
  refine hasCompactification_yoneda_of_isAffine hY hYqc hYqs V hV ?_ v
  let T : BigFppfOver B S hS := Over.mk (𝟙 (B.obj hS))
  have hT : IsTerminal (yoneda.obj T) :=
    (Over.mkIdTerminal (X := B.obj hS)).isTerminalObj yoneda _
  let s : V ⟶ T := Over.homMk V.hom (Category.comp_id _)
  refine (isLocallyOfFiniteType_yoneda_map_iff B S hS s).1 ?_
  rw [← hT.hom_ext (v ≫ hT.from Y) (yoneda.map s)]
  exact isLocallyOfFiniteType_comp' B S hS v (hT.from Y) hY (isAlgebraicSpace_yoneda B S hS T) hv
    (isLocallyOfFiniteType_of_isFiniteType_viewOverIntegers hY hYft (hT.from Y))

attribute [local instance] pointTopology in
/-- Let `Y` be a quasi-compact and quasi-separated algebraic space of finite type over `Spec ℤ`, and
`f : X ⟶ Y` locally of finite type with `X` Noetherian.  Then `X` has a dense open subspace that is
an affine scheme and has a compactification over `Y`. -/
theorem exists_dense_affine_openImmersion_hasCompactification
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hXN : IsNoetherian B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hYqc : IsQuasiCompactSpace B S hS Y) (hYqs : IsAbsolutelyQuasiSeparated B S hS Y)
    (hYft : IsFiniteType B (⊤_ Scheme.{u}) B.contains_terminal
      (terminal.from (viewOverIntegers B S hS Y)))
    (f : X ⟶ Y) (hf : IsLocallyOfFiniteType B S hS f) :
    ∃ (D : BigFppfOver B S hS) (u : yoneda.obj D ⟶ X),
      IsAffine ((BigFppfOver.toScheme B S hS).obj D) ∧ IsOpenImmersion B S hS u ∧
        DenseRange (pointsMap B S hS (yoneda.obj D) u) ∧ HasCompactification B S hS (u ≫ f) := by
  obtain ⟨D, u, hD, hu, hdense⟩ := exists_dense_affine_openImmersion_self B S hS X hX hXN
  exact ⟨D, u, hD, hu, hdense, hasCompactification_yoneda_of_isLocallyOfFiniteType hY hYqc hYqs
    hYft D hD (u ≫ f) (isLocallyOfFiniteType_comp' B S hS u f hX hY
      (isLocallyOfFiniteType_of_isImmersion B S hS u (isImmersion_of_isOpenImmersion B S hS hu))
      hf)⟩

end AlgebraicGeometry.Space

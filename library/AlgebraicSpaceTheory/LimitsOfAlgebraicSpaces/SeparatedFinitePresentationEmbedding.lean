/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/
SeparatedFinitePresentationEmbeddingOfCutoffBoundedSystem.lean
StacksFrontier/AlgebraicGeometry/Spaces/Limits/ProperLimitOfFinitePresentationEmbedding.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ClosedImmersionFinitePresentationLimit
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ClosedSubspaceSystemIndexBound
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeCartesian
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FiniteTypeClosedInFinitePresentation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedDescentOfCutoffBoundedSystem

/-!
# Separated morphisms of finite type and closed immersions into spaces of finite presentation

Let `f : X ⟶ Y` be a separated morphism of finite type of algebraic spaces with `Y` quasi-compact
and quasi-separated. Then `f` is a closed immersion followed by a separated morphism of finite
presentation.

## Main results

* `Space.exists_isClosedImmersion_isSeparated_isFinitePresentation_of_isFiniteType`: let `f : X ⟶ Y`
  be a separated morphism of finite type of algebraic spaces over `S`, with `Y` quasi-compact and
  quasi-separated. Then there are a separated morphism of finite presentation `f' : X' ⟶ Y` and a
  closed immersion `i : X ⟶ X'` with `i ≫ f' = f`.

## References

* [Stacks Project, Tag 0873](https://stacks.math.columbia.edu/tag/0873)
* [Stacks Project, Tag 0872](https://stacks.math.columbia.edu/tag/0872)
* [Stacks Project, Tag 0A0U](https://stacks.math.columbia.edu/tag/0A0U)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A directed system of closed subspaces of finite presentation of a quasi-compact and
quasi-separated algebraic space `Z`, with limit `X`, as a descent situation. -/
private def descentSituationOfClosedSubspaces (Z : AlgebraicSpaces B S hS)
    (hZqc : IsQuasiCompactSpace B S hS Z.1)
    (hZqs : IsAbsolutelyQuasiSeparated B S hS Z.1)
    {I : Type u}
    [Preorder I] [IsDirected I (· ≤ ·)] (i₀ : I) (T : I → ClosedSubspaces B S hS Z.1)
    (hT : ∀ ⦃i j : I⦄, i ≤ j → (T j).1 ≤ (T i).1)
    (hTci : ∀ ⦃i j : Iᵒᵖ⦄ (g : i ⟶ j), IsClosedImmersion B S hS
      ((closedSubspaceDiagram B S hS (fun i ↦ (T i).1) hT).map g))
    (hTfp : ∀ i, IsFinitePresentation B S hS (T i).1.ι)
    (c : Cone (closedSubspaceDiagram B S hS (fun i ↦ (T i).1) hT)) (hc : IsLimit c)
    (hX : IsAlgebraicSpace B S hS c.pt) : DescentSituation B S hS I where
  system := closedSubspaceDiagram B S hS (fun i ↦ (T i).1) hT
  algebraicSpace i := (T i).2.1
  transition_affine g := isAffineHom_of_isClosedImmersion B S hS _ (hTci g)
  quasiCompact i := isQuasiCompactSpace_of_isFinitePresentation B S hS (T i).1.ι Z.2 hZqc (hTfp i)
  quasiSeparated i := isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS
    (T i).2.1 hZqs (hTfp i).2.2
  limitCone := c
  isLimit := hc
  limitAlgebraicSpace := hX
  base := i₀

/-- Let `j : X ⟶ Z` be a closed immersion and `g : Z ⟶ Y` a morphism of finite presentation of
algebraic spaces over `S`, with `Y` quasi-compact and quasi-separated and `j ≫ g` separated. Then
`j ≫ g` factors as a closed immersion `X ⟶ X'` followed by a separated morphism of finite
presentation `X' ⟶ Y`. -/
theorem exists_isClosedImmersion_isSeparated_isFinitePresentation_of_comp
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hZsp : IsAlgebraicSpace B S hS Z)
    (j : X ⟶ Z) (g : Z ⟶ Y) (hj : IsClosedImmersion B S hS j)
    (hg : IsFinitePresentation B S hS g) (hsep : IsSeparated B S hS (j ≫ g))
    (hYqc : IsQuasiCompactSpace B S hS Y)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS Y) :
    ∃ (X' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (i : X ⟶ X') (f' : X' ⟶ Y),
      IsAlgebraicSpace B S hS X' ∧ IsClosedImmersion B S hS i ∧ IsSeparated B S hS f' ∧
        IsFinitePresentation B S hS f' ∧ i ≫ f' = j ≫ g := by
  have hZqc : IsQuasiCompactSpace B S hS Z :=
    isQuasiCompactSpace_of_isFinitePresentation B S hS g hY hYqc hg
  have hZqs : IsAbsolutelyQuasiSeparated B S hS Z :=
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hZsp hYqs hg.2.2
  obtain ⟨_, _, _, _, T₀, hT₀, hle₀, -, hTfp₀, -, ⟨hlim₀⟩⟩ :=
    exists_isLimit_closedSubspaces_of_isClosedImmersion B S hS ⟨Z, hZsp⟩
      hZqc hZqs hX j hj
  obtain ⟨I, _, _, ⟨i₀⟩, T, hT, hle, hI, hTci, hTfp, hfac, ⟨hlim⟩⟩ :=
    exists_mk_lt_cutoff_isLimit_closedSubspaces B S hS ⟨Z, hZsp⟩ j hj T₀ hT₀ hle₀ hTfp₀ hlim₀
  let c := (closedSubspaceCone B S hS (fun i ↦ (T i).1) hT (Subfunctor.range j) hle).extend
    (Subfunctor.toRange j)
  let D := descentSituationOfClosedSubspaces B S hS ⟨Z, hZsp⟩ hZqc hZqs i₀ T hT hTci
    (fun i ↦ (hTfp i).2) c hlim hX
  let t : D.system ⟶ (Functor.const Iᵒᵖ).obj Y :=
    { app := fun i ↦ (T i.unop).1.ι ≫ g
      naturality := fun a b φ ↦ by
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
        exact (Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ g) (Subfunctor.homOfLe_ι (hT (leOfHom φ.unop)))) }
  have ht : ∀ a, D.limitCone.π.app a ≫ t.app a = j ≫ g := fun a ↦ by
    change c.π.app a ≫ (T a.unop).1.ι ≫ g = j ≫ g
    rw [← Category.assoc, hfac a.unop]
  obtain ⟨a, -, ha⟩ := D.exists_isSeparated_system_app_of_isClosedImmersion B S hS
    hI hTci hY hYqs t (j ≫ g) ht hsep
  refine ⟨(T a).1.toFunctor, c.π.app (op a), (T a).1.ι ≫ g, (T a).2.1, ?_, ha a le_rfl,
    isFinitePresentation_comp B S hS (T a).2.1 hZsp hY _ g (hTfp a).2 hg, ?_⟩
  · exact isClosedImmersion_of_comp_mono B S hS _ (T a).1.ι (by rw [hfac a]; exact hj)
  · rw [← Category.assoc, hfac a]

/-- Let `f : X ⟶ Y` be a separated morphism of finite type of algebraic spaces over `S`, with `Y`
quasi-compact and quasi-separated. Then there are a separated morphism of finite presentation
`f' : X' ⟶ Y` and a closed immersion `i : X ⟶ X'` with `i ≫ f' = f`. -/
@[stacks 0873]
theorem exists_isClosedImmersion_isSeparated_isFinitePresentation_of_isFiniteType
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hft : IsFiniteType B S hS f)
    (hsep : IsSeparated B S hS f) (hYqc : IsQuasiCompactSpace B S hS Y)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS Y) :
    ∃ (X' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (i : X ⟶ X') (f' : X' ⟶ Y),
      IsAlgebraicSpace B S hS X' ∧ IsClosedImmersion B S hS i ∧ IsSeparated B S hS f' ∧
        IsFinitePresentation B S hS f' ∧ i ≫ f' = f := by
  have hXqc : IsQuasiCompactSpace B S hS X :=
    isQuasiCompactSpace_source_of_isQuasiCompact B S hS hY hYqc hft.2
  have hXqs : IsAbsolutelyQuasiSeparated B S hS X :=
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hX hYqs
      (isQuasiSeparated_of_isSeparated B S hS hsep)
  obtain ⟨Z, j, g, hZsp, hj, hg, rfl⟩ :=
    exists_isClosedImmersion_isFinitePresentation_of_isLocallyOfFiniteType B S hS hX hY f hft.1
      hXqc hXqs hYqc hYqs
  exact exists_isClosedImmersion_isSeparated_isFinitePresentation_of_comp B S hS hX hY hZsp j g hj
    hg hsep hYqc hYqs

end AlgebraicGeometry.Space

end

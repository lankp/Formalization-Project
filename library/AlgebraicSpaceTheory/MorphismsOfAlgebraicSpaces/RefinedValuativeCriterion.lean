/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/RefinedValuativeCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, statements and docstrings
revised.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RefinedValuativeCriterion.ChartPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RefinedValuativeCriterion.FlatChart
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RefinedValuativeCriterion.Lift
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DiagonalProperTFAE
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Valuative.ExtensionLifts

/-!
# A refined valuative criterion for universal closedness and separatedness

Let `f : X ⟶ Y` and `h : U ⟶ X` be morphisms of algebraic spaces over a scheme `S` contained in
a big fppf site `B`, with `f` and `h` quasi-compact and the image of `|U|` dense in `|X|`.
Consider the solid diagrams consisting of a valuation ring `A` with fraction field `K`, a
morphism `Spec K ⟶ U`, and a morphism `Spec A ⟶ Y` making the square with `U ⟶ X ⟶ Y` and
`Spec K ⟶ Spec A` commute. If every such diagram admits at most one dotted arrow
`Spec A ⟶ X`, and admits one after replacing `K` by an extension `K'` and `A` by a valuation
ring `A' ⊆ K'` dominating `A`, then `f` is universally closed; if `f` is moreover
quasi-separated, then `f` is separated.

Uniqueness is `Subsingleton` of the type of dotted arrows, and existence is a dominating
extension of the valuative square carrying a dotted arrow.

## Main results

* `AlgebraicGeometry.Space.universallyClosed_of_refinedValuativeCriterion`: under the refined
  valuative criterion, `f` is universally closed.
* `AlgebraicGeometry.Space.isSeparated_of_refinedValuativeCriterion`: if moreover `f` is
  quasi-separated, then `f` is separated.

## Implementation notes

The proof follows Tag 089G: the generic point of a valuative square is reached by a flat chart of
`X` (`RefinedValuativeCriterion.FlatChart`), its point is the closed point of a valuation ring
over `U` (`RefinedValuativeCriterion.ChartPoint`), and a lift for the composite valuation ring
gives one for the given square (`RefinedValuativeCriterion.Lift`).

## References

* [Stacks Project, Tag 089B](https://stacks.math.columbia.edu/tag/089B)
* [Stacks Project, Tag 089G](https://stacks.math.columbia.edu/tag/089G)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-! ### The criterion for the diagonal -/

section Diagonal

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {U X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {h : U ⟶ X} {f : X ⟶ Y}

/-- A valuative square for the diagonal of `f` gives one for `f`, with the same generic point. -/
private noncomputable abbrev ValuativeSquare.ofDiagonal
    (q : ValuativeSquare (pullback.diagonal f)) : ValuativeSquare f where
  R := q.R
  K := q.K
  ring_mem := q.ring_mem
  field_mem := q.field_mem
  base := q.base
  generic := q.generic
  special := q.special ≫ pullback.fst f f ≫ f
  comm := by
    simpa only [Category.assoc, pullback.diagonal_fst_assoc] using
      congrArg (· ≫ pullback.fst f f ≫ f) q.comm

/-- The uniqueness part of the refined criterion passes from `f` to its diagonal. -/
private theorem refinedValuativeUniqueness_diagonal
    (hunique : ∀ (q : ValuativeSquare f) (g : yoneda.obj (siteObject B S hS q.field_mem
      (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)) ⟶ U),
      g ≫ h = q.generic → Subsingleton q.Lift)
    (q : ValuativeSquare (pullback.diagonal f)) (g : yoneda.obj (siteObject B S hS q.field_mem
      (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)) ⟶ U)
    (hg : g ≫ h = q.generic) : Subsingleton q.Lift := by
  have hf (l : q.Lift) : l.map ≫ f = q.ofDiagonal.special := by
    simpa only [Category.assoc, pullback.diagonal_fst_assoc] using
      congrArg (· ≫ pullback.fst f f ≫ f) l.special_comm
  refine ⟨fun ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩ ↦ ?_⟩
  have hxy : (⟨x, hx, hf ⟨x, hx, hx'⟩⟩ : q.ofDiagonal.Lift) = ⟨y, hy, hf ⟨y, hy, hy'⟩⟩ :=
    (hunique q.ofDiagonal g hg).elim _ _
  obtain rfl : x = y := congrArg ValuativeSquare.Lift.map hxy
  rfl

/-- The existence part of the refined criterion passes from `f` to its diagonal, if `f` satisfies
the uniqueness part. -/
private theorem refinedValuativeExistence_diagonal
    (hunique : ∀ (q : ValuativeSquare f) (g : yoneda.obj (siteObject B S hS q.field_mem
      (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)) ⟶ U),
      g ≫ h = q.generic → Subsingleton q.Lift)
    (hexists : ∀ (q : ValuativeSquare f) (g : yoneda.obj (siteObject B S hS q.field_mem
      (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)) ⟶ U),
      g ≫ h = q.generic → ∃ e : q.DominatingExtension, Nonempty e.square.Lift)
    (q : ValuativeSquare (pullback.diagonal f)) (g : yoneda.obj (siteObject B S hS q.field_mem
      (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)) ⟶ U)
    (hg : g ≫ h = q.generic) : ∃ e : q.DominatingExtension, Nonempty e.square.Lift := by
  obtain ⟨e, ⟨l⟩⟩ := hexists q.ofDiagonal g hg
  have key (π : pullback f f ⟶ X) (hπ : pullback.diagonal f ≫ π = 𝟙 X)
      (hπf : π ≫ f = pullback.fst f f ≫ f) : l.map = yoneda.map e.specialOver ≫ q.special ≫ π := by
    have h₁ : yoneda.map q.fracHom ≫ q.special ≫ π = q.generic := by
      rw [← Category.assoc, ← q.comm', Category.assoc, hπ, Category.comp_id]
    have h₂ : (yoneda.map e.specialOver ≫ q.special ≫ π) ≫ f = e.square.special := by
      rw [Category.assoc, Category.assoc, hπf]
      exact e.special_comm.symm
    exact congrArg ValuativeSquare.Lift.map ((hunique e.square (yoneda.map e.genericOver ≫ g)
      ((Category.assoc _ _ _).trans ((congrArg _ hg).trans e.generic_comm.symm))).elim l
      ⟨_, (e.generic_comp (q.special ≫ π)).trans ((congrArg _ h₁).trans e.generic_comm.symm), h₂⟩)
  let q' : ValuativeSquare (pullback.diagonal f) :=
    { R := e.square.R, K := e.square.K, ring_mem := e.square.ring_mem
      field_mem := e.square.field_mem, base := e.square.base
      generic := yoneda.map e.genericOver ≫ q.generic
      special := yoneda.map e.specialOver ≫ q.special
      comm := by
        rw [Category.assoc, q.comm']
        exact (e.generic_comp q.special).symm }
  refine ⟨{ e with square := q', generic_comm := rfl, special_comm := rfl },
    ⟨l.map, l.generic_comm.trans e.generic_comm, pullback.hom_ext ?_ ?_⟩⟩
  · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id, Category.assoc]
    exact key _ (pullback.diagonal_fst f) rfl
  · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, Category.assoc]
    exact key _ (pullback.diagonal_snd f) pullback.condition.symm

end Diagonal

/-! ### The criterion -/

/-- The refined valuative criterion makes `f` universally closed when the quasi-compact map `h`
has dense image. -/
@[stacks 089G "universally closed conclusion"]
public theorem universallyClosed_of_refinedValuativeCriterion
    (B : AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {U X Y : (AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hU : AlgebraicGeometry.IsAlgebraicSpace B S hS U)
    (hX : AlgebraicGeometry.IsAlgebraicSpace B S hS X)
    (hY : AlgebraicGeometry.IsAlgebraicSpace B S hS Y)
    (h : U ⟶ X) (f : X ⟶ Y)
    (hf : AlgebraicGeometry.Space.IsQuasiCompact B S hS f)
    (hh : AlgebraicGeometry.Space.IsQuasiCompact B S hS h)
    (hdense : letI : TopologicalSpace (AlgebraicGeometry.Space.points B S hS X) :=
        pointTopology B S hS X
      DenseRange (pointsMap B S hS U h))
    (hunique : ∀ (q : ValuativeSquare f)
      (g : yoneda.obj (siteObject B S hS q.field_mem
        (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)) ⟶ U),
      g ≫ h = q.generic → Subsingleton q.Lift)
    (hexists : ∀ (q : ValuativeSquare f)
      (g : yoneda.obj (siteObject B S hS q.field_mem
        (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)) ⟶ U),
      g ≫ h = q.generic →
        ∃ e : q.DominatingExtension, Nonempty e.square.Lift) :
    UniversallyClosed B S hS f := by
  refine universallyClosed_of_isQuasiCompact_of_valuativeCriterion_existence hX hY f hf fun q₀ ↦ ?_
  obtain ⟨e₀, A₀, _, hA₀, b₀, a, r₀, hr₀, ha, hq⟩ := exists_dominatingExtension_flat_chart hY q₀
  obtain ⟨P₀, K₀, _, _, hP₀, hK₀, bP, bK, p, hp, c, ev, hev, k₀, _, hc, hsurj, hcf, hgen, hring⟩ :=
    exists_flat_chart_of_valuativeSquare hX hY ha e₀.square hq
  obtain ⟨y, hy⟩ := exists_lift_schemeTheoreticImage_of_denseRange hU hX hh hdense
    (yoneda.map (siteObjectSpecMap (hA' := hK₀) ev hev) ≫ c)
  obtain ⟨V, L, _, _, _, _, _, _, hL, bL, s, hs, g, φ, hg, hφ⟩ :=
    exists_valuationRing_of_flat_chart_point hU hX hh hc hsurj hev hy
  obtain ⟨e, he⟩ := exists_dominatingExtension_lift_of_chart hunique hexists hcf e₀.square hq hgen
    hring s hs g hg φ hφ
  exact ⟨e₀.trans e, he⟩

/-- With quasi-separatedness, the same refined valuative criterion makes `f` separated. -/
@[stacks 089G "separated conclusion"]
public theorem isSeparated_of_refinedValuativeCriterion
    (B : AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {U X Y : (AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hU : AlgebraicGeometry.IsAlgebraicSpace B S hS U)
    (hX : AlgebraicGeometry.IsAlgebraicSpace B S hS X)
    (hY : AlgebraicGeometry.IsAlgebraicSpace B S hS Y)
    (h : U ⟶ X) (f : X ⟶ Y)
    (hh : AlgebraicGeometry.Space.IsQuasiCompact B S hS h)
    (hqs : AlgebraicGeometry.Space.IsQuasiSeparated B S hS f)
    (hdense : letI : TopologicalSpace (AlgebraicGeometry.Space.points B S hS X) :=
        pointTopology B S hS X
      DenseRange (pointsMap B S hS U h))
    (hunique : ∀ (q : ValuativeSquare f)
      (g : yoneda.obj (siteObject B S hS q.field_mem
        (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)) ⟶ U),
      g ≫ h = q.generic → Subsingleton q.Lift)
    (hexists : ∀ (q : ValuativeSquare f)
      (g : yoneda.obj (siteObject B S hS q.field_mem
        (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)) ⟶ U),
      g ≫ h = q.generic →
        ∃ e : q.DominatingExtension, Nonempty e.square.Lift) :
    AlgebraicGeometry.Space.IsSeparated B S hS f := by
  have hdiag : UniversallyClosed B S hS (pullback.diagonal f) :=
    universallyClosed_of_refinedValuativeCriterion B S hS hU hX
      (isAlgebraicSpace_pullback B S hS f f hX hX hY) h (pullback.diagonal f) hqs hh hdense
      (refinedValuativeUniqueness_diagonal hunique)
      (refinedValuativeExistence_diagonal hunique hexists)
  exact ((isSeparated_tfae_diagonal B S hS f hX hY).out 2 1).mp hdiag

end AlgebraicGeometry.Space

end

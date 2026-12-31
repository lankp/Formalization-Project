/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeDescentSituationIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentPerfectInduction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentHomDescentIso
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentHomDescentTriangle
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectArrowIso

/-!
# Relative descent situations with isomorphic fixed stages

Consider a relative descent situation (`AlgebraicGeometry.RelativeDescentSituation`, [Stacks, Tag
0DI6]): `S = lim Sᵢ`, a morphism `X₀ ⟶ S₀` that is flat of finite presentation, and its base changes
`Xᵢ` and `X`.  Replacing `X₀` by a scheme `Y` isomorphic to it over `S₀` changes neither the descent
of derived morphisms, `colim Hom(K_i, L_i) ≅ Hom(K, L)`, nor the descent of relatively perfect
objects of `D(𝒪_X)` to a stage ([Stacks, Tags 0DI7, 0DI8]).  In particular the restriction to an
open does not depend on whether it is taken in one step or two.

## Main definitions

* `AlgebraicGeometry.RelativeDescentSituation.withX₀`: the situation with `X₀` replaced by `Y`.
* `AlgebraicGeometry.RelativeDescentSituation.withX₀StageIso`,
  `AlgebraicGeometry.RelativeDescentSituation.withX₀LimitIso`: the isomorphisms of the stages and of
  the limits that an isomorphism `Y ≅ X₀` over `S₀` induces.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isPerfectRelativeTo_iso_over_iff`: relative perfectness is invariant
  under an isomorphism of the source over the base.
* `AlgebraicGeometry.RelativeDescentSituation.homDescent_withX₀_iff`,
  `AlgebraicGeometry.RelativeDescentSituation.perfectEssentiallySurjectiveCanonical_withX₀_iff`: the
  two descent statements for `Y` and for `X₀` are equivalent.
* `perfectEssentiallySurjectiveCanonical_restrict_top_iff` in
  `AlgebraicGeometry.RelativeDescentSituation`: the restriction to the whole of `X₀`.
* `AlgebraicGeometry.RelativeDescentSituation.restrictHomDescent_restrict_iff`,
  `AlgebraicGeometry.RelativeDescentSituation.restrictPerfectEssentiallySurjective_restrict_iff`:
  the restriction of a restriction.

## References

* [Stacks Project, Tag 0DI6](https://stacks.math.columbia.edu/tag/0DI6)
* [Stacks Project, Tag 0DI7](https://stacks.math.columbia.edu/tag/0DI7)
* [Stacks Project, Tag 0DI8](https://stacks.math.columbia.edu/tag/0DI8)
* [Stacks Project, Tag 0DI0](https://stacks.math.columbia.edu/tag/0DI0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry StrictlyPerfect
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- **Relative perfectness, [Stacks, Tag 0DI0], is invariant under an isomorphism of the source over
the base.** -/
theorem isPerfectRelativeTo_iso_over_iff {X X' S : Scheme.{u}} (f : X ⟶ S) (f' : X' ⟶ S)
    [Flat f] [LocallyOfFinitePresentation f] [Flat f'] [LocallyOfFinitePresentation f']
    [CompactSpace X'.carrier] (ρ : X' ≅ X) (hρ : ρ.hom ≫ f = f')
    (E : DerivedCategory (OXMod.{u, u} X.toRingedSpace)) :
    f'.IsPerfectRelativeTo (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _)
        ((derivedPullback ρ.hom.toLRSHom.toShHom).obj E) ↔
      f.IsPerfectRelativeTo
        (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _) E :=
  isPerfectRelativeTo_arrowIso_iff f' f
    (Arrow.isoMk (Scheme.forgetToRingedSpace.mapIso ρ) (Iso.refl _) (by
      simp only [Arrow.mk_hom, Functor.mapIso_hom, Iso.refl_hom, Category.comp_id]
      rw [← Scheme.forgetToRingedSpace.map_comp, hρ])) E

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme

variable {X X' S T T' : Scheme.{u}} (f : X ⟶ S) (f' : X' ⟶ S) (a : X' ≅ X) (ha : a.hom ≫ f = f')

/-- An isomorphism `X' ≅ X` over `S` induces an isomorphism `X' ×_S T ≅ X ×_S T` over `T`. -/
def pullbackLeftIso (g : T ⟶ S) : pullback f' g ≅ pullback f g where
  hom := pullback.lift (pullback.fst f' g ≫ a.hom) (pullback.snd f' g)
    (by rw [Category.assoc, ha, pullback.condition])
  inv := pullback.lift (pullback.fst f g ≫ a.inv) (pullback.snd f g)
    (by rw [Category.assoc, ← ha, Iso.inv_hom_id_assoc, pullback.condition])
  hom_inv_id := by
    apply pullback.hom_ext <;>
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd,
        Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext <;>
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd,
        Iso.inv_hom_id, Category.comp_id, Category.id_comp]

/-- The isomorphism `X' ×_S T ≅ X ×_S T` lies over `a : X' ≅ X`. -/
@[reassoc]
theorem pullbackLeftIso_hom_fst (g : T ⟶ S) :
    (pullbackLeftIso f f' a ha g).hom ≫ pullback.fst f g = pullback.fst f' g ≫ a.hom :=
  pullback.lift_fst _ _ _

/-- The isomorphism `X' ×_S T ≅ X ×_S T` is one over `T`. -/
@[reassoc]
theorem pullbackLeftIso_hom_snd (g : T ⟶ S) :
    (pullbackLeftIso f f' a ha g).hom ≫ pullback.snd f g = pullback.snd f' g :=
  pullback.lift_snd _ _ _

/-- The isomorphism `X' ×_S T ≅ X ×_S T` is natural in `T`. -/
theorem lift_comp_pullbackLeftIso (g : T ⟶ S) (g' : T' ⟶ S) (m : T' ⟶ T)
    (w' : pullback.fst f' g' ≫ f' = (pullback.snd f' g' ≫ m) ≫ g)
    (w : pullback.fst f g' ≫ f = (pullback.snd f g' ≫ m) ≫ g) :
    pullback.lift (pullback.fst f' g') (pullback.snd f' g' ≫ m) w' ≫
        (pullbackLeftIso f f' a ha g).hom =
      (pullbackLeftIso f f' a ha g').hom ≫
        pullback.lift (pullback.fst f g') (pullback.snd f g' ≫ m) w := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pullbackLeftIso_hom_fst, pullback.lift_fst,
      pullback.lift_fst_assoc]
  · simp only [Category.assoc, pullbackLeftIso_hom_snd, pullbackLeftIso_hom_snd_assoc,
      pullback.lift_snd]

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.RelativeDescentSituation

variable {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)] (D : RelativeDescentSituation.{u, u} I)

/-! ### Replacing the fixed stage by an isomorphic scheme -/

/-- **The relative descent situation with `X₀` replaced by `Y`**, a scheme flat and of finite
presentation over `S₀`. -/
abbrev withX₀ (Y : Over (D.descent.system.obj (op D.descent.base))) (hflat : Flat Y.hom)
    (hfp : FinitePresentation Y.hom) : RelativeDescentSituation.{u, u} I :=
  ⟨D.descent, Y, hflat, hfp⟩

variable (Y : Over (D.descent.system.obj (op D.descent.base))) (hflat : Flat Y.hom)
  (hfp : FinitePresentation Y.hom) (α : Y ≅ D.X₀)

/-- The isomorphism `Y ×_{S₀} Sᵢ ≅ X₀ ×_{S₀} Sᵢ` of the stages induced by `α : Y ≅ X₀`. -/
def withX₀StageIso (i : D.LaterIndex) : (D.withX₀ Y hflat hfp).schemeAt i ≅ D.schemeAt i :=
  Scheme.pullbackLeftIso D.X₀.hom Y.hom ((Over.forget _).mapIso α) (Over.w α.hom) (D.baseMap i)

/-- The isomorphism `Y ×_{S₀} S ≅ X₀ ×_{S₀} S` of the limits induced by `α : Y ≅ X₀`. -/
def withX₀LimitIso : (D.withX₀ Y hflat hfp).limitScheme ≅ D.limitScheme :=
  Scheme.pullbackLeftIso D.X₀.hom Y.hom ((Over.forget _).mapIso α) (Over.w α.hom)
    (D.descent.limitCone.π.app (op D.descent.base))

/-- The isomorphism of the stages lies over `α : Y ≅ X₀`. -/
theorem withX₀StageIso_hom_comp_toFixedStage (i : D.LaterIndex) :
    (D.withX₀StageIso Y hflat hfp α i).hom ≫ D.toFixedStage i =
      (D.withX₀ Y hflat hfp).toFixedStage i ≫ α.hom.left :=
  Scheme.pullbackLeftIso_hom_fst _ _ _ _ _

/-- The isomorphism of the stages is one over `Sᵢ`. -/
theorem withX₀StageIso_hom_comp_structureMapAt (i : D.LaterIndex) :
    (D.withX₀StageIso Y hflat hfp α i).hom ≫ D.structureMapAt i =
      (D.withX₀ Y hflat hfp).structureMapAt i :=
  Scheme.pullbackLeftIso_hom_snd _ _ _ _ _

/-- The isomorphism of the limits lies over `α : Y ≅ X₀`. -/
theorem withX₀LimitIso_hom_comp_limitToFixedStage :
    (D.withX₀LimitIso Y hflat hfp α).hom ≫ D.limitToFixedStage =
      (D.withX₀ Y hflat hfp).limitToFixedStage ≫ α.hom.left :=
  Scheme.pullbackLeftIso_hom_fst _ _ _ _ _

/-- The isomorphism of the limits is one over `S`. -/
theorem withX₀LimitIso_hom_comp_structureMapLimit :
    (D.withX₀LimitIso Y hflat hfp α).hom ≫ D.structureMapLimit =
      (D.withX₀ Y hflat hfp).structureMapLimit :=
  Scheme.pullbackLeftIso_hom_snd _ _ _ _ _

/-- The isomorphisms of the stages commute with the transition morphisms. -/
theorem transition_comp_withX₀StageIso {i j : D.LaterIndex} (h : i.1 ≤ j.1) :
    (D.withX₀ Y hflat hfp).transition h ≫ (D.withX₀StageIso Y hflat hfp α i).hom =
      (D.withX₀StageIso Y hflat hfp α j).hom ≫ D.transition h :=
  Scheme.lift_comp_pullbackLeftIso _ _ _ _ _ _ _ _ _

/-- The isomorphisms of the stages and of the limits commute with the projections from the limit to
the stages. -/
theorem projection_comp_withX₀StageIso (i : D.LaterIndex) :
    (D.withX₀ Y hflat hfp).projection i ≫ (D.withX₀StageIso Y hflat hfp α i).hom =
      (D.withX₀LimitIso Y hflat hfp α).hom ≫ D.projection i :=
  Scheme.lift_comp_pullbackLeftIso _ _ _ _ _ _ _ _ _

variable (K L : DerivedCategory (SheafOfModules.{u} (structureSheafRing D.X₀.left.toRingedSpace)))

/-- The map that `α : Y ≅ X₀` induces from the morphisms `Kᵢ ⟶ Lᵢ` in the derived category of a
stage of `D` to those for `Y` and the derived pullbacks of `K` and `L` to `Y`. -/
def withX₀HomStage (i : D.LaterIndex)
    (φ : (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).obj K ⟶
      (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).obj L) :
    (derivedPullback ((D.withX₀ Y hflat hfp).toFixedStage i).toLRSHom.toShHom).obj
        ((derivedPullback α.hom.left.toLRSHom.toShHom).obj K) ⟶
      (derivedPullback ((D.withX₀ Y hflat hfp).toFixedStage i).toLRSHom.toShHom).obj
        ((derivedPullback α.hom.left.toLRSHom.toShHom).obj L) :=
  DCAG.DerivedPullback.schemeFactorSquareHom (D.withX₀StageIso Y hflat hfp α i).hom
    (D.toFixedStage i) ((D.withX₀ Y hflat hfp).toFixedStage i) α.hom.left
    (D.withX₀StageIso_hom_comp_toFixedStage Y hflat hfp α i) K L φ

/-- The map that `α : Y ≅ X₀` induces from the morphisms in the derived category of the limit of `D`
to those for `Y` and the derived pullbacks of `K` and `L` to `Y`. -/
def withX₀HomLimit
    (φ : (derivedPullback D.limitToFixedStage.toLRSHom.toShHom).obj K ⟶
      (derivedPullback D.limitToFixedStage.toLRSHom.toShHom).obj L) :
    (derivedPullback (D.withX₀ Y hflat hfp).limitToFixedStage.toLRSHom.toShHom).obj
        ((derivedPullback α.hom.left.toLRSHom.toShHom).obj K) ⟶
      (derivedPullback (D.withX₀ Y hflat hfp).limitToFixedStage.toLRSHom.toShHom).obj
        ((derivedPullback α.hom.left.toLRSHom.toShHom).obj L) :=
  DCAG.DerivedPullback.schemeFactorSquareHom (D.withX₀LimitIso Y hflat hfp α).hom
    D.limitToFixedStage (D.withX₀ Y hflat hfp).limitToFixedStage α.hom.left
    (D.withX₀LimitIso_hom_comp_limitToFixedStage Y hflat hfp α) K L φ

/-- The map of derived morphism sets at a stage induced by `α : Y ≅ X₀` is bijective. -/
theorem bijective_withX₀HomStage (i : D.LaterIndex) :
    Function.Bijective (D.withX₀HomStage Y hflat hfp α K L i) :=
  DCAG.DerivedPullback.bijective_schemeFactorSquareHom _ _ _ _
    (D.withX₀StageIso_hom_comp_toFixedStage Y hflat hfp α i) (D.withX₀StageIso Y hflat hfp α i).inv
    (D.withX₀StageIso Y hflat hfp α i).hom_inv_id (D.withX₀StageIso Y hflat hfp α i).inv_hom_id K L

/-- The map of derived morphism sets at the limit induced by `α : Y ≅ X₀` is bijective. -/
theorem bijective_withX₀HomLimit :
    Function.Bijective (D.withX₀HomLimit Y hflat hfp α K L) :=
  DCAG.DerivedPullback.bijective_schemeFactorSquareHom _ _ _ _
    (D.withX₀LimitIso_hom_comp_limitToFixedStage Y hflat hfp α) (D.withX₀LimitIso Y hflat hfp α).inv
    (D.withX₀LimitIso Y hflat hfp α).hom_inv_id (D.withX₀LimitIso Y hflat hfp α).inv_hom_id K L

/-- The bijections induced by `α : Y ≅ X₀` commute with the transition maps. -/
theorem homTransition_withX₀HomStage {i j : D.LaterIndex} (h : i.1 ≤ j.1)
    (φ : (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).obj K ⟶
      (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).obj L) :
    (D.withX₀ Y hflat hfp).homTransition _ _ h (D.withX₀HomStage Y hflat hfp α K L i φ) =
      D.withX₀HomStage Y hflat hfp α K L j (D.homTransition K L h φ) :=
  DCAG.DerivedPullback.schemeFactorHom_schemeFactorSquareHom _ _ _ _
    ((D.withX₀ Y hflat hfp).transition h) (D.transition h) _ _ _ _
    (D.withX₀StageIso_hom_comp_toFixedStage Y hflat hfp α j)
    ((D.withX₀ Y hflat hfp).transition_comp_toFixedStage h) (D.transition_comp_toFixedStage h)
    (D.transition_comp_withX₀StageIso Y hflat hfp α h) K L φ

/-- The bijections induced by `α : Y ≅ X₀` commute with the maps from the stages to the limit. -/
theorem homComparison_withX₀HomStage (i : D.LaterIndex)
    (φ : (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).obj K ⟶
      (derivedPullback (D.toFixedStage i).toLRSHom.toShHom).obj L) :
    (D.withX₀ Y hflat hfp).homComparison _ _ i (D.withX₀HomStage Y hflat hfp α K L i φ) =
      D.withX₀HomLimit Y hflat hfp α K L (D.homComparison K L i φ) :=
  DCAG.DerivedPullback.schemeFactorHom_schemeFactorSquareHom _ _ _ _
    ((D.withX₀ Y hflat hfp).projection i) (D.projection i) _ _ _ _
    (D.withX₀LimitIso_hom_comp_limitToFixedStage Y hflat hfp α)
    ((D.withX₀ Y hflat hfp).projection_comp_toFixedStage i) (D.projection_comp_toFixedStage i)
    (D.projection_comp_withX₀StageIso Y hflat hfp α i) K L φ

/-- **Descent of derived morphisms (`HomDescent`: `colim Hom(K_i, L_i) ⟶ Hom(K, L)` is bijective) is
invariant under an isomorphism `α : Y ≅ X₀` of the fixed stage**: it holds for the derived pullbacks
of `K` and `L` to `Y` if and only if it holds for `K` and `L`. -/
theorem homDescent_withX₀_iff :
    (D.withX₀ Y hflat hfp).HomDescent ((derivedPullback α.hom.left.toLRSHom.toShHom).obj K)
        ((derivedPullback α.hom.left.toLRSHom.toShHom).obj L) ↔ D.HomDescent K L :=
  (descent_iff_of_bijective (fun i j : D.LaterIndex ↦ i.1 ≤ j.1)
    (fun h ↦ D.homTransition K L h) (D.homComparison K L)
    (fun h ↦ (D.withX₀ Y hflat hfp).homTransition _ _ h)
    ((D.withX₀ Y hflat hfp).homComparison _ _)
    (D.withX₀HomStage Y hflat hfp α K L) (D.withX₀HomLimit Y hflat hfp α K L)
    (D.bijective_withX₀HomStage Y hflat hfp α K L) (D.bijective_withX₀HomLimit Y hflat hfp α K L)
    (D.homTransition_withX₀HomStage Y hflat hfp α K L)
    (D.homComparison_withX₀HomStage Y hflat hfp α K L)).symm

/-! ### Quasi-compactness of the stages and of the limit -/

/-- Every stage `Xᵢ` of a relative descent situation is quasi-compact. -/
theorem compactSpace_schemeAt (i : D.LaterIndex) : CompactSpace (D.schemeAt i) := by
  have : QuasiCompact D.X₀.hom := D.finitePresentation.quasiCompact
  have : CompactSpace (D.descent.system.obj (op i.1)) := D.descent.quasiCompact i.1
  exact QuasiCompact.compactSpace_of_compactSpace (D.structureMapAt i)

/-- The limit `X` of a relative descent situation is quasi-compact. -/
theorem compactSpace_limitScheme : CompactSpace D.limitScheme := by
  have : Nonempty I := ⟨D.descent.base⟩
  have : IsFiltered I := isFiltered_of_directed_le_nonempty I
  have : ∀ {i j : Iᵒᵖ} (f : i ⟶ j), IsAffineHom (D.descent.system.map f) :=
    fun f ↦ D.descent.transition_affine f
  have : ∀ i : Iᵒᵖ, CompactSpace (D.descent.system.obj i) :=
    fun i ↦ D.descent.quasiCompact i.unop
  have : CompactSpace D.descent.limitCone.pt :=
    Scheme.compactSpace_of_isLimit D.descent.system D.descent.limitCone D.descent.isLimit
  have : QuasiCompact D.X₀.hom := D.finitePresentation.quasiCompact
  exact QuasiCompact.compactSpace_of_compactSpace D.structureMapLimit

/-! ### Descent of relatively perfect objects -/

/-- For `α : Y ≅ X₀` over `S₀`, if relatively perfect objects descend for `X₀`, then they do for
`Y`. -/
private theorem perfectEssentiallySurjectiveCanonical_withX₀ (α : Y ≅ D.X₀)
    (hD : D.PerfectEssentiallySurjectiveCanonical) :
    (D.withX₀ Y hflat hfp).PerfectEssentiallySurjectiveCanonical := by
  have := D.flat
  have := D.finitePresentation.locallyOfFinitePresentation
  have := hfp.locallyOfFinitePresentation
  have := D.compactSpace_limitScheme
  intro E' hE'
  let ρ := D.withX₀LimitIso Y hflat hfp α
  have hE : D.structureMapLimit.IsPerfectRelativeTo D.canonicalLimitCertificates
      ((derivedPullback ρ.inv.toLRSHom.toShHom).obj E') :=
    (Scheme.Hom.isPerfectRelativeTo_iso_over_iff (D.withX₀ Y hflat hfp).structureMapLimit
      D.structureMapLimit ρ.symm (by
        rw [Iso.symm_hom, Iso.inv_comp_eq,
          D.withX₀LimitIso_hom_comp_structureMapLimit Y hflat hfp α]) E').2 hE'
  obtain ⟨i, Ei, hEi, ⟨e⟩⟩ := hD _ hE
  have := (D.withX₀ Y hflat hfp).compactSpace_schemeAt i
  let ρi := D.withX₀StageIso Y hflat hfp α i
  refine ⟨i, (derivedPullback ρi.hom.toLRSHom.toShHom).obj Ei,
    (Scheme.Hom.isPerfectRelativeTo_iso_over_iff (D.structureMapAt i)
      ((D.withX₀ Y hflat hfp).structureMapAt i) ρi
      (D.withX₀StageIso_hom_comp_structureMapAt Y hflat hfp α i) Ei).2 hEi, ⟨?_⟩⟩
  exact (DCAG.DerivedPullback.schemeFactorSquareIso ρ.hom (D.projection i)
      ((D.withX₀ Y hflat hfp).projection i) ρi.hom
      (D.projection_comp_withX₀StageIso Y hflat hfp α i).symm).app Ei ≪≫
    (derivedPullback ρ.hom.toLRSHom.toShHom).mapIso e ≪≫
    (DCAG.Cohomology.TorAmplitude.derivedPullbackHomCompInvIso
      (Scheme.forgetToRingedSpace.mapIso ρ.symm)).app E'

/-- **Descent of relatively perfect objects (`PerfectEssentiallySurjectiveCanonical`: each
`S`-perfect object comes from a stage) is invariant under an isomorphism `α : Y ≅ X₀` of the fixed
stage.** -/
theorem perfectEssentiallySurjectiveCanonical_withX₀_iff (α : Y ≅ D.X₀) :
    (D.withX₀ Y hflat hfp).PerfectEssentiallySurjectiveCanonical ↔
      D.PerfectEssentiallySurjectiveCanonical :=
  ⟨fun h ↦ (D.withX₀ Y hflat hfp).perfectEssentiallySurjectiveCanonical_withX₀ D.X₀ D.flat
      D.finitePresentation α.symm h,
    D.perfectEssentiallySurjectiveCanonical_withX₀ Y hflat hfp α⟩

/-! ### Restrictions to the whole space and restrictions of restrictions -/

/-- The fixed stage of the restriction to the whole of `X₀` is isomorphic to `X₀` over `S₀`. -/
def restrictTopOverIso (hT : IsCompact ((⊤ : D.X₀.left.Opens) : Set D.X₀.left)) :
    (D.restrict ⊤ hT).X₀ ≅ D.X₀ :=
  Over.isoMk D.X₀.left.topIso (by simp [restrict])

/-- **Descent of relatively perfect objects for the restriction to the whole of `X₀` is that for the
situation itself.** -/
theorem perfectEssentiallySurjectiveCanonical_restrict_top_iff
    (hT : IsCompact ((⊤ : D.X₀.left.Opens) : Set D.X₀.left)) :
    D.RestrictPerfectEssentiallySurjective ⊤ hT ↔ D.PerfectEssentiallySurjectiveCanonical :=
  D.perfectEssentiallySurjectiveCanonical_withX₀_iff (D.restrict ⊤ hT).X₀ (D.restrict ⊤ hT).flat
    (D.restrict ⊤ hT).finitePresentation (D.restrictTopOverIso hT)

section Nested

variable {U₀ W₀ : D.X₀.left.Opens} (hU₀ : IsCompact (U₀ : Set D.X₀.left))
  (hW₀ : IsCompact (W₀ : Set D.X₀.left))
  (hA : IsCompact ((W₀.ι ⁻¹ᵁ U₀ : (W₀ : Scheme.{u}).Opens) : Set W₀.toScheme))

/-- For quasi-compact opens `U₀ ≤ W₀` of `X₀`, the restriction to `W₀`, restricted to the preimage
of `U₀`, and the restriction to `U₀` have fixed stages that are isomorphic over `S₀`. -/
def restrictRestrictOverIso (hUW : U₀ ≤ W₀) :
    ((D.restrict W₀ hW₀).restrict (W₀.ι ⁻¹ᵁ U₀) hA).X₀ ≅ (D.restrict U₀ hU₀).X₀ :=
  Over.isoMk (Scheme.Opens.isoOfLE hUW) (by
    simp only [restrict, Over.mk_left, Over.mk_hom]
    rw [← Category.assoc, Scheme.Opens.isoOfLE_hom_ι hUW, Category.assoc])

/-- **Descent of derived morphisms for a restriction of a restriction.**  For quasi-compact opens
`U₀ ≤ W₀` of `X₀`, it holds for the restriction to `W₀`, restricted to the preimage of `U₀`, if and
only if it holds for the restriction to `U₀`. -/
theorem restrictHomDescent_restrict_iff (hUW : U₀ ≤ W₀) :
    (D.restrict W₀ hW₀).RestrictHomDescent ((derivedPullback W₀.ι.toLRSHom.toShHom).obj K)
        ((derivedPullback W₀.ι.toLRSHom.toShHom).obj L) (W₀.ι ⁻¹ᵁ U₀) hA ↔
      D.RestrictHomDescent K L U₀ hU₀ := by
  let e : ∀ M : DerivedCategory (SheafOfModules.{u} (structureSheafRing D.X₀.left.toRingedSpace)),
      (derivedPullback (Scheme.Opens.isoOfLE hUW).hom.toLRSHom.toShHom).obj
          ((derivedPullback U₀.ι.toLRSHom.toShHom).obj M) ≅
        (derivedPullback (W₀.ι ⁻¹ᵁ U₀).ι.toLRSHom.toShHom).obj
          ((derivedPullback W₀.ι.toLRSHom.toShHom).obj M) := fun M ↦
    (DCAG.DerivedPullback.schemeFactorIso (Scheme.Opens.isoOfLE hUW).hom U₀.ι
        ((W₀.ι ⁻¹ᵁ U₀).ι ≫ W₀.ι) (Scheme.Opens.isoOfLE_hom_ι hUW)).app M ≪≫
      (DCAG.DerivedPullback.schemeFactorIso (W₀.ι ⁻¹ᵁ U₀).ι W₀.ι
        ((W₀.ι ⁻¹ᵁ U₀).ι ≫ W₀.ι) rfl).symm.app M
  let R := ((D.restrict W₀ hW₀).restrict (W₀.ι ⁻¹ᵁ U₀) hA)
  have key := (D.restrict U₀ hU₀).homDescent_withX₀_iff R.X₀ R.flat R.finitePresentation
    (D.restrictRestrictOverIso hU₀ hW₀ hA hUW)
    ((derivedPullback U₀.ι.toLRSHom.toShHom).obj K)
    ((derivedPullback U₀.ι.toLRSHom.toShHom).obj L)
  have step : ∀ {K₁ K₂ L₁ L₂ : DerivedCategory
      (SheafOfModules.{u} (structureSheafRing R.X₀.left.toRingedSpace))},
      (K₁ ≅ K₂) → (L₁ ≅ L₂) → R.HomDescent K₁ L₁ → R.HomDescent K₂ L₂ :=
    fun eK eL h ↦ R.homDescent_of_iso_fst _ eK (R.homDescent_of_iso _ eL h)
  exact Iff.trans ⟨step (e K).symm (e L).symm, step (e K) (e L)⟩ key

/-- **Descent of relatively perfect objects for a restriction of a restriction.**  For quasi-compact
opens `U₀ ≤ W₀` of `X₀`, it holds for the restriction to `W₀`, restricted to the preimage of `U₀`,
if and only if it holds for the restriction to `U₀`. -/
theorem restrictPerfectEssentiallySurjective_restrict_iff (hUW : U₀ ≤ W₀) :
    (D.restrict W₀ hW₀).RestrictPerfectEssentiallySurjective (W₀.ι ⁻¹ᵁ U₀) hA ↔
      D.RestrictPerfectEssentiallySurjective U₀ hU₀ :=
  (D.restrict U₀ hU₀).perfectEssentiallySurjectiveCanonical_withX₀_iff
    ((D.restrict W₀ hW₀).restrict (W₀.ι ⁻¹ᵁ U₀) hA).X₀
    ((D.restrict W₀ hW₀).restrict (W₀.ι ⁻¹ᵁ U₀) hA).flat
    ((D.restrict W₀ hW₀).restrict (W₀.ι ⁻¹ᵁ U₀) hA).finitePresentation
    (D.restrictRestrictOverIso hU₀ hW₀ hA hUW)

end Nested

end AlgebraicGeometry.RelativeDescentSituation

end

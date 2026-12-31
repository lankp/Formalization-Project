/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/Descent/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; statements of the steps, names,
names of modules, docstrings, proofs.
-/
module

public import SchemeTheory.EtaleCohomology.Descent.LocalDecomposition
import SchemeTheory.EtaleCohomology.Descent.FiniteCaseAssembly
import SchemeTheory.EtaleCohomology.Descent.LimitPresentation
import SchemeTheory.TopologiesOnSchemes.Vtopology.CoveringExistence

/-!
# Integral morphisms have property (B)

## Main results

* `DCAG.EtaleCohomology.hasPropertyB_of_isIntegralHom`: integral morphisms have property (B).

## References

* [Stacks Project, Tag 04DR](https://stacks.math.columbia.edu/tag/04DR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace DCAG.EtaleCohomology

/-- The schemes of a presentation of an integral morphism as a limit of finite ones are affine if
the base is. -/
private theorem affine_stage_of_integralLimitPresentation
    {X S : Scheme.{u}} {f : X ⟶ S} [IsAffine S]
    (p : IntegralLimitPresentation f) (i : p.indexType) :
    letI := p.indexPreorder
    letI := p.indexNonempty
    letI := p.indexDirected
    IsAffine (p.diagram.obj (Opposite.op i)) := by
  let := p.indexPreorder
  let := p.indexNonempty
  let := p.indexDirected
  let : IsAffine (((Functor.const p.indexTypeᵒᵖ).obj S).obj (Opposite.op i)) := by
    dsimp
    infer_instance
  let : IsFinite (p.structureMap.app (Opposite.op i)) := p.stageFinite (Opposite.op i)
  exact isAffine_of_isAffineHom (p.structureMap.app (Opposite.op i))

/-- Let `W` be the base change of `Wᵢ ⟶ Xᵢ` along `c : X ⟶ Xᵢ`. Morphisms `x : Z ⟶ X` and `Z ⟶ Wᵢ`
over `Xᵢ` define a morphism `Z ⟶ W` over `X`. -/
private theorem exists_lift_of_over_pullback_iso {X Xᵢ W Wᵢ Z : Scheme.{u}} {c : X ⟶ Xᵢ}
    {fᵢ : Wᵢ ⟶ Xᵢ} {f : W ⟶ X}
    (e : Nonempty ((Over.pullback c).obj (Over.mk fᵢ) ≅ Over.mk f))
    (x : Z ⟶ X) (w : Z ⟶ Wᵢ) (hw : x ≫ c = w ≫ fᵢ) : ∃ m : Z ⟶ W, m ≫ f = x := by
  obtain ⟨ψ⟩ := e
  have hψ : ψ.hom.left ≫ f = pullback.snd fᵢ c := by simpa using Over.w ψ.hom
  exact ⟨pullback.lift w x hw.symm ≫ ψ.hom.left, by rw [Category.assoc, hψ, pullback.lift_snd]⟩

/-- Let `f` be the composition of `c : X ⟶ X'` and `f' : X' ⟶ S`, and let the affine étale covering
`W` of `X` be the base change of the affine étale covering `W'` of `X'`. If
`HasEtaleLocalDecompositionAt` holds for `f'` and `W'`, then it holds for `f` and every covering
that `W` refines. -/
private theorem hasEtaleLocalDecompositionAt_of_comp {X X' S : Scheme.{u}} {f : X ⟶ S} {c : X ⟶ X'}
    {f' : X' ⟶ S} (hc : c ≫ f' = f) {U : X.Cover.{u} Scheme.etalePrecoverage}
    {W : X.AffineCover.{u} @Etale} (r : W.cover ⟶ U) {W' : X'.AffineCover.{u} @Etale}
    (e : W.I₀ ≃ W'.I₀)
    (he : ∀ j, Nonempty ((Over.pullback c).obj (Over.mk (W'.f (e j))) ≅ Over.mk (W.f j))) {s : S}
    (h : HasEtaleLocalDecompositionAt f' W'.cover s) : HasEtaleLocalDecompositionAt f U s := by
  obtain ⟨N, L, T, idx, ε, α, hα⟩ := h
  let k : pullback f N.toBase ⟶ pullback f' N.toBase :=
    pullback.lift (pullback.fst _ _ ≫ c) (pullback.snd _ _)
      (by rw [Category.assoc, hc, pullback.condition])
  have hk : k ≫ pullback.fst f' N.toBase = pullback.fst f N.toBase ≫ c := pullback.lift_fst _ _ _
  have he' : ∀ j, Nonempty ((Over.pullback c).obj (Over.mk (W'.f j)) ≅
      Over.mk (W.f (e.symm j))) :=
    e.surjective.forall.2 fun j ↦ by rw [e.symm_apply_apply]; exact he j
  have hα' (l) : α l ≫ W'.f (idx l) = (Sigma.ι T l ≫ ε.hom) ≫ pullback.fst f' N.toBase :=
    (hα l).trans (Category.assoc _ _ _).symm
  have hlift (l) : ∃ m : pullback k (Sigma.ι T l ≫ ε.hom) ⟶ Spec (W.X (e.symm (idx l))),
      m ≫ W.f (e.symm (idx l)) = pullback.fst k _ ≫ pullback.fst f N.toBase := by
    refine exists_lift_of_over_pullback_iso (he' (idx l)) _ (pullback.snd k _ ≫ α l) ?_
    exact (Category.assoc _ _ _).trans ((congrArg (pullback.fst k _ ≫ ·) hk.symm).trans
      ((pullback.condition_assoc _).trans
        ((congrArg (pullback.snd k _ ≫ ·) (hα' l).symm).trans (Category.assoc _ _ _).symm)))
  choose m hm using hlift
  refine ⟨N, L, fun l ↦ pullback k (Sigma.ι T l ≫ ε.hom), fun l ↦ r.s₀ (e.symm (idx l)),
    baseChangeCoproductIso ε k, fun l ↦ m l ≫ r.h₀ (e.symm (idx l)), fun l ↦ ?_⟩
  have hr : r.h₀ (e.symm (idx l)) ≫ U.f (r.s₀ (e.symm (idx l))) = W.f (e.symm (idx l)) := r.w₀ _
  exact (Category.assoc _ _ _).trans ((congrArg (m l ≫ ·) hr).trans ((hm l).trans
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ pullback.fst f N.toBase) (baseChangeCoproductIso_ι ε k l))).symm))

/-- `HasEtaleLocalDecompositionAt` for an integral morphism to an affine scheme. -/
private theorem hasEtaleLocalDecompositionAt_of_isIntegralHom_of_isAffine {X S : Scheme.{u}}
    (f : X ⟶ S) [IsIntegralHom f] [IsAffine S] (U : X.Cover.{u} Scheme.etalePrecoverage) (s : S) :
    HasEtaleLocalDecompositionAt f U s := by
  have : IsAffine X := isAffine_of_isAffineHom f
  obtain ⟨W, _, r, -⟩ := exists_finite_affine_etale_refinement U
  let p := integralLimitPresentation f
  let := p.indexPreorder
  let := p.indexNonempty
  let := p.indexDirected
  have (i : p.indexTypeᵒᵖ) : IsAffine (p.diagram.obj i) :=
    affine_stage_of_integralLimitPresentation p i.unop
  obtain ⟨i, W', _, e, he⟩ :=
    AlgebraicGeometry.exists_standardEtaleCovering_of_isLimit p.diagram
      (Cone.mk X p.limitCone) p.isLimit W
  let f' : p.diagram.obj i ⟶ S := p.structureMap.app i
  have : IsFinite f' := p.stageFinite i
  exact hasEtaleLocalDecompositionAt_of_comp (p.compatible i).symm r e he
    (hasEtaleLocalDecompositionAt_of_isFinite f' W'.cover s)

/-- `HasEtaleLocalDecompositionAt` for an integral morphism. -/
theorem hasEtaleLocalDecompositionAt_of_isIntegralHom {X S : Scheme.{u}} (f : X ⟶ S)
    [IsIntegralHom f] (U : X.Cover.{u} Scheme.etalePrecoverage) (s : S) :
    HasEtaleLocalDecompositionAt f U s := by
  obtain ⟨N, _⟩ := exists_affine_etale_neighborhood s
  exact .of_isPullback (.of_hasPullback f N.toBase) U N.map_point
    (hasEtaleLocalDecompositionAt_of_isIntegralHom_of_isAffine _ _ _)

/-- Integral morphisms have property (B). -/
@[stacks 04DR]
theorem hasPropertyB_of_isIntegralHom {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegralHom f] :
    HasPropertyB f :=
  hasPropertyB_of_hasEtaleLocalDecompositionAt f fun _ _ U v ↦
    hasEtaleLocalDecompositionAt_of_isIntegralHom _ U v

end DCAG.EtaleCohomology

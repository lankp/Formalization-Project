/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImageFTS/Independence.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.ProperComparison
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekAffineComparison.OpenImmersion
public import SchemeTheory.MoreOnFlatness.SchemeTheoreticImage.ImmersionClosure

/-!
# Two compactifications give the same upper shriek functor

Let `f : X ⟶ Y` be a morphism of `AlgebraicGeometry.FTS S` with compactifications `j₁ : X ⟶ X̄₁`
and `j₂ : X ⟶ X̄₂` over `Y`. The scheme-theoretic closure `Z` of `X` in `X̄₁ ×_Y X̄₂` is proper
over `Y`, and its projections to `X̄₁` and `X̄₂` are isomorphisms over `X`. Comparing twisted
inverse images over `X` identifies `j₁^* ∘ ā₁` with `j₂^* ∘ ā₂` ([Stacks, Tag 0AA0]).

## References

* [Stacks Project, Tag 0A9L](https://stacks.math.columbia.edu/tag/0A9L)
* [Stacks Project, Tag 0AA0](https://stacks.math.columbia.edu/tag/0AA0)
-/

@[expose] public noncomputable section

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Duality.DominatingCompactification

variable {S : Scheme.{u}} {X Y : FTS S} (f : X ⟶ Y)
  (j₁ j₂ : CompactificationOf (Over.mk f.left))

/-- The two compactifications agree on `X` over `Y`. -/
theorem immersion_comp_toBase_eq :
    j₁.immersion ≫ j₁.toBase = 𝟙 X.left ≫ j₂.immersion ≫ j₂.toBase := by
  rw [Category.id_comp, immersion_comp_toBase, immersion_comp_toBase]

/-- The graph `X ⟶ X̄₁ ×_Y X̄₂` of the two open immersions. -/
abbrev graph : X.left ⟶ pullback j₁.toBase j₂.toBase :=
  GraphClosure.graph j₁.toBase j₂.toBase j₁.immersion j₂.immersion (𝟙 X.left)
    (immersion_comp_toBase_eq f j₁ j₂)

/-- The dominating compactification: the scheme-theoretic closure of the graph. -/
abbrev space : Scheme.{u} := (graph f j₁ j₂).image

/-- The open immersion of `X` into the dominating compactification. -/
abbrev immersion : X.left ⟶ space f j₁ j₂ := (graph f j₁ j₂).toImage

/-- The projection of the dominating compactification to the first compactification. -/
abbrev fst : space f j₁ j₂ ⟶ j₁.space :=
  GraphClosure.closureFst j₁.toBase j₂.toBase j₁.immersion j₂.immersion (𝟙 X.left)
    (immersion_comp_toBase_eq f j₁ j₂)

/-- The projection of the dominating compactification to the second compactification. -/
abbrev snd : space f j₁ j₂ ⟶ j₂.space :=
  GraphClosure.closureSnd j₁.toBase j₂.toBase j₁.immersion j₂.immersion (𝟙 X.left)
    (immersion_comp_toBase_eq f j₁ j₂)

/-- The two projections of the dominating compactification agree as morphisms to `Y`. -/
theorem fst_comp_toBase : fst f j₁ j₂ ≫ j₁.toBase = snd f j₁ j₂ ≫ j₂.toBase := by
  simp [fst, snd, GraphClosure.closureFst, GraphClosure.closureSnd, pullback.condition]

variable [CompactSpace S] [QuasiSeparatedSpace S]

/-- The graph is quasi-compact: followed by the separated projection to `X̄₁` it is the
quasi-compact open immersion `j₁`. -/
instance : QuasiCompact (graph f j₁ j₂) := by
  have : QuasiCompact (graph f j₁ j₂ ≫ pullback.fst j₁.toBase j₂.toBase) := by
    rw [GraphClosure.graph_fst]; infer_instance
  exact QuasiCompact.of_comp _ (pullback.fst j₁.toBase j₂.toBase)

/-- The map of `X` into the dominating compactification is an open immersion. -/
instance : IsOpenImmersion (immersion f j₁ j₂) := inferInstance

/-- The identity of `X` is a closed immersion. -/
instance : IsClosedImmersion (𝟙 X.left) := inferInstance

/-- The first projection is an isomorphism over `X`. -/
theorem isPullback_fst : IsPullback (immersion f j₁ j₂) (𝟙 X.left) (fst f j₁ j₂) j₁.immersion :=
  isPullback_id_of_preimage_opensRange_eq _ _ _ (GraphClosure.toImage_closureFst _ _ _ _ _ _)
    (GraphClosure.preimage_closureFst _ _ _ _ _ _)

/-- The second projection is an isomorphism over `X`. -/
theorem isPullback_snd : IsPullback (immersion f j₁ j₂) (𝟙 X.left) (snd f j₁ j₂) j₂.immersion :=
  isPullback_id_of_preimage_opensRange_eq _ _ _
    (by rw [GraphClosure.toImage_closureSnd, Category.id_comp])
    (GraphClosure.preimage_closureSnd _ _ _ _ _ _)

/-- The dominating compactification is proper over the first one. -/
instance : IsProper (fst f j₁ j₂) := by
  dsimp [fst, GraphClosure.closureFst]
  infer_instance

/-- The dominating compactification is proper over the second one. -/
instance : IsProper (snd f j₁ j₂) := by
  dsimp [snd, GraphClosure.closureSnd]
  infer_instance

/-- The underlying scheme of `X`, as an object over `Y`, is quasi-compact. -/
instance : CompactSpace (Over.mk f.left).left := inferInstanceAs (CompactSpace X.left)

/-- The underlying scheme of `X`, as an object over `Y`, is quasi-separated. -/
instance : QuasiSeparatedSpace (Over.mk f.left).left :=
  inferInstanceAs (QuasiSeparatedSpace X.left)

/-- The dominating compactification is quasi-compact: it is proper over `Y`. -/
instance : CompactSpace (space f j₁ j₂) :=
  QuasiCompact.compactSpace_of_compactSpace (fst f j₁ j₂ ≫ j₁.toBase)

/-- The dominating compactification is quasi-separated: it is separated over `Y`. -/
instance : QuasiSeparatedSpace (space f j₁ j₂) :=
  quasiSeparatedSpace_of_quasiSeparated (fst f j₁ j₂ ≫ j₁.toBase)

/-- The restriction map `(a_{g₁} L)|_X ⟶ L|_X` ([Stacks, Tag 0A9L]) for the projection `g₁` of the
dominating compactification, which is an isomorphism over `X`. -/
abbrev restrictionMapFst :=
  twistedInverseImageRestrictionMapOfIsPullback (fst f j₁ j₂) j₁.immersion (immersion f j₁ j₂)
    (isPullback_fst f j₁ j₂)

/-- The restriction map `(a_{g₂} L)|_X ⟶ L|_X` ([Stacks, Tag 0A9L]) for the projection `g₂` of the
dominating compactification, which is an isomorphism over `X`. -/
abbrev restrictionMapSnd :=
  twistedInverseImageRestrictionMapOfIsPullback (snd f j₁ j₂) j₂.immersion (immersion f j₁ j₂)
    (isPullback_snd f j₁ j₂)

/-- Two compactifications give isomorphic upper shrieks at `K`, wherever the restriction maps
`restrictionMapFst` and `restrictionMapSnd` for the two projections of the dominating
compactification are invertible at `ā₁(K)` and `ā₂(K)`: `j₁^* ā₁ K ≅ j_Z^* a_Z K ≅ j₂^* ā₂ K`. -/
def upperShriekObjIsoOfIsIso (K : quasiCoherentDerivedCategory Y.left)
    [IsIso ((restrictionMapFst f j₁ j₂).app ((twistedInverseImage j₁.toBase
      (isQuasicoherent_homology_derivedPushforward_of_qcqs j₁.toBase)).obj K))]
    [IsIso ((restrictionMapSnd f j₁ j₂).app ((twistedInverseImage j₂.toBase
      (isQuasicoherent_homology_derivedPushforward_of_qcqs j₂.toBase)).obj K))] :
    (schemeShriek f j₁).obj K ≅ (schemeShriek f j₂).obj K :=
  ((restrictedDerivedRestrictIsoQuasiCoherentDerivedPullback j₁.immersion).app _).symm ≪≫
    (twistedInverseImageCompRestrictIsoOfIsPullback (fst f j₁ j₂) j₁.immersion
      (immersion f j₁ j₂) (isPullback_fst f j₁ j₂) j₁.toBase K).symm ≪≫
    (OpenImmersion.restrictedDerivedRestrict (immersion f j₁ j₂)).mapIso
      ((twistedInverseImageCongr (fst_comp_toBase f j₁ j₂) _ _).app K) ≪≫
    twistedInverseImageCompRestrictIsoOfIsPullback (snd f j₁ j₂) j₂.immersion
      (immersion f j₁ j₂) (isPullback_snd f j₁ j₂) j₂.toBase K ≪≫
    (restrictedDerivedRestrictIsoQuasiCoherentDerivedPullback j₂.immersion).app _

end DCAG.Duality.DominatingCompactification

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PushforwardPresentationExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSheafConditionOneElement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback

/-!
# The direct image and an étale presentation

## Main definitions

* `AlgebraicGeometry.Space.isLimitForkOfSurjectiveSingleton`: the sections of a sheaf over `W` are
  the equalizer of those over `Z` and `Z ×_W Z`, for a surjective morphism `Z ⟶ W`.
* `AlgebraicGeometry.Space.isLimitForkOfEtalePresentation`: the sections of a sheaf over `W` are the
  equalizer of those over the products of `W` with `U` and with `U ×_X U`, for a surjective chart
  `U`.
* `AlgebraicGeometry.Space.isLimitForkChartBaseChange`: the sections of a sheaf over `V ×_Y X` are
  the equalizer of those over `V ×_Y U` and `V ×_Y R`.
* `AlgebraicGeometry.Space.chartBaseChangeFunctor`: the functor from the charts of `Y` to the étale
  spaces over `X` that sends `V` to `V ×_Y X`.
* `AlgebraicGeometry.Space.isLimitForkChartBaseChangePresheaf`: the presheaf `V ↦ P(V ×_Y X)` is the
  equalizer of `V ↦ P(V ×_Y U)` and `V ↦ P(V ×_Y R)`.
* `AlgebraicGeometry.Space.isLimitForkDirectImage`: the direct image of a sheaf of sets is the
  equalizer of those of its restrictions to `U` and `R`.

## Main results

* `CategoryTheory.Limits.isPullback_lift_of_isTerminal`: if `Z = W × U` and `Z₂ = Z × U`, then `Z₂ =
  Z ×_W Z`.
* `AlgebraicGeometry.Space.SpacesEtale.toSpaces_map_from_idObj`: the morphism from an étale space
  over `X` to the terminal object is its structure morphism.
* `AlgebraicGeometry.Space.SpacesEtale.instHasBinaryProducts`: the site of étale spaces over `X` has
  binary products.
* `AlgebraicGeometry.Space.SpacesEtale.isCovering_singleton_of_isSurjective`: a surjective morphism
  of étale spaces over `X` is a covering.
* `AlgebraicGeometry.Space.isSurjective_of_isPullback_isTerminal`: if `U ⟶ X` is surjective, then so
  is the projection `W ×_X U ⟶ W`.
* `AlgebraicGeometry.Space.fork_condition_prod`: the two restrictions from `P(W)` to `P(R ⨯ W)` are
  equal.
* `AlgebraicGeometry.Space.fork_condition_chartBaseChange`: the equality of `fork_condition_prod`,
  for presheaves on the charts of `Y`.
* `AlgebraicGeometry.Space.moduleSheaf_modulePushforward`: the direct image of modules is the direct
  image on the underlying sheaves of sets.
* `AlgebraicGeometry.Space.isRightAdjoint_modulePushforward`: the direct image of modules along a
  morphism of algebraic spaces is a right adjoint.
* `AlgebraicGeometry.Space.modulePushforward_additive`: the direct image of modules along a morphism
  of algebraic spaces is additive.

## References

* [Stacks Project, Tag 03H7](https://stacks.math.columbia.edu/tag/03H7)
* [Stacks Project, Tag 03M8](https://stacks.math.columbia.edu/tag/03M8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

/-! ### Products and fibre products -/

namespace CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C]

/-- If `Z = W × U` and `Z₂ = Z × U`, then `Z₂ = Z ×_W Z`. -/
theorem isPullback_lift_of_isTerminal {T W U Z Z₂ : C} (hT : IsTerminal T)
    {π : Z ⟶ W} {ρ : Z ⟶ U} {a : Z₂ ⟶ Z} {b : Z₂ ⟶ U}
    (hZ : IsPullback π ρ (hT.from W) (hT.from U))
    (hZ₂ : IsPullback a b (hT.from Z) (hT.from U)) :
    IsPullback a (hZ.lift (a ≫ π) b (hT.hom_ext _ _)) π π := by
  refine IsPullback.mk' (hZ.lift_fst _ _ _).symm ?_ ?_
  · intro T' φ φ' h₀ h₁
    refine hZ₂.hom_ext h₀ ?_
    have hb : hZ.lift (a ≫ π) b (hT.hom_ext _ _) ≫ ρ = b := hZ.lift_snd _ _ _
    rw [← hb, ← Category.assoc, ← Category.assoc, h₁]
  · intro T' x y hxy
    refine ⟨hZ₂.lift x (y ≫ ρ) (hT.hom_ext _ _), hZ₂.lift_fst _ _ _, ?_⟩
    refine hZ.hom_ext ?_ ?_
    · rw [Category.assoc, hZ.lift_fst, ← Category.assoc, hZ₂.lift_fst, hxy]
    · rw [Category.assoc, hZ.lift_snd, hZ₂.lift_snd]

end CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe w w' u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Surjective one-element coverings of the spaces-étale site -/

namespace SpacesEtale

variable {X : AlgebraicSpaces B S hS}

/-- The morphism from an étale space over `X` to the terminal object is its structure morphism. -/
theorem toSpaces_map_from_idObj (W : SpacesEtale B S hS X) :
    (SpacesEtale.toSpaces B S hS X).map ((isTerminalFinal B S hS X).from W) = W.1.hom :=
  (Category.comp_id _).symm.trans (Over.w ((isTerminalFinal B S hS X).from W).hom)

/-- The site of étale spaces over `X` has binary products. -/
instance instHasBinaryProducts : HasBinaryProducts (SpacesEtale B S hS X) :=
  hasBinaryProducts_of_hasTerminal_and_pullbacks _

/-- A surjective morphism of étale spaces over `X` is a covering. -/
theorem isCovering_singleton_of_isSurjective {W Z : SpacesEtale B S hS X} (g : Z ⟶ W)
    (hg : IsSurjective B S hS ((SpacesEtale.toSpaces B S hS X).map g).hom) :
    IsCovering B S hS X ⟨W, PreZeroHypercover.singleton.{u + 1} g⟩ := fun x ↦
  ⟨default, (hg x).choose, (hg x).choose_spec⟩

end SpacesEtale

/-! ### The sheaf condition for a surjective one-element covering -/

variable {X Y : AlgebraicSpaces B S hS} {A : Type w} [Category.{w'} A]

/-- The sections of a sheaf over `W` are the equalizer of those over `Z` and `Z ×_W Z`, for a
surjective morphism `Z ⟶ W`. -/
noncomputable def isLimitForkOfSurjectiveSingleton (P : (SpacesEtale B S hS X)ᵒᵖ ⥤ A)
    (hP : Presheaf.IsSheaf (SpacesEtale.topology B S hS X) P)
    {W Z Z₂ : SpacesEtale B S hS X} {g : Z ⟶ W} {p q : Z₂ ⟶ Z}
    (hg : IsSurjective B S hS ((SpacesEtale.toSpaces B S hS X).map g).hom)
    (hpb : IsPullback p q g g)
    (w : P.map g.op ≫ P.map p.op = P.map g.op ≫ P.map q.op) :
    IsLimit (Fork.ofι (P.map g.op) w) :=
  Presheaf.isLimitForkOfSingletonCovering (SpacesEtale.topology B S hS X) P hP hpb
    (SpacesEtale.generate_singleton_mem_topology B S hS g
      (SpacesEtale.isCovering_singleton_of_isSurjective B S hS g hg)) w

/-- If `U ⟶ X` is surjective, then so is the projection `W ×_X U ⟶ W`. -/
theorem isSurjective_of_isPullback_isTerminal {U : SmallEtale B S hS X.1}
    (hU : IsSurjective B S hS U.1.hom) {W Z : SpacesEtale B S hS X}
    {π : Z ⟶ W} {ρ : Z ⟶ (comparisonFunctor B S hS X).obj U}
    (hZ : IsPullback π ρ ((SpacesEtale.isTerminalFinal B S hS X).from W)
      ((SpacesEtale.isTerminalFinal B S hS X).from ((comparisonFunctor B S hS X).obj U))) :
    IsSurjective B S hS ((SpacesEtale.toSpaces B S hS X).map π).hom := by
  refine surjective_pointsMap_of_isPullback B S hS
    (AlgebraicSpaces.isPullback_hom B S hS (hZ.flip.map (SpacesEtale.toSpaces B S hS X))) ?_
  rw [congrArg (fun k ↦ k.hom)
    (SpacesEtale.toSpaces_map_from_idObj B S hS ((comparisonFunctor B S hS X).obj U))]
  exact hU

/-! ### The equalizer diagram of an étale presentation -/

/-- The sections of a sheaf over `W` are the equalizer of those over the products of `W` with `U`
and with `U ×_X U`, for a surjective chart `U`. -/
noncomputable def isLimitForkOfEtalePresentation (P : (SpacesEtale B S hS X)ᵒᵖ ⥤ A)
    (hP : Presheaf.IsSheaf (SpacesEtale.topology B S hS X) P)
    {U R : SmallEtale B S hS X.1} (hU : IsSurjective B S hS U.1.hom) {t s : R ⟶ U}
    (hR : IsPullback ((comparisonFunctor B S hS X).map t) ((comparisonFunctor B S hS X).map s)
      ((SpacesEtale.isTerminalFinal B S hS X).from ((comparisonFunctor B S hS X).obj U))
      ((SpacesEtale.isTerminalFinal B S hS X).from ((comparisonFunctor B S hS X).obj U)))
    {W Z Z₂ : SpacesEtale B S hS X} {π : Z ⟶ W} {ρ : Z ⟶ (comparisonFunctor B S hS X).obj U}
    {p q : Z₂ ⟶ Z} {c : Z₂ ⟶ (comparisonFunctor B S hS X).obj R}
    (hZ : IsPullback π ρ ((SpacesEtale.isTerminalFinal B S hS X).from W)
      ((SpacesEtale.isTerminalFinal B S hS X).from ((comparisonFunctor B S hS X).obj U)))
    (hZ₂ : IsPullback p c ρ ((comparisonFunctor B S hS X).map t))
    (hq₁ : q ≫ π = p ≫ π) (hq₂ : q ≫ ρ = c ≫ (comparisonFunctor B S hS X).map s)
    (w : P.map π.op ≫ P.map p.op = P.map π.op ≫ P.map q.op) :
    IsLimit (Fork.ofι (P.map π.op) w) := by
  have hprod : IsPullback p (c ≫ (comparisonFunctor B S hS X).map s)
      ((SpacesEtale.isTerminalFinal B S hS X).from Z)
      ((SpacesEtale.isTerminalFinal B S hS X).from ((comparisonFunctor B S hS X).obj U)) := by
    have h := (hZ₂.flip.paste_horiz hR.flip).flip
    rwa [show ρ ≫ (SpacesEtale.isTerminalFinal B S hS X).from
      ((comparisonFunctor B S hS X).obj U) =
        (SpacesEtale.isTerminalFinal B S hS X).from Z from
      (SpacesEtale.isTerminalFinal B S hS X).hom_ext _ _] at h
  have hq : q = hZ.lift (p ≫ π) (c ≫ (comparisonFunctor B S hS X).map s)
      ((SpacesEtale.isTerminalFinal B S hS X).hom_ext _ _) := by
    refine hZ.hom_ext ?_ ?_
    · rw [hq₁, hZ.lift_fst]
    · rw [hq₂, hZ.lift_snd]
  subst hq
  exact isLimitForkOfSurjectiveSingleton B S hS P hP
    (isSurjective_of_isPullback_isTerminal B S hS hU hZ)
    (isPullback_lift_of_isTerminal (SpacesEtale.isTerminalFinal B S hS X) hZ hprod) w

/-! ### The equalizer diagram for the chosen binary products, and its functoriality -/

/-- The statement of `isLimitForkOfEtalePresentation` for the chosen products. -/
noncomputable def isLimitForkProdOfEtalePresentation (P : (SpacesEtale B S hS X)ᵒᵖ ⥤ A)
    (hP : Presheaf.IsSheaf (SpacesEtale.topology B S hS X) P)
    {U R : SmallEtale B S hS X.1} (hU : IsSurjective B S hS U.1.hom) {t s : R ⟶ U}
    (hR : IsPullback ((comparisonFunctor B S hS X).map t) ((comparisonFunctor B S hS X).map s)
      ((SpacesEtale.isTerminalFinal B S hS X).from ((comparisonFunctor B S hS X).obj U))
      ((SpacesEtale.isTerminalFinal B S hS X).from ((comparisonFunctor B S hS X).obj U)))
    (W : SpacesEtale B S hS X)
    (w : P.map (prod.snd : (comparisonFunctor B S hS X).obj U ⨯ W ⟶ W).op ≫
          P.map (prod.map ((comparisonFunctor B S hS X).map t) (𝟙 W)).op =
        P.map (prod.snd : (comparisonFunctor B S hS X).obj U ⨯ W ⟶ W).op ≫
          P.map (prod.map ((comparisonFunctor B S hS X).map s) (𝟙 W)).op) :
    IsLimit (Fork.ofι (P.map (prod.snd :
      (comparisonFunctor B S hS X).obj U ⨯ W ⟶ W).op) w) :=
  isLimitForkOfEtalePresentation B S hS P hP hU hR
    ((IsPullback.of_isLimit_binaryFan_of_isTerminal
      (prodIsProd ((comparisonFunctor B S hS X).obj U) W)
      (SpacesEtale.isTerminalFinal B S hS X)).flip)
    (IsPullback.of_prod_fst_with_id ((comparisonFunctor B S hS X).map t) W).flip
    (by simp) (by simp) w

/-- The two restrictions from `P(W)` to `P(R ⨯ W)` are equal. -/
theorem fork_condition_prod (P : (SpacesEtale B S hS X)ᵒᵖ ⥤ A)
    {U R : SmallEtale B S hS X.1} (t s : R ⟶ U) (W : SpacesEtale B S hS X) :
    P.map (prod.snd : (comparisonFunctor B S hS X).obj U ⨯ W ⟶ W).op ≫
        P.map (prod.map ((comparisonFunctor B S hS X).map t) (𝟙 W)).op =
      P.map (prod.snd : (comparisonFunctor B S hS X).obj U ⨯ W ⟶ W).op ≫
        P.map (prod.map ((comparisonFunctor B S hS X).map s) (𝟙 W)).op := by
  rw [← P.map_comp, ← P.map_comp, ← op_comp, ← op_comp, prod.map_snd, prod.map_snd]

/-! ### Sections of the direct image over a chart -/

/-- The sections of a sheaf over `V ×_Y X` are the equalizer of those over `V ×_Y U` and `V ×_Y R`.
-/
noncomputable def isLimitForkChartBaseChange (f : X ⟶ Y) (P : (SpacesEtale B S hS X)ᵒᵖ ⥤ A)
    (hP : Presheaf.IsSheaf (SpacesEtale.topology B S hS X) P)
    {U R : SmallEtale B S hS X.1} (hU : IsSurjective B S hS U.1.hom) {t s : R ⟶ U}
    (hR : IsPullback ((comparisonFunctor B S hS X).map t) ((comparisonFunctor B S hS X).map s)
      ((SpacesEtale.isTerminalFinal B S hS X).from ((comparisonFunctor B S hS X).obj U))
      ((SpacesEtale.isTerminalFinal B S hS X).from ((comparisonFunctor B S hS X).obj U)))
    (V : SmallEtale B S hS Y.1)
    (w : P.map (prod.snd : (comparisonFunctor B S hS X).obj U ⨯
            chartBaseChange B S hS f V ⟶ chartBaseChange B S hS f V).op ≫
          P.map (prod.map ((comparisonFunctor B S hS X).map t)
            (𝟙 (chartBaseChange B S hS f V))).op =
        P.map (prod.snd : (comparisonFunctor B S hS X).obj U ⨯
            chartBaseChange B S hS f V ⟶ chartBaseChange B S hS f V).op ≫
          P.map (prod.map ((comparisonFunctor B S hS X).map s)
            (𝟙 (chartBaseChange B S hS f V))).op) :
    IsLimit (Fork.ofι (P.map (prod.snd : (comparisonFunctor B S hS X).obj U ⨯
      chartBaseChange B S hS f V ⟶ chartBaseChange B S hS f V).op) w) :=
  isLimitForkProdOfEtalePresentation B S hS P hP hU hR (chartBaseChange B S hS f V) w

/-! ### The sequence on the small étale site of the target -/

/-- The functor from the charts of `Y` to the étale spaces over `X` that sends `V` to `V ×_Y X`. -/
noncomputable abbrev chartBaseChangeFunctor (f : X ⟶ Y) :
    SmallEtale B S hS Y.1 ⥤ SpacesEtale B S hS X :=
  comparisonFunctor B S hS Y ⋙ (spacesBaseChange B S hS f).functor

/-- The equality of `fork_condition_prod`, for presheaves on the charts of `Y`. -/
theorem fork_condition_chartBaseChange (f : X ⟶ Y) (P : (SpacesEtale B S hS X)ᵒᵖ ⥤ A)
    {U R : SmallEtale B S hS X.1} (t s : R ⟶ U) :
    (Functor.whiskerLeft (chartBaseChangeFunctor B S hS f).op
          (Functor.whiskerRight
            (NatTrans.op ((prodComonad ((comparisonFunctor B S hS X).obj U)).ε)) P :
            P ⟶ (prod.functor.obj ((comparisonFunctor B S hS X).obj U)).op ⋙ P)) ≫
        Functor.whiskerLeft (chartBaseChangeFunctor B S hS f).op
          (Functor.whiskerRight
            (NatTrans.op (prod.functor.map ((comparisonFunctor B S hS X).map t))) P) =
      (Functor.whiskerLeft (chartBaseChangeFunctor B S hS f).op
          (Functor.whiskerRight
            (NatTrans.op ((prodComonad ((comparisonFunctor B S hS X).obj U)).ε)) P :
            P ⟶ (prod.functor.obj ((comparisonFunctor B S hS X).obj U)).op ⋙ P)) ≫
        Functor.whiskerLeft (chartBaseChangeFunctor B S hS f).op
          (Functor.whiskerRight
            (NatTrans.op (prod.functor.map ((comparisonFunctor B S hS X).map s))) P) := by
  ext k
  exact fork_condition_prod B S hS P t s (chartBaseChange B S hS f k.unop)

/-- The presheaf `V ↦ P(V ×_Y X)` is the equalizer of `V ↦ P(V ×_Y U)` and `V ↦ P(V ×_Y R)`. -/
noncomputable def isLimitForkChartBaseChangePresheaf (f : X ⟶ Y)
    (P : (SpacesEtale B S hS X)ᵒᵖ ⥤ A)
    (hP : Presheaf.IsSheaf (SpacesEtale.topology B S hS X) P)
    {U R : SmallEtale B S hS X.1} (hU : IsSurjective B S hS U.1.hom) {t s : R ⟶ U}
    (hR : IsPullback ((comparisonFunctor B S hS X).map t) ((comparisonFunctor B S hS X).map s)
      ((SpacesEtale.isTerminalFinal B S hS X).from ((comparisonFunctor B S hS X).obj U))
      ((SpacesEtale.isTerminalFinal B S hS X).from ((comparisonFunctor B S hS X).obj U))) :
    IsLimit (Fork.ofι (Functor.whiskerLeft (chartBaseChangeFunctor B S hS f).op
      (Functor.whiskerRight
        (NatTrans.op ((prodComonad ((comparisonFunctor B S hS X).obj U)).ε)) P :
        P ⟶ (prod.functor.obj ((comparisonFunctor B S hS X).obj U)).op ⋙ P))
      (fork_condition_chartBaseChange B S hS f P t s)) := by
  refine evaluationJointlyReflectsLimits _ (fun k ↦ ?_)
  refine (isLimitMapConeForkEquiv ((evaluation (SmallEtale B S hS Y.1)ᵒᵖ A).obj k)
    (fork_condition_chartBaseChange B S hS f P t s)).symm ?_
  exact isLimitForkChartBaseChange B S hS f P hP hU hR k.unop
    (congrArg (fun φ ↦ NatTrans.app φ k) (fork_condition_chartBaseChange B S hS f P t s))

/-- The direct image of modules is the direct image on the underlying sheaves of sets. -/
theorem moduleSheaf_modulePushforward (f : X ⟶ Y) (F : Modules.{u, u} B S hS X.1 X.2) :
    Sheaf.moduleSheaf.{u, u, u + 1} (structureRingSheaf B S hS Y)
        ((modulePushforward B S hS f).obj F) =
      (smallEtaleDirectImage B S hS f).obj
        (Sheaf.moduleSheaf.{u, u, u + 1} (structureRingSheaf B S hS X) F) := rfl

/-- The direct image of a sheaf of sets is the equalizer of those of its restrictions to `U` and
`R`. -/
noncomputable def isLimitForkDirectImage (f : X ⟶ Y)
    (G : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    {U R : SmallEtale B S hS X.1} (hU : IsSurjective B S hS U.1.hom) {t s : R ⟶ U}
    (hR : IsPullback ((comparisonFunctor B S hS X).map t) ((comparisonFunctor B S hS X).map s)
      ((SpacesEtale.isTerminalFinal B S hS X).from ((comparisonFunctor B S hS X).obj U))
      ((SpacesEtale.isTerminalFinal B S hS X).from ((comparisonFunctor B S hS X).obj U))) :
    IsLimit (Fork.ofι (Functor.whiskerLeft (chartBaseChangeFunctor B S hS f).op
        (Functor.whiskerRight
            (NatTrans.op ((prodComonad ((comparisonFunctor B S hS X).obj U)).ε))
            ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj G).obj :
          ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj G).obj ⟶
            (prod.functor.obj ((comparisonFunctor B S hS X).obj U)).op ⋙
              ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj G).obj) :
        ((smallEtaleDirectImage B S hS f).obj G).obj ⟶
          (chartBaseChangeFunctor B S hS f).op ⋙
            ((prod.functor.obj ((comparisonFunctor B S hS X).obj U)).op ⋙
              ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj G).obj))
      (fork_condition_chartBaseChange B S hS f _ t s)) :=
  isLimitForkChartBaseChangePresheaf B S hS f _
    ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj G).property hU hR

/-! ### The direct image of modules is a right adjoint -/

/-- The direct image of modules along a morphism of algebraic spaces is a right adjoint. -/
instance isRightAdjoint_modulePushforward (f : X ⟶ Y) :
    (modulePushforward B S hS f).IsRightAdjoint :=
  (modulePullbackAdjunction B S hS f).isRightAdjoint

/-- The direct image of modules along a morphism of algebraic spaces is additive. -/
instance modulePushforward_additive (f : X ⟶ Y) :
    (modulePushforward B S hS f).Additive :=
  Functor.additive_of_preserves_binary_products _

end AlgebraicGeometry.Space

end

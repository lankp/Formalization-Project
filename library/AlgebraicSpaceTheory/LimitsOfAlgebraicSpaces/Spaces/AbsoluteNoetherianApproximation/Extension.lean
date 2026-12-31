/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AbsoluteNoetherianApproximation/Main.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; a part of the file above, divided
into lemmas; names, documentation, imports and proofs revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FiniteTypeOverIntegers
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.GluedEtaleQuotientSystem
public import Preliminaries.Categories.Limits.CartesianTransformationLimit
public import SchemeTheory.LimitsOfSchemes.FiniteTypeApproximation.Basic
public import SchemeTheory.LimitsOfSchemes.LimitApprox.DescendOpen

/-!
# The system of glued étale quotients of an extended chart system

Let `W` be an open subscheme of a quasi-compact and quasi-separated scheme `V`, and let `W = lim Wᵢ`
be a directed limit of schemes of finite type over `ℤ` with étale morphisms to a system `Eᵢ` of
algebraic spaces. The system `Wᵢ` extends to a system `Vⱼ` of schemes of finite type over `ℤ` with
limit `V` ([Stacks Project, Tag 07RN]). The data `Vⱼ ⊇ Wⱼ ⟶ Eⱼ` form a system in the sense of
`AlgebraicGeometry.Space.GluedEtaleQuotient.System`.

## Main definitions

* `AlgebraicGeometry.Space.GluedEtaleQuotient.ambientSystem`: the system of the schemes `Vⱼ`, with
  the open immersions `chartInclusion` of the schemes `Wⱼ`.
* `AlgebraicGeometry.Space.GluedEtaleQuotient.System.ofExtension`: the system `Vⱼ ⊇ Wⱼ ⟶ Eⱼ`.

## Main results

* `AlgebraicGeometry.Space.GluedEtaleQuotient.isLimitAmbientProjection`: `V` is the limit of the
  schemes `Vⱼ`.
* `AlgebraicGeometry.Space.GluedEtaleQuotient.isPullback_ambientProjection`: `W` is the inverse
  image of `Wⱼ` in `V`.

## References

* [Stacks Project, Tag 07SU](https://stacks.math.columbia.edu/tag/07SU)
* [Stacks Project, Tag 07RN](https://stacks.math.columbia.edu/tag/07RN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space.GluedEtaleQuotient

open BigFppfOver (toScheme)

variable {B : BigFppfSite.{u}}

attribute [local instance] Scheme.FiniteTypeApproximation.indexPreorder
  Scheme.FiniteTypeApproximation.indexNonempty Scheme.FiniteTypeApproximation.indexDirected

variable {I : Type u} [Preorder I] {W : Iᵒᵖ ⥤ BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal}

/-! ### The cone on the image of the open immersion -/

section Cone

variable {P V : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal} (ι : P ⟶ V)
  [AlgebraicGeometry.IsOpenImmersion ((toScheme B _ B.contains_terminal).map ι)]
  (π : (Functor.const Iᵒᵖ).obj P ⟶ W)

/-- The projections of the image of `ι : P ⟶ V` to the schemes `Wᵢ`. -/
def opensRangeCone :
    (Functor.const Iᵒᵈ).obj (((toScheme B _ B.contains_terminal).map ι).opensRange : Scheme.{u}) ⟶
      (orderDualEquivalence I).functor ⋙ W ⋙ toScheme B _ B.contains_terminal :=
  (Functor.const Iᵒᵈ).map ((toScheme B _ B.contains_terminal).map ι).isoOpensRange.inv ≫
    (((toScheme B _ B.contains_terminal).mapCone (Cone.mk P π)).whisker
      (orderDualEquivalence I).functor).π

/-- If `P` is the limit of the schemes `Wᵢ`, then so is its image in `V`. -/
def isLimitOpensRangeCone (h : IsLimit ((toScheme B _ B.contains_terminal).mapCone (Cone.mk P π))) :
    IsLimit (Cone.mk (((toScheme B _ B.contains_terminal).map ι).opensRange : Scheme.{u})
      (opensRangeCone ι π)) :=
  (h.whiskerEquivalence (orderDualEquivalence I)).ofIsoLimit
    (Cone.ext ((toScheme B _ B.contains_terminal).map ι).isoOpensRange
      (fun j ↦ by simp [opensRangeCone]))

end Cone

/-! ### The extended system in the site -/

section Extension

variable {V : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal}
  {O : ((toScheme B _ B.contains_terminal).obj V).Opens}
  {p : (Functor.const Iᵒᵈ).obj (O : Scheme.{u}) ⟶
    (orderDualEquivalence I).functor ⋙ W ⋙ toScheme B _ B.contains_terminal}
  (Q : Scheme.FiniteTypeApproximation
    ((orderDualEquivalence I).functor ⋙ W ⋙ toScheme B _ B.contains_terminal)
    ((toScheme B _ B.contains_terminal).obj V) O p)

/-- The stages `Vⱼ` lie in the site. -/
theorem contains_ambient (j : Q.indexTypeᵒᵈ) :
    B.Contains (Q.ambient.obj j) := by
  have := Q.locallyOfFiniteType j
  have := Q.quasiCompact j
  exact Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact (terminal.from _) B.contains_terminal

/-- The system of the schemes `Vⱼ` in the site. -/
def ambientSystem : Q.indexTypeᵒᵖ ⥤ BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal :=
  (orderDualEquivalence Q.indexType).inverse ⋙ liftDiagram Q.ambient (contains_ambient Q)

/-- The system `Wⱼ`, indexed by the stages of the extension. -/
abbrev chartSystem : Q.indexTypeᵒᵖ ⥤ BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal :=
  Q.index.monotone.functor.op ⋙ W

/-- The open immersions `Wⱼ ⟶ Vⱼ`. -/
def chartInclusion : chartSystem Q ⟶ ambientSystem Q where
  app j := homOfScheme (show (toScheme B _ B.contains_terminal).obj ((chartSystem Q).obj j) ⟶
      (toScheme B _ B.contains_terminal).obj ((ambientSystem Q).obj j) from
    Q.comparison.inv.app (OrderDual.toDual j.unop) ≫ Q.inclusion.app (OrderDual.toDual j.unop))
  naturality a b g := (toScheme B _ B.contains_terminal).map_injective (by
    rw [Functor.map_comp, Functor.map_comp, toScheme_map_homOfScheme, toScheme_map_homOfScheme]
    exact (Q.comparison.inv ≫ Q.inclusion).naturality
      ((orderDualEquivalence Q.indexType).inverse.map g))

/-- The morphism of schemes underlying `Wⱼ ⟶ Vⱼ`. -/
theorem toScheme_map_chartInclusion_app (j : Q.indexTypeᵒᵖ) :
    (toScheme B _ B.contains_terminal).map ((chartInclusion Q).app j) =
      Q.comparison.inv.app (OrderDual.toDual j.unop) ≫
        Q.inclusion.app (OrderDual.toDual j.unop) :=
  toScheme_map_homOfScheme _

/-- The projections `V ⟶ Vⱼ`. -/
def ambientProjection : (Functor.const Q.indexTypeᵒᵖ).obj V ⟶ ambientSystem Q where
  app j := homOfScheme (show (toScheme B _ B.contains_terminal).obj V ⟶
      (toScheme B _ B.contains_terminal).obj ((ambientSystem Q).obj j) from
    Q.ambientCone.app (OrderDual.toDual j.unop))
  naturality a b g := (toScheme B _ B.contains_terminal).map_injective (by
    rw [Functor.map_comp, Functor.map_comp, toScheme_map_homOfScheme, toScheme_map_homOfScheme]
    exact Q.ambientCone.naturality ((orderDualEquivalence Q.indexType).inverse.map g))

/-- The morphism of schemes underlying `V ⟶ Vⱼ`. -/
theorem toScheme_map_ambientProjection_app (j : Q.indexTypeᵒᵖ) :
    (toScheme B _ B.contains_terminal).map ((ambientProjection Q).app j) =
      Q.ambientCone.app (OrderDual.toDual j.unop) :=
  toScheme_map_homOfScheme _

/-- `V` is the limit of the schemes `Vⱼ`. -/
def isLimitAmbientProjection :
    IsLimit ((toScheme B _ B.contains_terminal).mapCone (Cone.mk V (ambientProjection Q))) :=
  (Q.ambientCone_isLimit.whiskerEquivalence (orderDualEquivalence Q.indexType).symm).ofIsoLimit
    (Cone.ext (Iso.refl _) (fun j ↦
      (Category.id_comp _).trans (toScheme_map_ambientProjection_app Q j).symm))

/-- The morphisms `Wⱼ ⟶ Vⱼ` are open immersions. -/
theorem isOpenImmersion_chartInclusion (j : Q.indexTypeᵒᵖ) :
    AlgebraicGeometry.IsOpenImmersion
      ((toScheme B _ B.contains_terminal).map ((chartInclusion Q).app j)) := by
  have := Q.inclusion_isOpenImmersion (OrderDual.toDual j.unop)
  rw [toScheme_map_chartInclusion_app]
  exact inferInstanceAs (AlgebraicGeometry.IsOpenImmersion
    (Q.comparison.inv.app (OrderDual.toDual j.unop) ≫ Q.inclusion.app (OrderDual.toDual j.unop)))

/-- The open subschemes `Wⱼ` of `Vⱼ` are the inverse images of one another. -/
theorem isPullback_chartInclusion {a b : Q.indexTypeᵒᵖ} (g : a ⟶ b) :
    IsPullback ((toScheme B _ B.contains_terminal).map ((chartSystem Q).map g))
      ((toScheme B _ B.contains_terminal).map ((chartInclusion Q).app a))
      ((toScheme B _ B.contains_terminal).map ((chartInclusion Q).app b))
      ((toScheme B _ B.contains_terminal).map ((ambientSystem Q).map g)) := by
  let g' := (orderDualEquivalence Q.indexType).inverse.map g
  rw [toScheme_map_chartInclusion_app, toScheme_map_chartInclusion_app]
  exact (Q.transition_isPullback g').of_iso (Q.comparison.app _)
    (Q.comparison.app _) (Iso.refl _) (Iso.refl _) (Q.comparison.hom.naturality _)
    ((Category.comp_id _).trans (Q.comparison.hom_inv_id_app_assoc _ _).symm)
    ((Category.comp_id _).trans (Q.comparison.hom_inv_id_app_assoc _ _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The system `Vⱼ ⊇ Wⱼ ⟶ Eⱼ` of an extension of the system `Wᵢ` and of étale morphisms
`Wᵢ ⟶ Eᵢ` with cartesian transition squares. -/
def System.ofExtension {E : Iᵒᵖ ⥤ (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
    (w : W ⋙ yoneda ⟶ E)
    (hw : ∀ i, (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal)).presheaf (w.app i))
    (hcart : ∀ {i j : Iᵒᵖ} (g : i ⟶ j),
      IsPullback (yoneda.map (W.map g)) (w.app i) (w.app j) (E.map g)) :
    System B Q.indexTypeᵒᵖ where
  base := Q.index.monotone.functor.op ⋙ E
  chart := chartSystem Q
  ambient := ambientSystem Q
  toBase := Functor.whiskerLeft Q.index.monotone.functor.op w
  incl := chartInclusion Q
  etale _ := hw _
  isOpenImmersion := isOpenImmersion_chartInclusion Q
  isPullback_base _ := hcart _
  isPullback_ambient := isPullback_chartInclusion Q
  isAffineHom_ambient g :=
    Q.transition_affine ((orderDualEquivalence Q.indexType).inverse.map g)

/-- The schemes `Vⱼ` are quasi-compact. -/
theorem compactSpace_ambientSystem (j : Q.indexTypeᵒᵖ) :
    CompactSpace ((toScheme B _ B.contains_terminal).obj ((ambientSystem Q).obj j)) :=
  (compactSpace_iff_quasiCompact _).mpr (Q.quasiCompact _)

/-- The schemes `Vⱼ` are quasi-separated. -/
theorem quasiSeparatedSpace_ambientSystem (j : Q.indexTypeᵒᵖ) :
    QuasiSeparatedSpace ((toScheme B _ B.contains_terminal).obj ((ambientSystem Q).obj j)) :=
  have : LocallyOfFiniteType
    (terminal.from ((toScheme B _ B.contains_terminal).obj ((ambientSystem Q).obj j))) :=
    Q.locallyOfFiniteType _
  quasiSeparatedSpace_of_locallyOfFiniteType_terminal _

end Extension

/-! ### The extension and the limit -/

section Limit

variable {P V : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal} (ι : P ⟶ V)
  [AlgebraicGeometry.IsOpenImmersion ((toScheme B _ B.contains_terminal).map ι)]
  (π : (Functor.const Iᵒᵖ).obj P ⟶ W)
  (Q : Scheme.FiniteTypeApproximation
    ((orderDualEquivalence I).functor ⋙ W ⋙ toScheme B _ B.contains_terminal)
    ((toScheme B _ B.contains_terminal).obj V) ((toScheme B _ B.contains_terminal).map ι).opensRange
      (opensRangeCone ι π))

/-- The projections `P ⟶ Wⱼ`. -/
def chartProjection : (Functor.const Q.indexTypeᵒᵖ).obj P ⟶ chartSystem Q where
  app j := π.app (op (Q.index j.unop))
  naturality _ _ g := π.naturality (Q.index.monotone.functor.op.map g)

/-- The projection of the image of `P` to the open part of the extension, followed by its
identification with `Wⱼ`. -/
theorem openCone_app_comp_comparison_hom_app (j : Q.indexTypeᵒᵖ) :
    Q.openCone.app (OrderDual.toDual j.unop) ≫ Q.comparison.hom.app (OrderDual.toDual j.unop) =
      ((toScheme B _ B.contains_terminal).map ι).isoOpensRange.inv ≫
        (toScheme B _ B.contains_terminal).map ((chartProjection ι π Q).app j) :=
  Q.comparison_compatibility _

/-- The square of `P`, `V`, `Wⱼ` and `Vⱼ` is cartesian. -/
theorem isPullback_ambientProjection (j : Q.indexTypeᵒᵖ) :
    IsPullback ((toScheme B _ B.contains_terminal).map ((chartProjection ι π Q).app j))
      ((toScheme B _ B.contains_terminal).map ι)
      ((toScheme B _ B.contains_terminal).map ((chartInclusion Q).app j))
      ((toScheme B _ B.contains_terminal).map ((ambientProjection Q).app j)) := by
  have hsq := isPullback_of_isLimit_of_cartesian Q.inclusion
    (fun g ↦ Q.transition_isPullback g) Q.openCone_isLimit Q.ambientCone_isLimit
    ((toScheme B _ B.contains_terminal).map ι).opensRange.ι
      (fun x ↦ (Q.inclusion_compatibility x).symm)
    (OrderDual.toDual j.unop)
  rw [toScheme_map_chartInclusion_app, toScheme_map_ambientProjection_app]
  exact hsq.of_iso ((toScheme B _ B.contains_terminal).map ι).isoOpensRange.symm
    (Q.comparison.app _) (Iso.refl _)
    (Iso.refl _)
    (openCone_app_comp_comparison_hom_app ι π Q j)
    ((Category.comp_id _).trans (Scheme.Hom.isoOpensRange_inv_comp _).symm)
    ((Category.comp_id _).trans (Q.comparison.hom_inv_id_app_assoc _ _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The projections are compatible with the open immersions `P ⟶ V` and `Wⱼ ⟶ Vⱼ`. -/
theorem comp_ambientProjection_app (j : Q.indexTypeᵒᵖ) :
    ι ≫ (ambientProjection Q).app j = (chartProjection ι π Q).app j ≫ (chartInclusion Q).app j :=
  (toScheme B _ B.contains_terminal).map_injective (by
    rw [Functor.map_comp, Functor.map_comp]
    exact (isPullback_ambientProjection ι π Q j).w.symm)

end Limit

end AlgebraicGeometry.Space.GluedEtaleQuotient

end

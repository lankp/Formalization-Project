/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjPoint/RestrictionDatum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjPoint.RestrictionIso
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjQuadruplesRestrict

/-!
# The algebras at scheme points and their restriction maps

Let `𝒜` be the graded algebra of a relative Proj situation on `X`.  The graded algebras `f^*𝒜` on
the scheme points `f` of `X`, with their restriction maps, are the data from which the functor of
quadruples `AlgebraicGeometry.Space.GradedAlgebraRestriction.functor` is built (Stacks 084A).

## Main definitions

* `AlgebraicGeometry.Space.RelativeProjSituation.gradedAlgebraPoints`: the graded algebras at the
  scheme points.
* `AlgebraicGeometry.Space.RelativeProjSituation.gradedAlgebraRestriction`: their restriction maps.

## References

* [Stacks Project, Tag 0849](https://stacks.math.columbia.edu/tag/0849)
* [Stacks Project, Tag 084A](https://stacks.math.columbia.edu/tag/084A)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

universe u

namespace AlgebraicGeometry.Space

namespace RelativeProjSituation

variable (s : RelativeProjSituation.{u, u})

/-- The graded algebras `f^*𝒜` at the scheme points `f` of `X`. -/
def gradedAlgebraPoints : GradedAlgebraPoints s.site s.base s.containsBase s.space.1 where
  algebra T f := zariskiReading T (etalePointAlgebra s.algebra T f)

variable {s}

/-- The comparison `τ^*(f^*𝒜) ⟶ f'^*𝒜`, for `f' = f ∘ τ`, as a unital homomorphism. -/
def pointComparisonUnital {T T' : BigFppfOver s.site s.base s.containsBase} (τ : T' ⟶ T)
    (f : yoneda.obj T ⟶ s.space.1) (f' : yoneda.obj T' ⟶ s.space.1) (hf : yoneda.map τ ≫ f = f') :
    SheafOfModules.GradedAlgebra.UnitalHom
      (baseAlgebra ((BigFppfOver.toScheme s.site s.base s.containsBase).map τ)
        (s.gradedAlgebraPoints.algebra T f))
      (s.gradedAlgebraPoints.algebra T' f') :=
  @SheafOfModules.GradedAlgebra.UnitalHom.ofHomOfIsIso _ _ _ _ _ _
    (pointComparison s.algebra τ f f' hf)
    (isIso_pointComparison_app s.algebra s.isQuasicoherent τ f f' hf 0)

/-- The comparison `pointComparisonUnital` is an isomorphism in each degree. -/
instance isIso_pointComparisonUnital_app {T T' : BigFppfOver s.site s.base s.containsBase}
    (τ : T' ⟶ T) (f : yoneda.obj T ⟶ s.space.1) (f' : yoneda.obj T' ⟶ s.space.1)
    (hf : yoneda.map τ ≫ f = f') (n : ℤ) : IsIso ((pointComparisonUnital τ f f' hf).app n) :=
  isIso_pointComparison_app s.algebra s.isQuasicoherent τ f f' hf n

/-- The restriction map `f'^*𝒜 ⟶ τ^*(f^*𝒜)`, for `f' = f ∘ τ`: the inverse of
`pointComparisonUnital`. -/
def pointRestrict {T T' : BigFppfOver s.site s.base s.containsBase} (τ : T' ⟶ T)
    (f : yoneda.obj T ⟶ s.space.1) (f' : yoneda.obj T' ⟶ s.space.1) (hf : yoneda.map τ ≫ f = f') :
    SheafOfModules.GradedAlgebra.UnitalHom (s.gradedAlgebraPoints.algebra T' f')
      (baseAlgebra ((BigFppfOver.toScheme s.site s.base s.containsBase).map τ)
        (s.gradedAlgebraPoints.algebra T f)) :=
  (pointComparisonUnital τ f f' hf).inverse

/-- The comparison along `τ' ≫ τ` is the composite of those along `τ` and `τ'`. -/
theorem pointComparisonUnital_comp_app {T T' T'' : BigFppfOver s.site s.base s.containsBase}
    (τ : T' ⟶ T) (τ' : T'' ⟶ T') (f : yoneda.obj T ⟶ s.space.1)
    (f' : yoneda.obj T' ⟶ s.space.1) (f'' : yoneda.obj T'' ⟶ s.space.1) (hf : yoneda.map τ ≫ f = f')
    (hf' : yoneda.map τ' ≫ f' = f'') (hf'' : yoneda.map (τ' ≫ τ) ≫ f = f'') (n : ℤ) :
    (pointComparisonUnital (τ' ≫ τ) f f'' hf'').app n =
      (Scheme.Modules.pullbackComp ((BigFppfOver.toScheme s.site s.base s.containsBase).map τ')
          ((BigFppfOver.toScheme s.site s.base s.containsBase).map τ)).inv.app _ ≫
        (Scheme.Modules.pullback ((BigFppfOver.toScheme s.site s.base s.containsBase).map τ')).map
          ((pointComparisonUnital τ f f' hf).app n) ≫ (pointComparisonUnital τ' f' f'' hf').app n :=
  pointComparison_comp_app s.algebra τ τ' f f' f'' hf hf' hf'' n

/-- Two pairs of mutually inverse morphisms cancel in the composite of the comparisons. -/
private theorem cancel_aux {X Y Z : Scheme.{u}} (g : X ⟶ Y) (g' : Y ⟶ Z) {M : Z.Modules}
    {N : Y.Modules} {P : X.Modules} (c : (Scheme.Modules.pullback g').obj M ⟶ N)
    (d : N ⟶ (Scheme.Modules.pullback g').obj M) (hcd : c ≫ d = 𝟙 _)
    (c' : (Scheme.Modules.pullback g).obj N ⟶ P) (d' : P ⟶ (Scheme.Modules.pullback g).obj N)
    (hcd' : c' ≫ d' = 𝟙 _) :
    ((Scheme.Modules.pullbackComp g g').inv.app M ≫
        (Scheme.Modules.pullback g).map c ≫ c') ≫ d' ≫ (Scheme.Modules.pullback g).map d ≫
        (Scheme.Modules.pullbackComp g g').hom.app M = 𝟙 _ := by
  simp only [Category.assoc, reassoc_of% hcd']
  rw [← Functor.map_comp_assoc, hcd]
  simp

/-- The restriction map along `τ' ≫ τ` is the composite of those along `τ` and `τ'`. -/
theorem pointRestrict_comp {T T' T'' : BigFppfOver s.site s.base s.containsBase}
    (τ : T' ⟶ T) (τ' : T'' ⟶ T') (f : yoneda.obj T ⟶ s.space.1)
    (f' : yoneda.obj T' ⟶ s.space.1) (f'' : yoneda.obj T'' ⟶ s.space.1) (hf : yoneda.map τ ≫ f = f')
    (hf' : yoneda.map τ' ≫ f' = f'') (hf'' : yoneda.map (τ' ≫ τ) ≫ f = f'') :
    pointRestrict (τ' ≫ τ) f f'' hf'' =
      (pointRestrict τ' f' f'' hf').comp
        ((baseAlgebraMapHom ((BigFppfOver.toScheme s.site s.base s.containsBase).map τ')
            (pointRestrict τ f f' hf)).comp
          (baseAlgebraCompHomOf (s.gradedAlgebraPoints.algebra T f)
            ((BigFppfOver.toScheme s.site s.base s.containsBase).map τ')
            ((BigFppfOver.toScheme s.site s.base s.containsBase).map τ)
            ((BigFppfOver.toScheme s.site s.base s.containsBase).map (τ' ≫ τ))
            ((BigFppfOver.toScheme s.site s.base s.containsBase).map_comp τ' τ).symm)) := by
  refine SheafOfModules.GradedAlgebra.UnitalHom.ext fun n ↦ ?_
  have h := pointComparisonUnital_comp_app τ τ' f f' f'' hf hf' hf'' n
  have hcan : DCAG.AlgebraicGeometry.ModuleLimits.canHom
      ((BigFppfOver.toScheme s.site s.base s.containsBase).map τ')
      ((BigFppfOver.toScheme s.site s.base s.containsBase).map τ)
      ((BigFppfOver.toScheme s.site s.base s.containsBase).map (τ' ≫ τ))
      ((BigFppfOver.toScheme s.site s.base s.containsBase).map_comp τ' τ).symm
      ((s.gradedAlgebraPoints.algebra T f).piece n) =
      (Scheme.Modules.pullbackComp ((BigFppfOver.toScheme s.site s.base s.containsBase).map τ')
          ((BigFppfOver.toScheme s.site s.base s.containsBase).map τ)).hom.app _ :=
    DCAG.AlgebraicGeometry.ModuleLimits.canHom_rfl _ _ _
  refine IsIso.inv_eq_of_hom_inv_id ?_
  simp only [SheafOfModules.GradedAlgebra.UnitalHom.comp_app,
    SheafOfModules.GradedAlgebra.UnitalHom.inverse_app, baseAlgebraMapHom_app,
    baseAlgebraCompHomOf_app, pointRestrict]
  rw [hcan, h]
  exact cancel_aux _ _ _ _
    (@IsIso.hom_inv_id _ _ _ _ _ (isIso_pointComparisonUnital_app τ f f' hf n)) _ _
    (@IsIso.hom_inv_id _ _ _ _ _ (isIso_pointComparisonUnital_app τ' f' f'' hf' n))

/-- Let `g = 𝟙`, and `c : g^*M ⟶ M` an isomorphism equal to `g^*c ≫ c` up to
`(g ≫ g)^*M ≅ g^*(g^*M)`.  Then `c` is the canonical isomorphism. -/
private theorem idem_aux {X : Scheme.{u}} (g : X ⟶ X) (hg : g = 𝟙 X) (hgg : g ≫ g = g)
    (M : X.Modules)
    (c : (Scheme.Modules.pullback g).obj M ⟶ M) [hc : IsIso c]
    (c₂ : (Scheme.Modules.pullback (g ≫ g)).obj M ⟶ M)
    (h₁ : HEq c₂ c)
    (h₂ : c₂ = (Scheme.Modules.pullbackComp g g).inv.app M ≫
      (Scheme.Modules.pullback g).map c ≫ c) :
    c = (Scheme.Modules.pullbackCongr hg).hom.app M ≫ (Scheme.Modules.pullbackId X).hom.app M := by
  subst hg
  have key : ∀ (g' : X ⟶ X) (e : g' = 𝟙 X) (d : (Scheme.Modules.pullback g').obj M ⟶ M),
      HEq d c → d = (Scheme.Modules.pullbackCongr e).hom.app M ≫ c := by
    rintro _ rfl d h
    cases eq_of_heq h
    simp [Scheme.Modules.pullbackCongr]
  replace h₁ := key _ hgg c₂ h₁
  have hcan : (Scheme.Modules.pullbackComp (𝟙 X) (𝟙 X)).hom.app M ≫ c₂ =
      (Scheme.Modules.pullbackId X).hom.app ((Scheme.Modules.pullback (𝟙 X)).obj M) ≫ c := by
    rw [h₁, ← Category.assoc, AlgebraicGeometry.pullbackComp_hom_app_comp_pullbackCongr_hom_app]
  have hc : (Scheme.Modules.pullback (𝟙 X)).map c ≫ c =
      (Scheme.Modules.pullback (𝟙 X)).map c ≫ (Scheme.Modules.pullbackId X).hom.app M := by
    have nat : (Scheme.Modules.pullback (𝟙 X)).map c ≫ (Scheme.Modules.pullbackId X).hom.app M =
        (Scheme.Modules.pullbackId X).hom.app _ ≫ c := by
      simp
    rw [nat, ← hcan, h₂, Iso.hom_inv_id_app_assoc]
  have := (cancel_epi ((Scheme.Modules.pullback (𝟙 X)).map c)).1 hc
  rw [this]
  simp [Scheme.Modules.pullbackCongr]

/-- The comparison along the identity is the canonical isomorphism. -/
theorem pointComparisonUnital_id_app (T : BigFppfOver s.site s.base s.containsBase)
    (f : yoneda.obj T ⟶ s.space.1) (n : ℤ) :
    (pointComparisonUnital (𝟙 T) f f (by simp)).app n =
      (Scheme.Modules.pullbackCongr
          ((BigFppfOver.toScheme s.site s.base s.containsBase).map_id T)).hom.app _ ≫
        (Scheme.Modules.pullbackId _).hom.app ((s.gradedAlgebraPoints.algebra T f).piece n) := by
  have hgg : (BigFppfOver.toScheme s.site s.base s.containsBase).map (𝟙 T) ≫
      (BigFppfOver.toScheme s.site s.base s.containsBase).map (𝟙 T) =
      (BigFppfOver.toScheme s.site s.base s.containsBase).map (𝟙 T) := rfl
  refine idem_aux (hc := isIso_pointComparisonUnital_app (𝟙 T) f f (by simp) n) _ _ hgg _ _
    ((pointComparisonUnital (𝟙 T ≫ 𝟙 T) f f (by simp)).app n) ?_
    (pointComparisonUnital_comp_app (𝟙 T) (𝟙 T) f f f (by simp) (by simp) (by simp) n)
  exact HEq.rfl

/-- If `d` is inverse to `c = a ≫ b`, then `d ≫ a ≫ b` is the identity. -/
private theorem inv_comp_aux {X : Scheme.{u}} {M N P : X.Modules} (d : N ⟶ M) (c : M ⟶ N)
    (hdc : d ≫ c = 𝟙 _) (a : M ⟶ P) (b : P ⟶ N) (h : c = a ≫ b) : d ≫ a ≫ b = 𝟙 _ := by
  rw [← h, hdc]

/-- The restriction map along the identity is the inverse of the canonical isomorphism. -/
theorem pointRestrict_id (T : BigFppfOver s.site s.base s.containsBase)
    (f : yoneda.obj T ⟶ s.space.1) :
    (pointRestrict (𝟙 T) f f (by simp)).comp
        ((baseAlgebraCongrHom (s.gradedAlgebraPoints.algebra T f)
            ((BigFppfOver.toScheme s.site s.base s.containsBase).map_id T)).comp
          (DCAG.Conormal.gradedPullbackId (s.gradedAlgebraPoints.algebra T f))) =
      SheafOfModules.GradedAlgebra.UnitalHom.id (s.gradedAlgebraPoints.algebra T f) := by
  refine SheafOfModules.GradedAlgebra.UnitalHom.ext fun n ↦ ?_
  simp only [SheafOfModules.GradedAlgebra.UnitalHom.comp_app,
    SheafOfModules.GradedAlgebra.UnitalHom.inverse_app, pointRestrict]
  exact inv_comp_aux _ _
    (@IsIso.inv_hom_id _ _ _ _ _ (isIso_pointComparisonUnital_app (𝟙 T) f f (by simp) n)) _ _
    (pointComparisonUnital_id_app T f n)

variable (s) in
/-- The restriction maps between the graded algebras `f^*𝒜` at the scheme points of `X`. -/
def gradedAlgebraRestriction : GradedAlgebraRestriction s.gradedAlgebraPoints where
  restrict τ f f' hf := pointRestrict τ f f' hf
  isIso_restrict_app τ f f' hf n :=
    @IsIso.inv_isIso _ _ _ _ _ (isIso_pointComparisonUnital_app τ f f' hf n)
  restrict_id T f := pointRestrict_id T f
  restrict_comp τ τ' f f' f'' hf hf' hf'' := pointRestrict_comp τ τ' f f' f'' hf hf' hf''

end RelativeProjSituation

end AlgebraicGeometry.Space

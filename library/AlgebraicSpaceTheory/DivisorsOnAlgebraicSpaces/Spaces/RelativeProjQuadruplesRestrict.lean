/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjQuadruplesRestrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.LimitsOfSchemes.RestrictSections
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjQuadruples
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.BaseChangeCompAlgebra
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.UnionAlgebraTransport
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.UnionBaseChange
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.BaseChangeInG

/-!
# The restriction of quadruples

Let `𝒜` be a graded algebra on an algebraic space `X`.  A morphism `τ : T' ⟶ T` of schemes and a
point `f : T ⟶ X` induce an isomorphism `(f ∘ τ)^*𝒜 ≅ τ^*(f^*𝒜)`, and hence a restriction map
`F(T) ⟶ F(T')`.

## Main definitions

* `AlgebraicGeometry.Space.GradedAlgebraRestriction`: restriction maps for the graded algebras on
  the scheme points of `X`.
* `AlgebraicGeometry.Space.GradedAlgebraRestriction.quadrupleRestrict`: the restriction of a
  quadruple.
* `AlgebraicGeometry.Space.GradedAlgebraRestriction.FRestrict`: the restriction map `F(T) ⟶ F(T')`.

## References

* [Stacks Project, Tag 084A](https://stacks.math.columbia.edu/tag/084A)
* [Stacks Project, Tag 01NT](https://stacks.math.columbia.edu/tag/01NT)
-/

@[expose] public noncomputable section

open CategoryTheory

open AlgebraicGeometry DCAG.RingedSpace
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### Restriction maps for graded algebras -/

/-- Restriction maps for the graded algebras `r` on the scheme points of `X`: for `f' = f ∘ τ`, an
isomorphism from the algebra at `f'` to the inverse image under `τ` of the one at `f`, compatible
with identities and composition. -/
structure GradedAlgebraRestriction (r : GradedAlgebraPoints B S hS X) where
  /-- The comparison of the algebra at `f ∘ τ` with the inverse image of the algebra at `f`. -/
  restrict {T T' : BigFppfOver B S hS} (τ : T' ⟶ T) (f : yoneda.obj T ⟶ X)
      (f' : yoneda.obj T' ⟶ X) (hf : yoneda.map τ ≫ f = f') :
    SheafOfModules.GradedAlgebra.UnitalHom (r.algebra T' f')
      (baseAlgebra ((BigFppfOver.toScheme B S hS).map τ) (r.algebra T f))
  /-- The comparison is an isomorphism in every degree. -/
  isIso_restrict_app {T T' : BigFppfOver B S hS} (τ : T' ⟶ T) (f : yoneda.obj T ⟶ X)
      (f' : yoneda.obj T' ⟶ X) (hf : yoneda.map τ ≫ f = f') (n : ℤ) :
    IsIso ((restrict τ f f' hf).app n)
  /-- The comparison along the identity is the canonical isomorphism. -/
  restrict_id (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X) :
    (restrict (𝟙 T) f f (by simp)).comp
        ((baseAlgebraCongrHom (r.algebra T f)
            ((BigFppfOver.toScheme B S hS).map_id T)).comp
          (DCAG.Conormal.gradedPullbackId (r.algebra T f))) =
      SheafOfModules.GradedAlgebra.UnitalHom.id (r.algebra T f)
  /-- The comparison along a composite is the composite of the comparisons. -/
  restrict_comp {T T' T'' : BigFppfOver B S hS} (τ : T' ⟶ T) (τ' : T'' ⟶ T')
      (f : yoneda.obj T ⟶ X) (f' : yoneda.obj T' ⟶ X) (f'' : yoneda.obj T'' ⟶ X)
      (hf : yoneda.map τ ≫ f = f') (hf' : yoneda.map τ' ≫ f' = f'')
      (hf'' : yoneda.map (τ' ≫ τ) ≫ f = f'') :
    restrict (τ' ≫ τ) f f'' hf'' =
      (restrict τ' f' f'' hf').comp
        ((baseAlgebraMapHom ((BigFppfOver.toScheme B S hS).map τ') (restrict τ f f' hf)).comp
          (baseAlgebraCompHomOf (r.algebra T f)
            ((BigFppfOver.toScheme B S hS).map τ')
            ((BigFppfOver.toScheme B S hS).map τ)
            ((BigFppfOver.toScheme B S hS).map (τ' ≫ τ))
            ((BigFppfOver.toScheme B S hS).map_comp τ' τ).symm))

namespace GradedAlgebraRestriction

variable {r : GradedAlgebraPoints B S hS X} (ρ : GradedAlgebraRestriction r)

attribute [instance] GradedAlgebraRestriction.isIso_restrict_app

/-! ### The restriction of a quadruple -/

/-- The transport of quadruples along an equality of morphisms preserves strict equivalence. -/
private theorem strictlyEquivalent_congrBase {T₀ S₀ : Scheme.{u}}
    {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S₀.toRingedSpace)} {d : ℤ}
    {g g' : T₀ ⟶ S₀} (h : g = g') {P Q : Quadruple g A d}
    (hPQ : Quadruple.StrictlyEquivalent P Q) :
    Quadruple.StrictlyEquivalent (Quadruple.congrBase h P) (Quadruple.congrBase h Q) := by
  subst h
  exact hPQ

/-- The transport of quadruples along an equality of morphisms preserves equivalence. -/
private theorem equivalent_congrBase {T₀ S₀ : Scheme.{u}}
    {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S₀.toRingedSpace)} {d d' : ℤ}
    {g g' : T₀ ⟶ S₀} (h : g = g') {P : Quadruple g A d} {Q : Quadruple g A d'}
    (hPQ : Quadruple.Equivalent P Q) :
    Quadruple.Equivalent (Quadruple.congrBase h P) (Quadruple.congrBase h Q) := by
  subst h
  exact hPQ

/-- The morphism of schemes of `τ` commutes with the identities. -/
theorem comp_id_eq_id_comp {T T' : BigFppfOver B S hS} (τ : T' ⟶ T) :
    (BigFppfOver.toScheme B S hS).map τ ≫ 𝟙 ((BigFppfOver.toScheme B S hS).obj T) =
      𝟙 ((BigFppfOver.toScheme B S hS).obj T') ≫ (BigFppfOver.toScheme B S hS).map τ := by
  rw [Category.comp_id, Category.id_comp]

/-- The restriction along `τ : T' ⟶ T` of a quadruple over `f` to one over `f' = f ∘ τ`. -/
def quadrupleRestrict {T T' : BigFppfOver B S hS} (τ : T' ⟶ T) (f : yoneda.obj T ⟶ X)
    (f' : yoneda.obj T' ⟶ X) (hf : yoneda.map τ ≫ f = f') {d : ℤ}
    (P : r.Quadruples T f d) : r.Quadruples T' f' d :=
  Quadruple.algebraTransport (ρ.restrict τ f f' hf) (ρ.isIso_restrict_app τ f f' hf)
    ((Quadruple.congrBase (comp_id_eq_id_comp τ)
      (P.pullback ((BigFppfOver.toScheme B S hS).map τ))).baseChangeDown
        ((BigFppfOver.toScheme B S hS).map τ)
        (𝟙 ((BigFppfOver.toScheme B S hS).obj T')) (r.algebra T f) d)

/-- The restriction preserves strict equivalence. -/
theorem strictlyEquivalent_quadrupleRestrict {T T' : BigFppfOver B S hS} (τ : T' ⟶ T)
    (f : yoneda.obj T ⟶ X) (f' : yoneda.obj T' ⟶ X) (hf : yoneda.map τ ≫ f = f') {d : ℤ}
    {P Q : r.Quadruples T f d} (h : Quadruple.StrictlyEquivalent P Q) :
    Quadruple.StrictlyEquivalent (ρ.quadrupleRestrict τ f f' hf P)
      (ρ.quadrupleRestrict τ f f' hf Q) := by
  refine (Quadruple.strictlyEquivalent_algebraTransport_iff _ _).mpr ?_
  refine Quadruple.strictlyEquivalent_baseChangeDown _ _ _ _ ?_
  exact strictlyEquivalent_congrBase _ (Quadruple.StrictlyEquivalent.pullback h _)

/-- The restriction preserves equivalence. -/
theorem equivalent_quadrupleRestrict {T T' : BigFppfOver B S hS} (τ : T' ⟶ T)
    (f : yoneda.obj T ⟶ X) (f' : yoneda.obj T' ⟶ X) (hf : yoneda.map τ ≫ f = f') {d d' : ℤ}
    {P : r.Quadruples T f d} {Q : r.Quadruples T f d'} (h : Quadruple.Equivalent P Q) :
    Quadruple.Equivalent (ρ.quadrupleRestrict τ f f' hf P)
      (ρ.quadrupleRestrict τ f f' hf Q) := by
  refine Quadruple.Equivalent.algebraTransport _ _ ?_
  refine Quadruple.Equivalent.baseChangeDown _ _ _ ?_
  exact equivalent_congrBase _ (Quadruple.Equivalent.pullback h _)

/-! ### The restriction map on `F` -/

/-- The restriction map from the elements of `F(T)` over `f` to those of `F(T')` over `f' = f ∘ τ`.
-/
def fibreRestrict {T T' : BigFppfOver B S hS} (τ : T' ⟶ T) (f : yoneda.obj T ⟶ X)
    (f' : yoneda.obj T' ⟶ X) (hf : yoneda.map τ ≫ f = f')
    (q : Quot (UnionRel (f := 𝟙 ((BigFppfOver.toScheme B S hS).obj T))
      (A := r.algebra T f))) :
    Quot (UnionRel (f := 𝟙 ((BigFppfOver.toScheme B S hS).obj T'))
      (A := r.algebra T' f')) :=
  Quot.lift
    (fun P : PositiveQuadruple (𝟙 ((BigFppfOver.toScheme B S hS).obj T)) (r.algebra T f) ↦
      Quot.mk _ ⟨P.1, ρ.quadrupleRestrict τ f f' hf P.2⟩)
    (fun _ _ hrel ↦ by
      cases hrel with
      | strict hs =>
        exact Quot.sound (UnionRel.strict (ρ.strictlyEquivalent_quadrupleRestrict τ f f' hf hs))
      | equivalent he =>
        exact Quot.sound
          (UnionRel.equivalent (ρ.equivalent_quadrupleRestrict τ f f' hf he)))
    q

/-- The restriction map `F(T) ⟶ F(T')` along `τ : T' ⟶ T`. -/
def FRestrict {T T' : BigFppfOver B S hS} (τ : T' ⟶ T) (ξ : r.F T) : r.F T' :=
  ⟨yoneda.map τ ≫ GradedAlgebraPoints.F.point r ξ,
    ρ.fibreRestrict τ (GradedAlgebraPoints.F.point r ξ)
      (yoneda.map τ ≫ GradedAlgebraPoints.F.point r ξ) rfl ξ.2⟩

end GradedAlgebraRestriction

end AlgebraicGeometry.Space

end

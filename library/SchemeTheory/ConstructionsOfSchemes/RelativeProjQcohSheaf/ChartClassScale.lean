/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/ChartClassScale.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.ChartClassInverse
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.PowerTransitionPullback

/-!
# The maps `F_d ⟶ F_{ad}` and the restriction to an open of the base

Let `𝒜` be a quasi-coherent graded algebra on a scheme `S`, `V` an open of `S` and `a ≥ 1`. The map
from `F_d(T)` for `𝒜|_V` to `F_d(T)` for `𝒜` commutes with the maps `F_d ⟶ F_{ad}`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.CompatibleAt.algebraTransport`,
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.CompatibleAt.baseChangeUp`: compatible
  quadruples stay compatible under a homomorphism of graded algebras and under base change.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.algebraTransport_scale`,
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.baseChangeUp_scale`: the maps `F_d ⟶ F_{ad}`
  commute with these operations.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.chartClassInv_scale`: they commute with the map
  from `F_d(T)` for `𝒜|_V` to `F_d(T)` for `𝒜`.

## References

* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NT](https://stacks.math.columbia.edu/tag/01NT)
* [Stacks Project, Tag 01NW](https://stacks.math.columbia.edu/tag/01NW)
* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Opposite
open AlgebraicGeometry DCAG.RingedSpace
open DCAG.AlgebraicGeometry.RelativeProjBridge

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

/-! ### Compatible quadruples and homomorphisms of graded algebras -/

/-- Two commutative squares give a commutative square of the composites. -/
private theorem comp_app_comp_of_comm {C : Type*} [Category C] {W W' X X' Y Y' : C}
    (c : W ⟶ X) (α : X ⟶ Y) (β : X' ⟶ Y') (κ : Y ⟶ Y') (e : X ⟶ X') (ε : W ⟶ W')
    (c' : W' ⟶ X') (hψ : α ≫ κ = e ≫ β) (hcomm : c ≫ e = ε ≫ c') :
    c ≫ α ≫ κ = ε ≫ c' ≫ β := by
  rw [hψ, ← Category.assoc, hcomm, Category.assoc]

namespace Quadruple

variable {T X : Scheme.{u}}
  {A B : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf X.toRingedSpace)}
  {d d' : ℤ} {f : T ⟶ X}

/-- The components of a homomorphism of graded algebras commute with the identification of the
pieces of equal degrees. -/
theorem unitalHom_app_comp_eqToHom (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B)
    {n m : ℤ} (h : n = m) :
    Φ.app n ≫ eqToHom (congrArg B.piece h) = eqToHom (congrArg A.piece h) ≫ Φ.app m := by
  subst h
  simp

/-- Let `P` and `Q` be quadruples for `ℬ`, compatible at `(a, a')`. The quadruples for `𝒜` given by
a homomorphism `𝒜 ⟶ ℬ` with invertible components are compatible at `(a, a')`. -/
theorem CompatibleAt.algebraTransport (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B)
    (hiso : ∀ n : ℤ, IsIso (Φ.app n)) {P : Quadruple f B d} {Q : Quadruple f B d'} {a a' : ℤ}
    (hc : CompatibleAt P Q a a') :
    CompatibleAt (Quadruple.algebraTransport Φ hiso P)
      (Quadruple.algebraTransport Φ hiso Q) a a' := by
  obtain ⟨hm, γ, hmul, hone, hψ⟩ := hc
  refine ⟨hm, γ, hmul, hone, fun p q hpq ↦ ?_⟩
  have hdeg : p * d = q * d' := hpq.degree_eq hm
  exact comp_app_comp_of_comm ((pullbackFunctor (ringedSpaceHom f)).map (Φ.app (p * d)))
    (P.twisting.app p) (Q.twisting.app q) (γ p q hpq).hom
    ((pullbackFunctor (ringedSpaceHom f)).map (eqToHom (congrArg B.piece hdeg)))
    ((pullbackFunctor (ringedSpaceHom f)).map (eqToHom (congrArg A.piece hdeg)))
    ((pullbackFunctor (ringedSpaceHom f)).map (Φ.app (q * d'))) (hψ p q hpq)
    (by rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      unitalHom_app_comp_eqToHom Φ hdeg])

/-- The map from quadruples for `d` to quadruples for `a d` commutes with a homomorphism `𝒜 ⟶ ℬ`
with invertible components, up to strict equivalence. -/
theorem strictlyEquivalent_algebraTransport_scale
    (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B) (hiso : ∀ n : ℤ, IsIso (Φ.app n))
    (P : Quadruple f B d) {a : ℤ} (ha : 0 < a) :
    StrictlyEquivalent (Quadruple.algebraTransport Φ hiso (P.scale ha))
      ((Quadruple.algebraTransport Φ hiso P).scale ha) :=
  strictlyEquivalent_of_compatibleAt_one
    ((P.compatibleAt_scale ha).algebraTransport Φ hiso)
    ((Quadruple.algebraTransport Φ hiso P).compatibleAt_scale ha)

end Quadruple

/-! ### Compatible quadruples and base change -/

namespace Quadruple

variable {S S' T : Scheme.{u}} (g : S' ⟶ S) (f' : T ⟶ S')
  (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)) {d d' : ℤ}

/-- The isomorphism of an iterated inverse image with the inverse image along the composite commutes
with the identification of the pieces of equal degrees. -/
theorem compComparison_comp_eqToHom {n m : ℤ} (h : n = m) :
    compComparison f' g (A.piece n) ≫ (pullbackFunctor (ringedSpaceHom f')).map
          (eqToHom (congrArg (baseAlgebra g A).piece h))
      = (pullbackFunctor (ringedSpaceHom (f' ≫ g))).map (eqToHom (congrArg A.piece h)) ≫
          compComparison f' g (A.piece m) := by
  subst h
  change compComparison f' g (A.piece n) ≫ (pullbackFunctor (ringedSpaceHom f')).map
        (CategoryStruct.id ((pullbackFunctor (ringedSpaceHom g)).obj (A.piece n)))
      = (pullbackFunctor (ringedSpaceHom (f' ≫ g))).map (CategoryStruct.id (A.piece n))
        ≫ compComparison f' g (A.piece n)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
    Category.id_comp]

/-- Let `P` and `Q` be quadruples for `g^*𝒜`, compatible at `(a, a')`. The quadruples for `𝒜` that
they give are compatible at `(a, a')`. -/
theorem CompatibleAt.baseChangeUp {P : Quadruple f' (baseAlgebra g A) d}
    {Q : Quadruple f' (baseAlgebra g A) d'} {a a' : ℤ} (hc : CompatibleAt P Q a a') :
    CompatibleAt (P.baseChangeUp g f' A d) (Q.baseChangeUp g f' A d') a a' := by
  obtain ⟨hm, γ, hmul, hone, hψ⟩ := hc
  refine ⟨hm, γ, hmul, hone, fun p q hpq ↦ ?_⟩
  exact comp_app_comp_of_comm (compComparison f' g (A.piece (p * d))) (P.twisting.app p)
    (Q.twisting.app q) (γ p q hpq).hom
    ((pullbackFunctor (ringedSpaceHom f')).map
      (eqToHom (congrArg (baseAlgebra g A).piece (hpq.degree_eq hm))))
    ((pullbackFunctor (ringedSpaceHom (f' ≫ g))).map
      (eqToHom (congrArg A.piece (hpq.degree_eq hm))))
    (compComparison f' g (A.piece (q * d'))) (hψ p q hpq)
    (compComparison_comp_eqToHom g f' A (hpq.degree_eq hm))

/-- The map from quadruples for `d` to quadruples for `a d` commutes with the passage from `g^*𝒜` to
`𝒜`, up to strict equivalence. -/
theorem strictlyEquivalent_baseChangeUp_scale (P : Quadruple f' (baseAlgebra g A) d) {a : ℤ}
    (ha : 0 < a) :
    StrictlyEquivalent ((P.scale ha).baseChangeUp g f' A (a * d))
      ((P.baseChangeUp g f' A d).scale ha) :=
  strictlyEquivalent_of_compatibleAt_one
    ((P.compatibleAt_scale ha).baseChangeUp g f' A)
    ((P.baseChangeUp g f' A d).compatibleAt_scale ha)

end Quadruple

/-! ### The maps on classes -/

/-- The maps `F_d ⟶ F_{ad}` commute with the map given by a homomorphism `𝒜 ⟶ ℬ` with invertible
components. -/
theorem Fd.algebraTransport_scale {T X : Scheme.{u}}
    {A B : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf X.toRingedSpace)} {d : ℤ}
    (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B) (hiso : ∀ n : ℤ, IsIso (Φ.app n))
    {a : ℤ} (ha : 0 < a) (ξ : Fd B d T) :
    Fd.algebraTransport Φ hiso (a * d) (Fd.scale ha ξ)
      = Fd.scale ha (Fd.algebraTransport Φ hiso d ξ) := by
  obtain ⟨f, q⟩ := ξ
  induction q using Quotient.ind with
  | _ P =>
    exact (Fd.mk_eq_mk_iff (Quadruple.algebraTransport Φ hiso (P.scale ha))
        ((Quadruple.algebraTransport Φ hiso P).scale ha)).mpr
      (Quadruple.strictlyEquivalent_algebraTransport_scale Φ hiso P ha)

/-- The maps `F_d ⟶ F_{ad}` commute with the bijection for the restriction and the inverse image of
`𝒜` along an open immersion. -/
theorem Fd.restrictPullbackEquiv_scale {S X : Scheme.{u}} (A : SheafGradedAlgebra S)
    (f : X ⟶ S) [IsOpenImmersion f] {d a : ℤ} (ha : 0 < a) (T : Scheme.{u})
    (ξ : Fd (situationAlgebra (A.restrict f)) d T) :
    Fd.restrictPullbackEquiv A f (a * d) T (Fd.scale ha ξ)
      = Fd.scale ha (Fd.restrictPullbackEquiv A f d T ξ) :=
  Fd.algebraTransport_scale (restrictPullbackUnitalHom A f)
    (isIso_restrictPullbackUnitalHom_app_forall A f) ha ξ

/-- The maps `F_d ⟶ F_{ad}` commute with the passage from `g^*𝒜` to `𝒜`. -/
theorem Fd.baseChangeUp_scale {S S' T : Scheme.{u}} (g : S' ⟶ S)
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)) {d a : ℤ}
    (ha : 0 < a) (ξ : Fd (baseAlgebra g A) d T) :
    Fd.baseChangeUp g A (a * d) (Fd.scale ha ξ)
      = Fd.scale ha (Fd.baseChangeUp g A d ξ) := by
  obtain ⟨f', q⟩ := ξ
  induction q using Quotient.ind with
  | _ P =>
    exact (Fd.mk_eq_mk_iff ((P.scale ha).baseChangeUp g f' A (a * d))
        ((P.baseChangeUp g f' A d).scale ha)).mpr
      (Quadruple.strictlyEquivalent_baseChangeUp_scale g f' A P ha)

/-! ### The restriction to an open -/

/-- The maps `F_d ⟶ F_{ad}` commute with the map from `F_d(T)` for the restriction `𝒜|_V` to
`F_d(T)` for `𝒜`. -/
theorem Fd.chartClassInv_scale {S : Scheme.{u}} (A : SheafGradedAlgebra S) (V : S.Opens)
    {k a : ℤ} (ha : 0 < a) {T : Scheme.{u}}
    (η : Fd (situationAlgebra (A.restrict V.ι)) k T) :
    Fd.chartClassInv A V (Fd.scale ha η) = Fd.scale ha (Fd.chartClassInv A V η) := by
  rw [Fd.chartClassInv, Fd.chartClassInv, Fd.restrictPullbackEquiv_scale A V.ι ha T η]
  exact Fd.baseChangeUp_scale V.ι (situationAlgebra A) ha _

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end

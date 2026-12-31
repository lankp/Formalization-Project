/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/UnionBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.ChartClassScale

/-!
# Base change of the functor of quadruples

Let `𝒜` be a graded algebra on a scheme `S` and `g : S' ⟶ S` a morphism. Let `F` and `F'` be the
functors of equivalence classes of quadruples of positive degree for `𝒜` and for `g^*𝒜`. The
elements of `F'(T)` correspond to the pairs of a morphism `f' : T ⟶ S'` and an element of `F(T)`
over the composite `T ⟶ S`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.F.baseChangeUp`: the map `F'(T) ⟶ F(T)`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.F.baseChangeDownQ`: the element of `F'(T)` given by
  `f'` and an element of `F(T)` over the composite.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.equivalent_baseChangeUp_iff`: quadruples
  for `g^*𝒜` are equivalent if and only if those for `𝒜` are.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.F.baseChangeUp_baseChangeDownQ`,
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.F.baseChangeDownQ_baseChangeUp`: the maps are
  inverse to each other.

## References

* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NT](https://stacks.math.columbia.edu/tag/01NT)
* [Stacks Project, Tag 01NW](https://stacks.math.columbia.edu/tag/01NW)
* [Stacks Project, Tag 01NX](https://stacks.math.columbia.edu/tag/01NX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open AlgebraicGeometry DCAG.RingedSpace

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

/-! ### Equivalent quadruples -/

namespace Quadruple

variable {S S' T : Scheme.{u}} (g : S' ⟶ S) (f' : T ⟶ S')
  (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)) {d d' : ℤ}

/-- If the composites of a square with two morphisms commute and the first is an epimorphism, then
the square commutes. -/
private theorem comp_app_comp_cancel {C : Type*} [Category C] {W W' X X' Y Y' : C}
    (c : W ⟶ X) [Epi c] (α : X ⟶ Y) (β : X' ⟶ Y') (κ : Y ⟶ Y') (e : X ⟶ X') (ε : W ⟶ W')
    (c' : W' ⟶ X') (hcomm : c ≫ e = ε ≫ c') (hup : c ≫ α ≫ κ = ε ≫ c' ≫ β) :
    α ≫ κ = e ≫ β := by
  refine (cancel_epi c).mp (hup.trans ?_)
  rw [← Category.assoc, ← hcomm, Category.assoc]

/-- Quadruples `P` and `Q` for `g^*𝒜` are compatible at `(a, a')` if and only if the quadruples for
`𝒜` that they give are. -/
theorem compatibleAt_baseChangeUp_iff {P : Quadruple f' (baseAlgebra g A) d}
    {Q : Quadruple f' (baseAlgebra g A) d'} {a a' : ℤ} :
    CompatibleAt (P.baseChangeUp g f' A d) (Q.baseChangeUp g f' A d') a a' ↔
      CompatibleAt P Q a a' := by
  refine ⟨fun hc ↦ ?_, fun hc ↦ hc.baseChangeUp g f' A⟩
  obtain ⟨hm, γ, hmul, hone, hψ⟩ := hc
  refine ⟨hm, γ, hmul, hone, fun p q hpq ↦ ?_⟩
  have hiso : IsIso (compComparison f' g (A.piece (p * d))) := isIso_compComparison f' g _
  have : Epi (compComparison f' g (A.piece (p * d))) := IsIso.epi_of_iso _
  exact comp_app_comp_cancel (compComparison f' g (A.piece (p * d))) (P.twisting.app p)
    (Q.twisting.app q) (γ p q hpq).hom
    ((pullbackFunctor (ringedSpaceHom f')).map
      (eqToHom (congrArg (baseAlgebra g A).piece (hpq.degree_eq hm))))
    ((pullbackFunctor (ringedSpaceHom (f' ≫ g))).map
      (eqToHom (congrArg A.piece (hpq.degree_eq hm))))
    (compComparison f' g (A.piece (q * d')))
    (compComparison_comp_eqToHom g f' A (hpq.degree_eq hm)) (hψ p q hpq)

/-- If quadruples for `𝒜` over the composite with `g` are compatible at `(a, a')`, then the
quadruples for `g^*𝒜` that they give are. -/
theorem CompatibleAt.baseChangeDown {P : Quadruple (f' ≫ g) A d} {Q : Quadruple (f' ≫ g) A d'}
    {a a' : ℤ} (hc : CompatibleAt P Q a a') :
    CompatibleAt (P.baseChangeDown g f' A d) (Q.baseChangeDown g f' A d') a a' := by
  refine (compatibleAt_baseChangeUp_iff g f' A).mp ?_
  rw [baseChangeUp_baseChangeDown, baseChangeUp_baseChangeDown]
  exact hc

/-- Quadruples for `g^*𝒜` are equivalent if and only if the quadruples for `𝒜` that they give
are. -/
theorem equivalent_baseChangeUp_iff {P : Quadruple f' (baseAlgebra g A) d}
    {Q : Quadruple f' (baseAlgebra g A) d'} :
    Equivalent (P.baseChangeUp g f' A d) (Q.baseChangeUp g f' A d') ↔ Equivalent P Q :=
  compatibleAt_baseChangeUp_iff g f' A

/-- Equivalent quadruples for `𝒜` over the composite with `g` give equivalent quadruples for
`g^*𝒜`. -/
theorem Equivalent.baseChangeDown {P : Quadruple (f' ≫ g) A d} {Q : Quadruple (f' ≫ g) A d'}
    (h : Equivalent P Q) :
    Equivalent (P.baseChangeDown g f' A d) (Q.baseChangeDown g f' A d') :=
  CompatibleAt.baseChangeDown g f' A h

end Quadruple

/-! ### The functor `F` -/

section FLevel

variable {S S' : Scheme.{u}} (g : S' ⟶ S)
  (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace))

/-- The map `F'(T) ⟶ F(T)` that sends the class of a quadruple for `g^*𝒜` over `f'` to the class of
the quadruple for `𝒜` over the composite of `f'` and `g`. -/
def F.baseChangeUp {T : Scheme.{u}} (ξ : F (baseAlgebra g A) T) : F A T :=
  ⟨ξ.1 ≫ g,
    Quot.lift
      (fun P : PositiveQuadruple ξ.1 (baseAlgebra g A) ↦
        Quot.mk (UnionRel (f := ξ.1 ≫ g) (A := A)) ⟨P.1, P.2.baseChangeUp g ξ.1 A P.1.1⟩)
      (fun _ _ hrel ↦ by
        cases hrel with
        | strict hs =>
            exact Quot.sound (UnionRel.strict
              ((Quadruple.strictlyEquivalent_baseChangeUp_iff g ξ.1 A _).mpr hs))
        | equivalent he =>
            exact Quot.sound (UnionRel.equivalent
              ((Quadruple.equivalent_baseChangeUp_iff g ξ.1 A).mpr he)))
      ξ.2⟩

/-- The morphism to `S` of the image is the composite with `g`. -/
@[simp] theorem F.baseChangeUp_fst {T : Scheme.{u}} (ξ : F (baseAlgebra g A) T) :
    (F.baseChangeUp g A ξ).1 = ξ.1 ≫ g := rfl

/-- The image of the class of a quadruple is the class of the quadruple for `𝒜`. -/
@[simp] theorem F.baseChangeUp_mk {T : Scheme.{u}} (f' : T ⟶ S') {d : ℤ} (hd : 0 < d)
    (P : Quadruple f' (baseAlgebra g A) d) :
    F.baseChangeUp g A (F.mk f' hd P) = F.mk (f' ≫ g) hd (P.baseChangeUp g f' A d) := rfl

/-- A morphism `f' : T ⟶ S'` and a class of quadruples for `𝒜` over the composite of `f'` and `g`
give an element of `F'(T)`. -/
def F.baseChangeDownQ {T : Scheme.{u}} (f' : T ⟶ S')
    (q : Quot (UnionRel (f := f' ≫ g) (A := A))) : F (baseAlgebra g A) T :=
  ⟨f',
    Quot.lift
      (fun P : PositiveQuadruple (f' ≫ g) A ↦
        Quot.mk (UnionRel (f := f') (A := baseAlgebra g A))
          ⟨P.1, P.2.baseChangeDown g f' A P.1.1⟩)
      (fun _ _ hrel ↦ by
        cases hrel with
        | strict hs =>
            exact Quot.sound (UnionRel.strict
              (Quadruple.strictlyEquivalent_baseChangeDown g f' A _ hs))
        | equivalent he =>
            exact Quot.sound (UnionRel.equivalent
              (Quadruple.Equivalent.baseChangeDown g f' A he)))
      q⟩

/-- The morphism to `S'` of this element is `f'`. -/
@[simp] theorem F.baseChangeDownQ_fst {T : Scheme.{u}} (f' : T ⟶ S')
    (q : Quot (UnionRel (f := f' ≫ g) (A := A))) :
    (F.baseChangeDownQ g A f' q).1 = f' := rfl

/-- The element of `F'(T)` given by `f'` and a class of quadruples for `𝒜` has this class as its
image in `F(T)`. -/
theorem F.baseChangeUp_baseChangeDownQ {T : Scheme.{u}} (f' : T ⟶ S')
    (q : Quot (UnionRel (f := f' ≫ g) (A := A))) :
    F.baseChangeUp g A (F.baseChangeDownQ g A f' q) = ⟨f' ≫ g, q⟩ := by
  induction q using Quot.ind with
  | _ P =>
      exact congrArg
        (fun R : Quadruple (f' ≫ g) A P.1.1 ↦
          (⟨f' ≫ g, Quot.mk (UnionRel (f := f' ≫ g) (A := A)) ⟨P.1, R⟩⟩ : F A T))
        (Quadruple.baseChangeUp_baseChangeDown g f' A P.1.1 P.2)

/-- An element of `F'(T)` is recovered from its morphism to `S'` and its image in `F(T)`. -/
theorem F.baseChangeDownQ_baseChangeUp {T : Scheme.{u}} (ξ : F (baseAlgebra g A) T) :
    F.baseChangeDownQ g A ξ.1 (F.baseChangeUp g A ξ).2 = ξ := by
  obtain ⟨f', q⟩ := ξ
  induction q using Quot.ind with
  | _ P =>
      exact congrArg
        (fun R : Quadruple f' (baseAlgebra g A) P.1.1 ↦
          (⟨f', Quot.mk (UnionRel (f := f') (A := baseAlgebra g A)) ⟨P.1, R⟩⟩ :
            F (baseAlgebra g A) T))
        (Quadruple.baseChangeDown_baseChangeUp g f' A P.1.1 P.2)

/-- The map `F'(T) ⟶ F(T)` is natural in `T`. -/
theorem F.baseChangeUp_pullback {T T₃ : Scheme.{u}} (k : T₃ ⟶ T)
    (ξ : F (baseAlgebra g A) T) :
    F.baseChangeUp g A (F.pullback k ξ) = F.pullback k (F.baseChangeUp g A ξ) := by
  obtain ⟨f', q⟩ := ξ
  induction q using Quot.ind with
  | _ P =>
      exact (congrArg
        (fun R : Quadruple ((k ≫ f') ≫ g) A P.1.1 ↦
          (⟨(k ≫ f') ≫ g, Quot.mk (UnionRel (f := (k ≫ f') ≫ g) (A := A)) ⟨P.1, R⟩⟩ : F A T₃))
        (Quadruple.baseChangeUp_pullback g f' A P.1.1 P.2 k)).symm

end FLevel

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end

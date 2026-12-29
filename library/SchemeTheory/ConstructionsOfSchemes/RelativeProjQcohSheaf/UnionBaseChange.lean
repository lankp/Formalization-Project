/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/UnionBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.ChartClassScale

/-!
# The base change of Tag 01NT for the union `F` of the display 01NX

Let `S` be a scheme, `𝒜` a quasi-coherent graded `𝒪_S`-algebra (Situation 01NN), and
`g : S' ⟶ S` a morphism of schemes; write `𝒜' = g^*𝒜` for the base-changed algebra
`...RelativeProjQcohSheaf.baseAlgebra`.  Tag 01NT compares the functors of quadruples of the two
situations **at a fixed degree**: `...RelativeProjQcohSheaf.Fd.isLimitBaseChangeCone` exhibits
`F'_d` as a limit of the cospan `h_{S'} ⟶ h_S ⟵ F_d`.

This file proves the same for the **union** `F = ⋃_{d ≥ 1} F_d` of the display 01NX, which the
note at `...RelativeProjQcohSheaf.Fd.isLimitBaseChangeCone` records as not proved:
`...RelativeProjQcohSheaf.F.isLimitBaseChangeCone` exhibits `F'` as a limit of the cospan
`h_{S'} ⟶ h_S ⟵ F`, and `...RelativeProjQcohSheaf.F.baseChangePullbackIso` reads that off as the
canonical isomorphism `F' ≅ h_{S'} ×_{h_S} F`.

## How

The bijection on quadruples is Tag 01NT's own, `...RelativeProjQcohSheaf.Quadruple.baseChangeUp`
and `...Quadruple.baseChangeDown`: the invertible module is untouched and `ψ` is carried across
the canonical identification `(f')^*(𝒜')^{(d)} = f^*𝒜^{(d)}`.  It preserves the degree, so the
only thing to check is that it matches the two relations `...RelativeProjQcohSheaf.UnionRel`
generates:

* inside one degree, strict equivalence — already an iff, by
  `...RelativeProjQcohSheaf.Quadruple.strictlyEquivalent_baseChangeUp_iff`;
* across degrees, the equivalence of Tag 01NW — one direction of which is already proved, as
  `...RelativeProjQcohSheaf.Quadruple.CompatibleAt.baseChangeUp`.

So the work here is the **converse** of that last one, which the library did not have.  It is
`...RelativeProjQcohSheaf.Quadruple.compatibleAt_baseChangeUp_iff`, and it is the same
cancellation that proves the fixed-degree strict-equivalence iff: the identification of Tag 01NT
is an isomorphism, so it can be cancelled off the left of the `ψ`-clause, and
`...RelativeProjQcohSheaf.Quadruple.compComparison_comp_eqToHom` moves it across the transport of
the degree.  With the iff in hand the base change descends to the quotient in both directions,
and the limit statement is assembled exactly as the fixed-degree one is.

Everything is unconditional: no positivity of the degree, no hypothesis on `g`, no
quasi-compactness of the test scheme.

## References

* [Stacks Project, Section 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NT](https://stacks.math.columbia.edu/tag/01NT)
* [Stacks Project, Tag 01NW](https://stacks.math.columbia.edu/tag/01NW)
* [Stacks Project, Tag 01NX](https://stacks.math.columbia.edu/tag/01NX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open AlgebraicGeometry DCAG.RingedSpace

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

/-! ### A comparison of Tag 01NW survives the base change in both directions -/

namespace Quadruple

variable {S S' T : Scheme.{u}} (g : S' ⟶ S) (f' : T ⟶ S')
  (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)) {d d' : ℤ}

/-- The cancellation the `ψ`-clause of a comparison needs to come back **down** across the base
change: an epimorphism cancelled off the left, with the morphism attached to the degree moved
across it.  This is the converse of the rearrangement
`...RelativeProjQcohSheaf.Quadruple.CompatibleAt.baseChangeUp` performs, and it is stated with
every object and morphism a free variable for the same reason — so that a caller can discharge
it by `exact` where two spellings of an object are equal but not syntactically so. -/
private theorem comp_app_comp_cancel {C : Type*} [Category C] {W W' X X' Y Y' : C}
    (c : W ⟶ X) [Epi c] (α : X ⟶ Y) (β : X' ⟶ Y') (κ : Y ⟶ Y') (e : X ⟶ X') (ε : W ⟶ W')
    (c' : W' ⟶ X') (hcomm : c ≫ e = ε ≫ c') (hup : c ≫ α ≫ κ = ε ≫ c' ≫ β) :
    α ≫ κ = e ≫ β := by
  refine (cancel_epi c).mp (hup.trans ?_)
  rw [← Category.assoc, ← hcomm, Category.assoc]

/-- **A comparison of [Stacks, Tag 01NW] at a common multiple of two degrees survives the base
change of [Stacks, Tag 01NT] in both directions.**

The base change leaves the invertible module of a quadruple unchanged, so a comparison on either
side is carried by *the same* family of isomorphisms of the Laurent algebras, and its
multiplicativity and unit clauses are the other side's verbatim.  Only the clause about `ψ`
moves, and it moves by an isomorphism: the identification of Tag 01NT, which
`...RelativeProjQcohSheaf.Quadruple.compComparison_comp_eqToHom` commutes with the transport of
the degree.

The `←` direction is `...RelativeProjQcohSheaf.Quadruple.CompatibleAt.baseChangeUp`; the `→`
direction is the cancellation of that identification. -/
theorem compatibleAt_baseChangeUp_iff {P : Quadruple f' (baseAlgebra g A) d}
    {Q : Quadruple f' (baseAlgebra g A) d'} {a a' : ℤ} :
    CompatibleAt (P.baseChangeUp g f' A d) (Q.baseChangeUp g f' A d') a a' ↔
      CompatibleAt P Q a a' := by
  refine ⟨fun hc => ?_, fun hc => hc.baseChangeUp g f' A⟩
  obtain ⟨hm, γ, hmul, hone, hψ⟩ := hc
  refine ⟨hm, γ, hmul, hone, fun p q hpq => ?_⟩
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

/-- **A comparison of [Stacks, Tag 01NW] survives the base change of [Stacks, Tag 01NT] in the
other direction**: it is the forward reading of
`...RelativeProjQcohSheaf.Quadruple.compatibleAt_baseChangeUp_iff` at the quadruples the base
change carries down, which it carries back up to the given ones. -/
theorem CompatibleAt.baseChangeDown {P : Quadruple (f' ≫ g) A d} {Q : Quadruple (f' ≫ g) A d'}
    {a a' : ℤ} (hc : CompatibleAt P Q a a') :
    CompatibleAt (P.baseChangeDown g f' A d) (Q.baseChangeDown g f' A d') a a' := by
  refine (compatibleAt_baseChangeUp_iff g f' A).mp ?_
  rw [baseChangeUp_baseChangeDown, baseChangeUp_baseChangeDown]
  exact hc

/-- **The equivalence of [Stacks, Section 01NS] across degrees survives the base change of
[Stacks, Tag 01NT]**, in the spelling the union's relation uses.  Equivalence *is* a comparison
at the common multiple `d d'` of the two degrees, so this is
`...RelativeProjQcohSheaf.Quadruple.compatibleAt_baseChangeUp_iff` read at `(d', d)`. -/
theorem equivalent_baseChangeUp_iff {P : Quadruple f' (baseAlgebra g A) d}
    {Q : Quadruple f' (baseAlgebra g A) d'} :
    Equivalent (P.baseChangeUp g f' A d) (Q.baseChangeUp g f' A d') ↔ Equivalent P Q :=
  compatibleAt_baseChangeUp_iff g f' A

/-- The equivalence of [Stacks, Section 01NS] across degrees survives the base change of
[Stacks, Tag 01NT] in the other direction. -/
theorem Equivalent.baseChangeDown {P : Quadruple (f' ≫ g) A d} {Q : Quadruple (f' ≫ g) A d'}
    (h : Equivalent P Q) :
    Equivalent (P.baseChangeDown g f' A d) (Q.baseChangeDown g f' A d') :=
  CompatibleAt.baseChangeDown g f' A h

end Quadruple

/-! ### The base-change map on the union `F`, and the fibre product -/

section FLevel

variable {S S' : Scheme.{u}} (g : S' ⟶ S)
  (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace))

/-- **The map `F'(T) → F(T)` of the union.** A point of `F'(T)` is a morphism `f' : T ⟶ S'`
together with the class of a quadruple of positive degree for the base-changed situation
`(S', 𝒜')`; it is sent to the morphism `g ∘ f'` together with the class of the corresponding
quadruple for `(S, 𝒜)`, which has the same degree.

It is well defined because the bijection on quadruples matches *both* relations the union's
`...RelativeProjQcohSheaf.UnionRel` generates: strict equivalence inside a degree by
`...RelativeProjQcohSheaf.Quadruple.strictlyEquivalent_baseChangeUp_iff`, and the equivalence of
Tag 01NW across degrees by
`...RelativeProjQcohSheaf.Quadruple.equivalent_baseChangeUp_iff`. -/
def F.baseChangeUp {T : Scheme.{u}} (ξ : F (baseAlgebra g A) T) : F A T :=
  ⟨ξ.1 ≫ g,
    Quot.lift
      (fun P : PositiveQuadruple ξ.1 (baseAlgebra g A) =>
        Quot.mk (UnionRel (f := ξ.1 ≫ g) (A := A)) ⟨P.1, P.2.baseChangeUp g ξ.1 A P.1.1⟩)
      (fun _ _ hrel => by
        cases hrel with
        | strict hs =>
            exact Quot.sound (UnionRel.strict
              ((Quadruple.strictlyEquivalent_baseChangeUp_iff g ξ.1 A _).mpr hs))
        | equivalent he =>
            exact Quot.sound (UnionRel.equivalent
              ((Quadruple.equivalent_baseChangeUp_iff g ξ.1 A).mpr he)))
      ξ.2⟩

/-- The morphism to `S` recorded by the image of a point of `F'(T)` is the composite with `g`. -/
@[simp] theorem F.baseChangeUp_fst {T : Scheme.{u}} (ξ : F (baseAlgebra g A) T) :
    (F.baseChangeUp g A ξ).1 = ξ.1 ≫ g := rfl

/-- The map sends the point of a quadruple to the point of the corresponding quadruple, of the
same degree. -/
@[simp] theorem F.baseChangeUp_mk {T : Scheme.{u}} (f' : T ⟶ S') {d : ℤ} (hd : 0 < d)
    (P : Quadruple f' (baseAlgebra g A) d) :
    F.baseChangeUp g A (F.mk f' hd P) = F.mk (f' ≫ g) hd (P.baseChangeUp g f' A d) := rfl

/-- **The inverse map on the union, over a fixed factorization**: the class of a quadruple of
positive degree for `(S, 𝒜)` over `g ∘ f'` gives a point of `F'(T)` over `f'`.  Well defined by
the other readings of the same two iffs, which are
`...RelativeProjQcohSheaf.Quadruple.strictlyEquivalent_baseChangeDown` and
`...RelativeProjQcohSheaf.Quadruple.Equivalent.baseChangeDown`. -/
def F.baseChangeDownQ {T : Scheme.{u}} (f' : T ⟶ S')
    (q : Quot (UnionRel (f := f' ≫ g) (A := A))) : F (baseAlgebra g A) T :=
  ⟨f',
    Quot.lift
      (fun P : PositiveQuadruple (f' ≫ g) A =>
        Quot.mk (UnionRel (f := f') (A := baseAlgebra g A))
          ⟨P.1, P.2.baseChangeDown g f' A P.1.1⟩)
      (fun _ _ hrel => by
        cases hrel with
        | strict hs =>
            exact Quot.sound (UnionRel.strict
              (Quadruple.strictlyEquivalent_baseChangeDown g f' A _ hs))
        | equivalent he =>
            exact Quot.sound (UnionRel.equivalent
              (Quadruple.Equivalent.baseChangeDown g f' A he)))
      q⟩

/-- The morphism to `S'` recorded by the inverse map is the chosen factorization. -/
@[simp] theorem F.baseChangeDownQ_fst {T : Scheme.{u}} (f' : T ⟶ S')
    (q : Quot (UnionRel (f := f' ≫ g) (A := A))) :
    (F.baseChangeDownQ g A f' q).1 = f' := rfl

/-- The two maps on the union are inverse, in one direction. -/
theorem F.baseChangeUp_baseChangeDownQ {T : Scheme.{u}} (f' : T ⟶ S')
    (q : Quot (UnionRel (f := f' ≫ g) (A := A))) :
    F.baseChangeUp g A (F.baseChangeDownQ g A f' q) = ⟨f' ≫ g, q⟩ := by
  induction q using Quot.ind with
  | _ P =>
      exact congrArg
        (fun R : Quadruple (f' ≫ g) A P.1.1 =>
          (⟨f' ≫ g, Quot.mk (UnionRel (f := f' ≫ g) (A := A)) ⟨P.1, R⟩⟩ : F A T))
        (Quadruple.baseChangeUp_baseChangeDown g f' A P.1.1 P.2)

/-- The two maps on the union are inverse, in the other direction. -/
theorem F.baseChangeDownQ_baseChangeUp {T : Scheme.{u}} (ξ : F (baseAlgebra g A) T) :
    F.baseChangeDownQ g A ξ.1 (F.baseChangeUp g A ξ).2 = ξ := by
  obtain ⟨f', q⟩ := ξ
  induction q using Quot.ind with
  | _ P =>
      exact congrArg
        (fun R : Quadruple f' (baseAlgebra g A) P.1.1 =>
          (⟨f', Quot.mk (UnionRel (f := f') (A := baseAlgebra g A)) ⟨P.1, R⟩⟩ :
            F (baseAlgebra g A) T))
        (Quadruple.baseChangeDown_baseChangeUp g f' A P.1.1 P.2)

/-- **The map `F'(T) → F(T)` commutes with the pullback along a morphism of test schemes.**
This is `...RelativeProjQcohSheaf.Quadruple.baseChangeUp_pullback` descended to the union. -/
theorem F.baseChangeUp_pullback {T T₃ : Scheme.{u}} (k : T₃ ⟶ T)
    (ξ : F (baseAlgebra g A) T) :
    F.baseChangeUp g A (F.pullback k ξ) = F.pullback k (F.baseChangeUp g A ξ) := by
  obtain ⟨f', q⟩ := ξ
  induction q using Quot.ind with
  | _ P =>
      exact (congrArg
        (fun R : Quadruple ((k ≫ f') ≫ g) A P.1.1 =>
          (⟨(k ≫ f') ≫ g, Quot.mk (UnionRel (f := (k ≫ f') ≫ g) (A := A)) ⟨P.1, R⟩⟩ : F A T₃))
        (Quadruple.baseChangeUp_pullback g f' A P.1.1 P.2 k)).symm

end FLevel

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end

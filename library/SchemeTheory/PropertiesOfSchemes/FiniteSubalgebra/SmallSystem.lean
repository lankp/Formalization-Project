/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteSubalgebra/SmallSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.FiniteSubalgebra.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasiCompactColimit.AffineCover
public import SchemeTheory.PropertiesOfSchemes.SubalgebraGeneratedByModule.Basic

/-!
# An integral sheaf of algebras is a small directed colimit of finite subalgebras

Let `A` be an integral quasi-coherent sheaf of algebras on a quasi-compact and quasi-separated
scheme.

## Main results

* `DCAG.AlgebraicGeometry.FiniteSubalgebras.exists_small_isColimit_finite`: `A` is the colimit of a
  directed system of finite quasi-coherent subalgebras with an index set in the universe of the
  scheme.
* `DCAG.AlgebraicGeometry.FiniteSubalgebras.exists_small_directed_of_upperBound`: a family in a
  preorder with upper bounds of pairs is contained in the image of a monotone map from a directed
  set of the same size.

## Implementation notes

The index set consists of formal expressions in the sections over affine opens. Finite sets of
sections do not suffice, since upper bounds of two subalgebras are given without being least.

## References

* [Stacks Project, Tag 0817](https://stacks.math.columbia.edu/tag/0817)
* [Stacks Project, Tag 02JJ](https://stacks.math.columbia.edu/tag/02JJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.RelativeSpec

universe u v

namespace DCAG.AlgebraicGeometry.FiniteSubalgebras

/-- The formal expressions in the elements of `Ω`, a base symbol and a binary operation. -/
inductive JoinExpr (Ω : Type u) : Type u
  /-- The base symbol, which makes the type of expressions nonempty. -/
  | base : JoinExpr Ω
  /-- The symbol for a generator. -/
  | gen (ω : Ω) : JoinExpr Ω
  /-- The formal join of two expressions. -/
  | join (a b : JoinExpr Ω) : JoinExpr Ω

/-- The value of a formal expression, for a value `b` of the base symbol, values `f` of the
generators and an operation `op`. -/
def JoinExpr.eval {Ω : Type u} {α : Type v} (b : α) (f : Ω → α) (op : α → α → α) :
    JoinExpr Ω → α
  | .base => b
  | .gen ω => f ω
  | .join s t => op (s.eval b f op) (t.eval b f op)

/-- Let `f : Ω → α` be a family in a preorder and `op` an operation such that `op x y` is an upper
bound of `x` and `y`. Then there is a monotone map from a nonempty directed preorder in the universe
of `Ω` to `α` whose image contains the family. -/
theorem exists_small_directed_of_upperBound {Ω : Type u} {α : Type v} [Preorder α] (b : α)
    (f : Ω → α) (op : α → α → α) (hl : ∀ x y : α, x ≤ op x y) (hr : ∀ x y : α, y ≤ op x y) :
    ∃ (I : Type u) (_ : Preorder I) (_ : Nonempty I) (_ : IsDirected I (· ≤ ·)) (e : I → α),
      Monotone e ∧ ∀ ω, ∃ i, e i = f ω :=
  let _ : Preorder (JoinExpr Ω) := Preorder.lift (JoinExpr.eval b f op)
  ⟨JoinExpr Ω, inferInstance, ⟨.base⟩, ⟨fun a c ↦ ⟨a.join c, hl _ _, hr _ _⟩⟩,
    JoinExpr.eval b f op, fun _ _ h ↦ h, fun ω ↦ ⟨.gen ω, rfl⟩⟩

variable {S : Scheme.{u}}

/-- An integral quasi-coherent sheaf of algebras on a quasi-compact and quasi-separated scheme is
the colimit of a directed system, with an index set in the universe of the scheme, of finite
quasi-coherent sheaves of algebras that map to it by monomorphisms. -/
theorem exists_small_isColimit_finite_mono [CompactSpace S] [QuasiSeparatedSpace S]
    (A : AlgebraSheaf S) (hAqc : AlgebraSheaf.IsQuasicoherent A) (hAint : A.IsIntegral) :
    ∃ (I : Type u) (_ : Preorder I) (_ : Nonempty I) (_ : IsDirected I (· ≤ ·))
      (F : I ⥤ AlgebraSheaf S) (t : F ⟶ (Functor.const I).obj A)
      (_ : IsColimit (Cocone.mk A t)),
      ∀ i, (F.obj i).IsQuasicoherent ∧ (F.obj i).IsFinite ∧ Mono (t.app i) := by
  have hfilt := isFiltered_finiteSubalgebra A hAqc hAint
  obtain ⟨B₀⟩ := IsFiltered.nonempty (C := FiniteSubalgebra A)
  choose gen sec hsec using fun ω : Σ U : S.affineOpens, A.right.obj.obj (op U.1) ↦
    (exists_finiteSubalgebra_section_iff hAint ω.2).mpr
      (SubalgebraGeneratedByModule.exists_finiteTypeSubalgebra_section A hAqc ω.1.1 ω.1.2 ω.2)
  let toFin (x : Subtype (isQuasicoherentAndFinite A)) : FiniteSubalgebra A := ⟨x.1, x.2⟩
  let up (x y : Subtype (isQuasicoherentAndFinite A)) := IsFiltered.max (toFin x) (toFin y)
  obtain ⟨I, _, _, _, e, hmono, hgen⟩ :=
    exists_small_directed_of_upperBound (Ω := Σ U : S.affineOpens, A.right.obj.obj (op U.1))
      (α := {B : Subobject A // isQuasicoherentAndFinite A B})
      ⟨B₀.obj, B₀.property⟩ (fun ω ↦ ⟨(gen ω).obj, (gen ω).property⟩)
      (fun x y ↦ ⟨(up x y).obj, (up x y).property⟩)
      (fun x y ↦ Subtype.coe_le_coe.mp (leOfHom (IsFiltered.leftToMax (toFin x) (toFin y)).hom))
      (fun x y ↦ Subtype.coe_le_coe.mp (leOfHom (IsFiltered.rightToMax (toFin x) (toFin y)).hom))
  have hsub : Monotone fun i ↦ (e i).1 := fun _ _ h ↦ Subtype.coe_le_coe.mpr (hmono h)
  have harrow (i : I) : Mono ((e i).1.arrow) := inferInstance
  obtain ⟨hcolim⟩ := DCAG.QuasiCompactColimit.nonempty_isColimit_of_sections_of_mono
    ((finiteSubalgebraCocone A).whisker
      ((isQuasicoherentAndFinite A).lift hsub.functor fun i ↦ (e i).2))
    harrow
    (fun U hU x ↦ by
      obtain ⟨i, hi⟩ := hgen ⟨⟨U, hU⟩, x⟩
      have h1 : (e i).1 = (gen ⟨⟨U, hU⟩, x⟩).obj := congrArg Subtype.val hi
      refine ⟨i, ?_⟩
      change ∃ y : ((e i).1 : AlgebraSheaf S).right.obj.obj (op U),
        (e i).1.arrow.right.hom.app (op U) y = x
      rw [h1]
      exact ⟨sec ⟨⟨U, hU⟩, x⟩, hsec ⟨⟨U, hU⟩, x⟩⟩)
  exact ⟨I, inferInstance, inferInstance, inferInstance, _, _, hcolim,
    fun i ↦ ⟨(e i).2.1, (e i).2.2, harrow i⟩⟩

/-- An integral quasi-coherent sheaf of algebras on a quasi-compact and quasi-separated scheme is
the colimit of a directed system of finite quasi-coherent sheaves of algebras, with an index set in
the universe of the scheme. -/
theorem exists_small_isColimit_finite [CompactSpace S] [QuasiSeparatedSpace S]
    (A : AlgebraSheaf S) (hAqc : AlgebraSheaf.IsQuasicoherent A) (hAint : A.IsIntegral) :
    ∃ (I : Type u) (_ : Preorder I) (_ : Nonempty I) (_ : IsDirected I (· ≤ ·))
      (F : I ⥤ AlgebraSheaf S) (t : F ⟶ (Functor.const I).obj A)
      (_ : IsColimit (Cocone.mk A t)),
      ∀ i, (F.obj i).IsQuasicoherent ∧ (F.obj i).IsFinite := by
  obtain ⟨I, _, _, _, F, t, hcolim, h⟩ := exists_small_isColimit_finite_mono A hAqc hAint
  exact ⟨I, inferInstance, inferInstance, inferInstance, F, t, hcolim,
    fun i ↦ ⟨(h i).1, (h i).2.1⟩⟩

end DCAG.AlgebraicGeometry.FiniteSubalgebras

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometrically/IrreducibleLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Preliminaries.CommutativeAlgebra.GeometricallyIrreducible.Defs
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PropertiesOfSchemes.Irreducible
public import SchemeTheory.Varieties.Geometrically.BaseChange

/-!
# Geometric irreducibility is local on an irreducible scheme

Geometric irreducibility of a scheme over a field can be tested on all nonempty affine opens, on an
affine open covering if the scheme is irreducible, or on an open covering whose members meet each
other.

## Main results

* `AlgebraicGeometry.geometricallyIrreducible_tfae_local`: four equivalent conditions for geometric
  irreducibility.

## References

* [Stacks Project, Tag 038G](https://stacks.math.columbia.edu/tag/038G)
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- The sections over an affine open `U` of a scheme over a field form a geometrically irreducible
algebra if and only if `U` is a geometrically irreducible scheme. -/
private lemma isGeometricallyIrreducible_sections_iff (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (U : X.Opens) (hU : IsAffineOpen U) :
    let : Algebra k Γ(X, U) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (by simp)).hom.toAlgebra
    Algebra.IsGeometricallyIrreducible k Γ(X, U) ↔
      GeometricallyIrreducible (U.ι ≫ f) := by
  let : Algebra k Γ(X, U) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (by simp)).hom.toAlgebra
  dsimp only [Algebra.IsGeometricallyIrreducible]
  have : MorphismProperty.RespectsIso (@GeometricallyIrreducible) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have heq : Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, U))) = hU.fromSpec ≫ f :=
    hU.SpecMap_ΓSpecIso_inv_appLE f
  rw [heq, ← hU.isoSpec_inv_ι_assoc]
  exact MorphismProperty.cancel_left_of_respectsIso
    (@GeometricallyIrreducible) hU.isoSpec.inv _

/-- A nonempty scheme over a field is irreducible if its nonempty affine opens are geometrically
irreducible. -/
private lemma irreducibleSpace_of_forall_affineOpens {k : Type u} [Field k] {X : Scheme.{u}}
    [Nonempty X] (f : X ⟶ Spec (.of k))
    (h : ∀ U : X.affineOpens, Nonempty (U : Set X) → GeometricallyIrreducible (U.1.ι ≫ f)) :
    IrreducibleSpace X := by
  apply ((Scheme.irreducibleSpace_tfae X).out 3 1).mp
  refine ⟨‹_›, fun U hU hne ↦ ?_⟩
  have := h ⟨U, hU⟩ hne
  exact GeometricallyIrreducible.irreducibleSpace_of_subsingleton (f := U.ι ≫ f)

/-- A scheme is covered by its nonempty affine opens. -/
private lemma iSup_nonempty_affineOpens_eq_top (X : Scheme.{u}) :
    ⨆ U : {U : X.affineOpens // Nonempty (U : Set X)}, U.1.1 = ⊤ := by
  rw [eq_top_iff, ← iSup_affineOpens_eq_top X]
  exact iSup_le fun U x hx ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨U, ⟨x, hx⟩⟩, hx⟩

/-- Two geometrically irreducible opens of an irreducible scheme over a field meet. -/
private lemma inf_ne_bot_of_geometricallyIrreducible {k : Type u} [Field k] {X : Scheme.{u}}
    [IrreducibleSpace X] (f : X ⟶ Spec (.of k)) (U V : X.Opens)
    [GeometricallyIrreducible (U.ι ≫ f)] [GeometricallyIrreducible (V.ι ≫ f)] : U ⊓ V ≠ ⊥ := by
  have hU : Nonempty U := (U.ι ≫ f).surjective.nonempty
  have hV : Nonempty V := (V.ι ≫ f).surjective.nonempty
  obtain ⟨x, hx⟩ := nonempty_preirreducible_inter U.2 V.2
    (Set.nonempty_coe_sort.mp hU) (Set.nonempty_coe_sort.mp hV)
  exact fun h ↦ (h ▸ hx : x ∈ (⊥ : X.Opens))

/-- A scheme over a field covered by geometrically irreducible opens that meet each other is
geometrically irreducible. -/
private lemma geometricallyIrreducible_of_iSup_eq_top {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) {I : Type u} [Nonempty I] (U : I → X.Opens)
    (hcover : ⨆ i, U i = ⊤) (hU : ∀ i, GeometricallyIrreducible ((U i).ι ≫ f))
    (hinter : ∀ i j, U i ⊓ U j ≠ ⊥) : GeometricallyIrreducible f := by
  refine ⟨fun K _ y Z fst snd hsquare ↦ ?_⟩
  have : Surjective fst :=
    MorphismProperty.of_isPullback (P := @Surjective) hsquare.flip inferInstance
  let V : I → Z.Opens := fun i ↦ fst ⁻¹ᵁ U i
  have hV (i : I) : IrreducibleSpace (V i) :=
    (hU i).geometrically_irreducibleSpace y (fst ∣_ U i) ((V i).ι ≫ snd)
      ((isPullback_morphismRestrict fst (U i)).paste_vert hsquare)
  have hVinter : Pairwise (Function.onFun (¬ Disjoint · ·) V) := by
    intro i j _ hd
    obtain ⟨x, hx⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp (hinter i j)
    obtain ⟨z, rfl⟩ := fst.surjective x
    exact hd.le_bot (show z ∈ V i ⊓ V j from hx)
  have := PreirreducibleSpace.of_isOpenCover hVinter (fst.iSup_preimage_eq_top hcover)
    fun i ↦ (hV i).toPreirreducibleSpace
  exact ⟨(hV (Classical.arbitrary I)).toNonempty.map fun x ↦ x.1⟩

/-- For a scheme `X` over a field the following are equivalent: `X` is geometrically irreducible;
`X` is nonempty and its nonempty affine opens are geometrically irreducible; `X` is irreducible and
has a covering by geometrically irreducible affine opens; `X` has a nonempty covering by
geometrically irreducible opens that meet each other. -/
@[stacks 038G "equivalent conditions"]
theorem geometricallyIrreducible_tfae_local
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    let geometricallyIrreducibleSections := fun U : X.Opens ↦
      let : Algebra k Γ(X, U) :=
        ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (by simp)).hom.toAlgebra
      Algebra.IsGeometricallyIrreducible k Γ(X, U)
    List.TFAE
      [ GeometricallyIrreducible f,
        Nonempty X ∧ ∀ U : X.affineOpens,
          Nonempty (U : Set X) → geometricallyIrreducibleSections U.1,
        IrreducibleSpace X ∧
          ∃ (I : Type u) (U : I → X.affineOpens),
            (⨆ i, (U i).1) = ⊤ ∧ ∀ i, geometricallyIrreducibleSections (U i).1,
        ∃ (I : Type u) (_ : Nonempty I) (U : I → X.Opens),
          (⨆ i, U i) = ⊤ ∧
            (∀ i, GeometricallyIrreducible ((U i).ι ≫ f)) ∧
            ∀ i j, U i ⊓ U j ≠ ⊥ ] := by
  have hsec (U : X.affineOpens) := isGeometricallyIrreducible_sections_iff k f U.1 U.2
  tfae_have 1 → 2 := by
    refine fun _ ↦ ⟨f.surjective.nonempty, fun U hU ↦ (hsec U).mpr ?_⟩
    have : Nonempty U.1 := hU
    infer_instance
  tfae_have 2 → 3 := fun ⟨_, h⟩ ↦
    ⟨irreducibleSpace_of_forall_affineOpens f fun U hU ↦ (hsec U).mp (h U hU), _, _,
      iSup_nonempty_affineOpens_eq_top X, fun U ↦ h U.1 U.2⟩
  tfae_have 3 → 4 := by
    rintro ⟨_, I, U, hcover, hU⟩
    have hg (i : I) := (hsec (U i)).mp (hU i)
    exact ⟨I, not_isEmpty_iff.mp fun _ ↦ by simp at hcover, fun i ↦ (U i).1, hcover, hg,
      fun i j ↦ inf_ne_bot_of_geometricallyIrreducible f _ _⟩
  tfae_have 4 → 1 := fun ⟨_, _, U, hcover, hU, hinter⟩ ↦
    geometricallyIrreducible_of_iSup_eq_top f U hcover hU hinter
  tfae_finish

end AlgebraicGeometry

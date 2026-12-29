/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/HigherDerivedFunctors.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.HomotopyCategory.Plus
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.Int.ConditionallyCompleteOrder
import Preliminaries.Tags.EgaSgaAttribute

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-
# Problem Description

This is Lemma 13.16.9 of the Stacks project (tag 015F), in the chapter on Derived
Categories, Section 13.16 (Higher derived functors).

Throughout, `F : A ⥤ B` is an *exact* additive functor between abelian categories
(i.e. `F` is additive and preserves both kernels and cokernels, equivalently `F`
carries short exact sequences to short exact sequences).  The functor `F` induces an
exact functor of triangulated categories `F : K(A) ⥤ K(B)` on the homotopy categories
of complexes, and likewise on the bounded-below variants `K⁺`.  Composing with the
localization functor `K(B) ⥤ D(B)` gives functors `F : K(A) ⥤ D(B)` and
`F : K⁺(A) ⥤ D⁺(B)` (Stacks, Situation 13.15.1, tag 05T4).  The right derived functor
`RF` is the right derived functor of these along the saturated multiplicative system
`Qis(A)` (resp. `Qis⁺(A)`) of quasi-isomorphisms.

The lemma asserts the following five statements for an exact functor `F`:

1. Every object of `A` is right acyclic for `F`; i.e. for every object `A` the complex
   `A[0]`, viewed in `K⁺(A)`, computes `RF : D⁺(A) ⥤ D⁺(B)`.
2. `RF : D⁺(A) ⥤ D⁺(B)` is everywhere defined.
3. `RF : D(A) ⥤ D(B)` is everywhere defined.
4. Every complex computes `RF`: for every complex `K` (bounded below in the `D⁺`
   setting, arbitrary in the `D` setting), the canonical map `F(K) ⟶ RF(K)` is an
   isomorphism in `D(B)` (resp. `D⁺(B)`).
5. `RⁱF = 0` for `i ≠ 0`, while `R⁰F ≅ F`.

The essential reason all five hold is that an exact functor `F` commutes with the
formation of cohomology, hence sends quasi-isomorphisms to quasi-isomorphisms.
Therefore the composite `F : K(A) ⥤ D(B)` already inverts `Qis(A)`, so the induced
functor `D(A) ⥤ D(B)` is itself the (everywhere defined) right derived functor, with
the canonical map `F ⟶ RF` an isomorphism on all complexes; the bounded-below
statements follow by restricting to `K⁺(A)`.

## Notes on the formalization

### General derived functor vocabulary (Stacks Definitions 1-3)

We use Mathlib's framework for derived functors of an exact functor of triangulated
categories `F : D ⥤ D'` relative to a multiplicative system `S` (Stacks Situation
13.14.1, tag 05S8).  For a localization functor `L : D ⥤ D_loc` of `S`:

- "`RF` is defined at `X`" (Stacks Definition 1, tag 05S9; the value of the
  essentially-constant ind-object `(X/S) ⥤ D'`) is
  `Functor.HasPointwiseRightDerivedFunctorAt F S X`, the existence of the pointwise
  left Kan extension of `F` along `L` at `L.obj X` — exactly the colimit over the
  comma category `X/S`.
- "`RF` is everywhere defined / `F` is right derivable" (Definition 2, tag 05SV) is
  `Functor.HasPointwiseRightDerivedFunctor F S`.
- The assembled exact functor `RF : D_loc ⥤ D'` together with the canonical
  transformation `α : F ⟶ L ⋙ RF` is recorded by `Functor.IsRightDerivedFunctor RF α S`:
  `RF` is *the* right derived functor of `F` (with respect to `α`).  This is the
  precise sense in which a chosen functor and a chosen comparison map "is the right
  derived functor".
- "`X` computes `RF`" (Definition 3, tag 05SX): `RF` is defined at `X` and the
  canonical map `F(X) ⟶ RF(X)` (the component of `α` at `X`) is an isomorphism in `D'`.

### The localized (derived) categories `D(A)`, `D⁺(A)`

- The unbounded derived category `D(A)` is `DerivedCategory A`, with the localization
  functor `DerivedCategory.Qh : K(A) ⥤ D(A)` of `Qis(A) = HomotopyCategory.quasiIso A`.
  For an exact `F`, the right derived functor `RF : D(A) ⥤ D(B)` is
  `F.mapDerivedCategory` and the canonical comparison `F ⟶ Qh ⋙ RF` is the inverse of
  the factorization isomorphism `F.mapDerivedCategoryFactorsh`.

- Mathlib has no dedicated type for the bounded-below derived category `D⁺(A)`, so we
  *construct* it as the genuine localization of `K⁺(A) = HomotopyCategory.Plus A` at
  its system of quasi-isomorphisms `Qis⁺(A) = HomotopyCategory.Plus.quasiIso A`, namely
  `DPlus A := (HomotopyCategory.Plus.quasiIso A).Localization`, with localization
  functor `QPlus A := MorphismProperty.Q (Qis⁺(A)) : K⁺(A) ⥤ D⁺(A)`.  This is a genuine
  `L.IsLocalization W`.  An exact `F` restricts to `mapPlus F : K⁺(A) ⥤ K⁺(B)` (an
  additive functor preserves bounded-below complexes), and the functor to be derived is
  `functorPlus F : K⁺(A) ⥤ D⁺(B)`, `K ↦ QPlus B (mapPlus F K)`.  Since `F` inverts
  quasi-isomorphisms, `functorPlus F` inverts `Qis⁺(A)`, so it factors (uniquely up to
  iso) through `D⁺(A)`, yielding the genuine right derived functor
  `RFPlus F : D⁺(A) ⥤ D⁺(B)` with comparison
  `canonicalPlus F : functorPlus F ⟶ QPlus A ⋙ RFPlus F`.

### Higher right derived functors (Stacks Definition 5)

`RⁱF = Hⁱ ∘ RF : A ⥤ B`, `A ↦ Hⁱ(RF(A[0]))`, encoded with `DerivedCategory.singleFunctor`
(`A[0]`) and `DerivedCategory.homologyFunctor` (`Hⁱ`).  This is degree-wise so it does
not matter whether one uses the bounded-below or unbounded `RF`; we use the unbounded
`F.mapDerivedCategory`, which agrees with `RFPlus` on single complexes.
-/

open CategoryTheory Limits

namespace DCAG.DerivedFunctor.HigherDerivedOfExact

universe v u v' u' w₂ w₁

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory A]
variable {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory B]
variable (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The chosen complex shape for cochain complexes (cohomological grading by `ℤ`). -/
abbrev shape : ComplexShape ℤ := ComplexShape.up ℤ

/-! ## The unbounded setting `K(A) ⥤ D(B)` -/

/-- The functor `F : K(A) ⥤ D(B)`, namely `F` applied termwise on the homotopy category
of complexes, followed by the localization `K(B) ⥤ D(B)` (Stacks, Situation 13.15.1,
tag 05T4).  This is the functor whose right derived functor along `Qis(A)` is `RF`. -/
noncomputable def functorKtoD : HomotopyCategory A shape ⥤ DerivedCategory B :=
  F.mapHomotopyCategory shape ⋙ DerivedCategory.Qh

/-- The multiplicative system `Qis(A)` of quasi-isomorphisms in `K(A)`, with respect to
which the localization `DerivedCategory.Qh : K(A) ⥤ D(A)` is performed. -/
abbrev qis : MorphismProperty (HomotopyCategory A shape) := HomotopyCategory.quasiIso A shape

/-- The right derived functor `RF : D(A) ⥤ D(B)` of the exact functor `F`.  For an exact
functor this is provided by `F.mapDerivedCategory`, the functor induced on derived
categories by applying `F` termwise. -/
noncomputable def RF : DerivedCategory A ⥤ DerivedCategory B := F.mapDerivedCategory

/-- The canonical natural transformation `F ⟶ RF` of Stacks Definition 2 (tag 05SV) in
the unbounded setting: for the functor `F : K(A) ⥤ D(B)` (`functorKtoD F`) and its right
derived functor `RF = F.mapDerivedCategory` relative to `Qh : K(A) ⥤ D(A)`, it is the
comparison `functorKtoD F ⟶ Qh ⋙ RF`, the inverse of the factorization isomorphism. -/
noncomputable def canonical :
    functorKtoD F ⟶ DerivedCategory.Qh ⋙ RF F :=
  (F.mapDerivedCategoryFactorsh).inv

/-! ## The bounded-below setting `K⁺(A) ⥤ D⁺(B)`

`K⁺(A) = HomotopyCategory.Plus A`.  We construct the genuine bounded-below derived
category `D⁺(A)` as the localization of `K⁺(A)` at `Qis⁺(A)`. -/

/-- **Heart of the matter (shared infrastructure).** An exact functor preserves homology
(`Functor.preservesHomologyOfExact`), hence the induced functor on homotopy categories
`F.mapHomotopyCategory shape : K(A) ⥤ K(B)` carries quasi-isomorphisms to
quasi-isomorphisms.  This single fact underlies the inverting statements for both the
unbounded and the bounded-below settings. -/
lemma mapHomotopyCategory_inverts_quasiIso :
    (HomotopyCategory.quasiIso A shape).IsInvertedBy
      (F.mapHomotopyCategory shape ⋙ DerivedCategory.Qh) := by
  -- INFORMAL ARGUMENT.
  -- A morphism `f` in `K(A)` is a quasi-isomorphism iff `Hⁿ(f)` is an isomorphism for all
  -- `n` (`HomotopyCategory.mem_quasiIso_iff`).  Since `F` is exact it preserves homology
  -- (`Functor.preservesHomologyOfExact F : F.PreservesHomology`), and the homology functor
  -- commutes with `F.mapHomotopyCategory` up to natural isomorphism, so `Hⁿ(F.map f) ≅
  -- F(Hⁿ(f))` is an isomorphism whenever `Hⁿ(f)` is.  Hence `F.mapHomotopyCategory shape`
  -- sends quasi-isos to quasi-isos, and composing with `Qh : K(B) ⥤ D(B)` (which inverts
  -- quasi-isos by construction of the derived category) sends them to isomorphisms in `D(B)`.
  -- STRATEGY HINT (formal phase).
  -- `intro X Y f hf`; rewrite `hf` with `HomotopyCategory.mem_quasiIso_iff`.  The chain-level
  -- statement is `HomologicalComplex.quasiIso_map_of_preservesHomology φ F` (needs
  -- `haveI := Functor.preservesHomologyOfExact F`).  Then `DerivedCategory.Qh` inverts
  -- quasi-isos: a `HomotopyCategory.quasiIso`-morphism becomes `IsIso` under `Qh`
  -- (`DerivedCategory.isIso_Qh_map_iff` / `DerivedCategory.Qh` is the localization at
  -- `HomotopyCategory.quasiIso`).  Equivalently use that `F.mapHomotopyCategory` preserves
  -- `HomotopyCategory.quasiIso` and `Qh.inverts (HomotopyCategory.quasiIso B shape)`.
  -- SANITY CHECK PASSED (true, non-vacuous, correctly stated; axle_disprove could not refute).
  rw [← MorphismProperty.IsInvertedBy.iff_of_iso _ F.mapDerivedCategoryFactorsh]
  exact MorphismProperty.IsInvertedBy.of_comp _ _
    (Localization.inverts DerivedCategory.Qh (HomotopyCategory.quasiIso A shape))
    F.mapDerivedCategory

/-! ## Main Statement(s) -/

/-- **Statement (3): `RF : D(A) ⥤ D(B)` is everywhere defined.**
`RF` relative to `Qis(A)` is defined at every object of `K(A)` (Stacks Definition 2,
tag 05SV), and the chosen functor `RF F = F.mapDerivedCategory`, together with its
canonical comparison `canonical F`, *is* the right derived functor of
`functorKtoD F : K(A) ⥤ D(B)` along `Qis(A)`. -/
@[stacks 015F "(3)"]
theorem everywhere_defined :
    (functorKtoD F).HasPointwiseRightDerivedFunctor (qis (A := A)) ∧
      (RF F).IsRightDerivedFunctor (canonical F) (qis (A := A)) := by
  -- INFORMAL ARGUMENT.
  -- (a) `functorKtoD F = F.mapHomotopyCategory shape ⋙ DerivedCategory.Qh` inverts `Qis(A)`
  --     by the shared lemma `mapHomotopyCategory_inverts_quasiIso F`.  A `W`-inverting
  --     functor has a pointwise right derived functor.
  -- (b) `RF F = F.mapDerivedCategory` and `canonical F = (F.mapDerivedCategoryFactorsh).inv`.
  --     The factorization `F.mapDerivedCategoryFactorsh : Qh ⋙ F.mapDerivedCategory ≅
  --     F.mapHomotopyCategory shape ⋙ Qh = functorKtoD F` is an ISO, so `canonical F` is an
  --     iso `functorKtoD F ≅ Qh ⋙ RF F`.  Since `Qh` is the localization of `K(A)` at
  --     `Qis(A)` and `functorKtoD F` inverts `Qis(A)`, the comparison being iso exhibits
  --     `RF F` as the (left Kan extension =) right derived functor.
  -- STRATEGY HINT (formal phase).
  -- `refine ⟨?_, ?_⟩`.
  -- First goal: `exact Functor.hasPointwiseRightDerivedFunctor_of_inverts _
  -- (mapHomotopyCategory_inverts_quasiIso F)`.
  -- Second goal: `canonical F` is `(F.mapDerivedCategoryFactorsh).inv`, hence
  --   `IsIso (canonical F)` (`inferInstance`/`IsIso.of_iso_inv` on `mapDerivedCategoryFactorsh`).
  --   Combined with `Qh` being
  --   `DerivedCategory.Qh.IsLocalization (HomotopyCategory.quasiIso A shape)` and `functorKtoD F`
  --   inverting `Qis(A)`, conclude `RF.IsLeftKanExtension (canonical F)`.
  --   SUB-LEMMA (shared with `everywhere_defined_plus`): "if `L` is a localization at `W`,
  --   `F` inverts `W`, and `α : F ⟶ L ⋙ RF` is an iso, then `RF.IsRightDerivedFunctor α W`".
  --   Mathlib may already package this for `mapDerivedCategory`; search
  --   `mapDerivedCategory` + `IsRightDerivedFunctor` / `isLeftKanExtension`.
  -- SANITY CHECK PASSED (plausible; standard derived-functor fact, type-aligned; 1st conjunct
  -- closes by `hasPointwiseRightDerivedFunctor_of_inverts`, 2nd is the unbounded analogue of L4).
  refine ⟨Functor.hasPointwiseRightDerivedFunctor_of_inverts _
      (mapHomotopyCategory_inverts_quasiIso F), ?_⟩
  exact (Functor.isRightDerivedFunctor_iff_of_inverts _ _
    (mapHomotopyCategory_inverts_quasiIso F)).2 (by delta canonical; infer_instance)

end DCAG.DerivedFunctor.HigherDerivedOfExact

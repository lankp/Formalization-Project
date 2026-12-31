/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/PseudoCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.Tactic.CrossRefAttribute
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Pseudo-coherent objects of the derived category of a ring

## Main definitions

* `DCAG.PseudoCoherence.IsFiniteFree`: finite free modules.
* `DCAG.PseudoCoherence.IsBoundedFiniteFree`, `DCAG.PseudoCoherence.IsBoundedAboveFiniteFree`:
  bounded, and bounded above, complexes of finite free modules.
* `DCAG.PseudoCoherence.IsPseudoCoherentFrom`: an object of `D(R)` is `m`-pseudo-coherent if it is
  approximated by a bounded complex of finite free modules in degrees `≥ m`.
* `DCAG.PseudoCoherence.IsPseudoCoherent`: an object of `D(R)` is pseudo-coherent if it is
  represented by a bounded above complex of finite free modules.
* `DCAG.PseudoCoherence.IsModulePseudoCoherentFrom`, `DCAG.PseudoCoherence.IsModulePseudoCoherent`:
  the same for a module, placed in degree `0`.

## Main results

* `DCAG.PseudoCoherence.IsPseudoCoherentFrom.shift`: `K⟦n⟧` is `(m - n)`-pseudo-coherent if `K` is
  `m`-pseudo-coherent.
* `DCAG.PseudoCoherence.IsPseudoCoherentFrom.of_iso`: invariance under isomorphisms.

## References

* [Stacks Project, Tag 064Q](https://stacks.math.columbia.edu/tag/064Q)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.PseudoCoherence

universe v u

variable {R : Type u} [Ring R]

/-- A module is *finite free* if it is finite and free. -/
def IsFiniteFree (M : ModuleCat.{v} R) : Prop :=
  Module.Finite R M ∧ Module.Free R M

/-- A complex of modules is a *bounded complex of finite free modules* if it is zero outside a
bounded interval and its terms are finite free. -/
structure IsBoundedFiniteFree (E : CochainComplex (ModuleCat.{v} R) ℤ) : Prop where
  /-- Some degree below which `E` vanishes. -/
  lowerBound : ∃ a : ℤ, E.IsStrictlyGE a
  /-- Some degree above which `E` vanishes. -/
  upperBound : ∃ b : ℤ, E.IsStrictlyLE b
  /-- Every term of `E` is a finite free `R`-module. -/
  finiteFree : ∀ i : ℤ, IsFiniteFree (E.X i)

/-- A shift of a bounded complex of finite free modules is one. -/
theorem IsBoundedFiniteFree.shift {E : CochainComplex (ModuleCat.{v} R) ℤ}
    (hE : IsBoundedFiniteFree E) (n : ℤ) : IsBoundedFiniteFree (E⟦n⟧) := by
  obtain ⟨a, _⟩ := hE.lowerBound
  obtain ⟨b, _⟩ := hE.upperBound
  exact ⟨⟨a - n, E.isStrictlyGE_shift a n _ (by ring)⟩,
    ⟨b - n, E.isStrictlyLE_shift b n _ (by ring)⟩, fun i ↦ hE.finiteFree (i + n)⟩

/-- A complex is a bounded complex of finite free modules if and only if it is zero outside some
`[a, b]` and its terms are finite free. -/
theorem isBoundedFiniteFree_iff_exists_window (E : CochainComplex (ModuleCat.{v} R) ℤ) :
    IsBoundedFiniteFree E ↔
      (∃ a b : ℤ, ∀ i : ℤ, (i < a ∨ b < i) → IsZero (E.X i)) ∧
        (∀ i : ℤ, Module.Free R (E.X i) ∧ Module.Finite R (E.X i)) := by
  refine ⟨?_, fun ⟨⟨a, b, hw⟩, hff⟩ ↦
    ⟨⟨a, (CochainComplex.isStrictlyGE_iff E a).2 fun i hi ↦ hw i (Or.inl hi)⟩,
      ⟨b, (CochainComplex.isStrictlyLE_iff E b).2 fun i hi ↦ hw i (Or.inr hi)⟩,
      fun i ↦ (hff i).symm⟩⟩
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, hff⟩
  exact ⟨⟨a, b, fun i hi ↦ hi.elim (fun h ↦ E.isZero_of_isStrictlyGE a i h)
    fun h ↦ E.isZero_of_isStrictlyLE b i h⟩, fun i ↦ (hff i).symm⟩

/-- A complex of modules is a *bounded above complex of finite free modules* if it is zero in large
degrees and its terms are finite free. -/
structure IsBoundedAboveFiniteFree (E : CochainComplex (ModuleCat.{v} R) ℤ) : Prop where
  /-- Some degree above which `E` vanishes. -/
  upperBound : ∃ b : ℤ, E.IsStrictlyLE b
  /-- Every term of `E` is a finite free `R`-module. -/
  finiteFree : ∀ i : ℤ, IsFiniteFree (E.X i)

/-- A bounded complex of finite free modules is a bounded above one. -/
theorem IsBoundedFiniteFree.isBoundedAboveFiniteFree
    {E : CochainComplex (ModuleCat.{v} R) ℤ} (hE : IsBoundedFiniteFree E) :
    IsBoundedAboveFiniteFree E :=
  ⟨hE.upperBound, hE.finiteFree⟩

variable [HasDerivedCategory (ModuleCat.{v} R)]

/-- An object `K` of `D(R)` is *`m`-pseudo-coherent* if there are a bounded complex `E` of finite
free modules and a morphism `α : E ⟶ K` in `D(R)` such that `Hⁱ(α)` is an isomorphism for `i > m`
and an epimorphism for `i = m`. -/
@[stacks 064Q "(1)", sga "6 II 2.3.2"]
def IsPseudoCoherentFrom (K : DerivedCategory (ModuleCat.{v} R)) (m : ℤ) : Prop :=
  ∃ E : CochainComplex (ModuleCat.{v} R) ℤ,
    IsBoundedFiniteFree E ∧ ∃ α : (DerivedCategory.Q).obj E ⟶ K,
      (∀ i : ℤ, m < i → IsIso ((DerivedCategory.homologyFunctor _ i).map α)) ∧
      Epi ((DerivedCategory.homologyFunctor _ m).map α)

/-- An object of `D(R)` is *pseudo-coherent* if it is represented by a bounded above complex of
finite free modules. -/
@[stacks 064Q "(2)"]
def IsPseudoCoherent (K : DerivedCategory (ModuleCat.{v} R)) : Prop :=
  ∃ E : CochainComplex (ModuleCat.{v} R) ℤ,
    IsBoundedAboveFiniteFree E ∧ Nonempty ((DerivedCategory.Q).obj E ≅ K)

/-- A module is *`m`-pseudo-coherent* if it is an `m`-pseudo-coherent object of `D(R)`, placed in
degree `0`. -/
@[stacks 064Q "(3)"]
def IsModulePseudoCoherentFrom (M : Type v) [AddCommGroup M] [Module R M] (m : ℤ) : Prop :=
  IsPseudoCoherentFrom
    ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj (ModuleCat.of R M)) m

/-- A module is *pseudo-coherent* if it is a pseudo-coherent object of `D(R)`, placed in degree
`0`. -/
@[stacks 064Q "(4)"]
def IsModulePseudoCoherent (M : Type v) [AddCommGroup M] [Module R M] : Prop :=
  IsPseudoCoherent
    ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj (ModuleCat.of R M))

/-- The cohomology of the image of `E` in `D(R)` is the cohomology of `E`. -/
noncomputable def bridgeIso (E : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj ((DerivedCategory.Q).obj E) ≅
      (HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (ComplexShape.up ℤ) i).obj E :=
  (DerivedCategory.homologyFunctorFactors (ModuleCat.{v} R) i).app E

/-- Isomorphic functors map the same morphisms to epimorphisms. -/
theorem epi_map_iff_of_natIso {C : Type*} [Category C] {D : Type*} [Category D]
    {F₁ F₂ : C ⥤ D} (e : F₁ ≅ F₂) {X Y : C} (f : X ⟶ Y) :
    Epi (F₁.map f) ↔ Epi (F₂.map f) :=
  (MorphismProperty.epimorphisms D).arrow_mk_iso_iff
    (Arrow.isoMk (e.app X) (e.app Y) (e.hom.naturality f).symm)

/-- `Hⁱ(K⟦n⟧) ≅ Hⁿ⁺ⁱ(K)`, naturally in `K`. -/
noncomputable def homologyFunctorShiftIso (n i : ℤ) :
    shiftFunctor (DerivedCategory (ModuleCat.{v} R)) n ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{v} R) i ≅
      DerivedCategory.homologyFunctor (ModuleCat.{v} R) (n + i) :=
  Functor.ShiftSequence.shiftIso
    (F := DerivedCategory.homologyFunctor (ModuleCat.{v} R) 0) n i (n + i) rfl

/-- `Hⁱ(φ⟦n⟧)` is an isomorphism if and only if `Hⁿ⁺ⁱ(φ)` is. -/
theorem isIso_homologyFunctor_map_shift_iff
    {X Y : DerivedCategory (ModuleCat.{v} R)} (φ : X ⟶ Y) (n i : ℤ) :
    IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map (φ⟦n⟧')) ↔
      IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) (n + i)).map φ) :=
  NatIso.isIso_map_iff (homologyFunctorShiftIso n i) φ

/-- `Hⁱ(φ⟦n⟧)` is an epimorphism if and only if `Hⁿ⁺ⁱ(φ)` is. -/
theorem epi_homologyFunctor_map_shift_iff
    {X Y : DerivedCategory (ModuleCat.{v} R)} (φ : X ⟶ Y) (n i : ℤ) :
    Epi ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map (φ⟦n⟧')) ↔
      Epi ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) (n + i)).map φ) :=
  epi_map_iff_of_natIso (homologyFunctorShiftIso n i) φ

/-- If `K` is `m`-pseudo-coherent, then `K⟦n⟧` is `(m - n)`-pseudo-coherent. -/
@[sga "6 I 2.5" "a), bounded clause"]
theorem IsPseudoCoherentFrom.shift {K : DerivedCategory (ModuleCat.{v} R)} {m : ℤ}
    (hK : IsPseudoCoherentFrom K m) (n : ℤ) :
    IsPseudoCoherentFrom (K⟦n⟧) (m - n) := by
  obtain ⟨E, hE, α, hiso, hepi⟩ := hK
  refine ⟨E⟦n⟧, hE.shift n, (DerivedCategory.Q.commShiftIso n).hom.app E ≫ α⟦n⟧', fun i hi ↦ ?_, ?_⟩
  · have := (isIso_homologyFunctor_map_shift_iff α n i).2 (hiso (n + i) (by lia))
    rw [CategoryTheory.Functor.map_comp]
    infer_instance
  · have := (epi_homologyFunctor_map_shift_iff α n (m - n)).2 (by rwa [add_sub_cancel])
    rw [CategoryTheory.Functor.map_comp]
    infer_instance

/-- An object isomorphic to an `m`-pseudo-coherent one is `m`-pseudo-coherent. -/
theorem IsPseudoCoherentFrom.of_iso {K K' : DerivedCategory (ModuleCat.{v} R)} {m : ℤ}
    (hK : IsPseudoCoherentFrom K m) (e : K ≅ K') :
    IsPseudoCoherentFrom K' m := by
  obtain ⟨E, hE, α, hiso, hepi⟩ := hK
  refine ⟨E, hE, α ≫ e.hom, fun i hi ↦ ?_, ?_⟩
  · have := hiso i hi
    rw [CategoryTheory.Functor.map_comp]
    infer_instance
  · rw [CategoryTheory.Functor.map_comp]
    infer_instance

end DCAG.PseudoCoherence

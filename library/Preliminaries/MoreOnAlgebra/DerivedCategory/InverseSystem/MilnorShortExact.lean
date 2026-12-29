/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/InverseSystem/MilnorShortExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DerivedCategory.Products
public import Preliminaries.DerivedCategories.HomotopyLimit
public import Preliminaries.Tags.StacksAttribute

/-!
# The Milnor short exact sequence for the cohomology of a derived limit

Let `A` be an abelian category with exact countable products and countable inverse limits, and
let `(Xₙ)` be an inverse system in `D(A)` with derived limit `K`, so that `K` sits in a
distinguished triangle `K → ∏ Xₙ → ∏ Xₙ → K⟦1⟧` whose middle map is the difference map
`1 - shift`. Its long exact cohomology sequence breaks into short exact sequences: in each degree
`r` the cohomology `Hʳ(K)` is squeezed between the cokernel of `1 - shift` on
`∏ H^{r-1}(Xₙ)` — the first derived inverse limit `R¹lim H^{r-1}(Xₙ)` — and the inverse limit
`lim Hʳ(Xₙ)`.

Two auxiliary facts about countable inverse limits come first: the limit projections form a
kernel fork of `1 - shift` on the product, and that fork is a limit. Together they identify
`lim` with `ker (1 - shift)`, which is what turns the long exact sequence into the stated short
exact sequence.

## Main definitions

* `CategoryTheory.Limits.inverseSystemLimitKernelFork`: the limit projections as a kernel fork of
  the difference map on the product.
* `CategoryTheory.Limits.inverseSystemLimitKernelForkIsLimit`: that fork is a limit, i.e. the
  inverse limit of a countable system is the kernel of `1 - shift`.

## Implementation notes

The statement is about an arbitrary `CategoryTheory.Pretriangulated.IsDerivedLimit`, so it does
not depend on any choice of right-derived inverse-limit functor. The inclusion is obtained by
descending the connecting morphism of the triangle through the cokernel of the degree-`(r-1)`
difference map, and the projection to the inverse limit is characterized by its composites with
the limit projections; both characterizations are part of the conclusion, so the maps are pinned
rather than merely asserted to exist.

This module supplies the declarations that PR901 added to the end of its own derived-limits
support file and that the corresponding conceptual module in main does not yet carry.

Two short technical lemmas about `piComparison` are restated here as `private` because they are
`private` in `Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits`, where PR901's copy of
this material sat next to them. The cleaner end state is for these three declarations to move
into that module and reuse its copies; that file is in the derived-category seam shared by
several clusters, so the move is left to the final integrator.

## References

* [The Stacks Project, Tag 07KY](https://stacks.math.columbia.edu/tag/07KY)
* [The Stacks Project, Tag 07KZ](https://stacks.math.columbia.edu/tag/07KZ)
-/

@[expose] public noncomputable section

universe w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Preadditive

/-! ### Cohomology of a derived limit -/

namespace CategoryTheory.Limits

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- The inverse-limit projections define a kernel fork of `1 - shift` on the product. -/
public noncomputable def inverseSystemLimitKernelFork (F : ℕᵒᵖ ⥤ A)
    [HasProduct fun n : ℕ => F.obj ⟨n⟩] [HasLimit F] :
    KernelFork (Pi.lift fun n : ℕ =>
      Pi.π (fun n : ℕ => F.obj ⟨n⟩) n -
        Pi.π (fun n : ℕ => F.obj ⟨n⟩) (n + 1) ≫
          F.map (homOfLE (Nat.le_succ n)).op) :=
  KernelFork.ofι (Pi.lift fun n : ℕ => limit.π F ⟨n⟩)
    (Pi.hom_ext _ _ fun n => by simp [Preadditive.comp_sub, limit.w])

/-- The inverse limit of a countable system is the kernel of `1 - shift`. -/
public noncomputable def inverseSystemLimitKernelForkIsLimit (F : ℕᵒᵖ ⥤ A)
    [HasProduct fun n : ℕ => F.obj ⟨n⟩] [HasLimit F] :
    IsLimit (inverseSystemLimitKernelFork F) := by
  let δ : (∏ᶜ fun n : ℕ => F.obj ⟨n⟩) ⟶ ∏ᶜ fun n : ℕ => F.obj ⟨n⟩ := Pi.lift fun n : ℕ =>
    Pi.π (fun n : ℕ => F.obj ⟨n⟩) n -
      Pi.π (fun n : ℕ => F.obj ⟨n⟩) (n + 1) ≫ F.map (homOfLE (Nat.le_succ n)).op
  let coneOf {W : A} (g : W ⟶ ∏ᶜ fun n : ℕ => F.obj ⟨n⟩) (hg : g ≫ δ = 0) : Cone F :=
    { pt := W
      π := NatTrans.ofOpSequence (fun n => g ≫ Pi.π _ n) (fun n => by
        have h := congrArg (fun f => f ≫ Pi.π (fun n : ℕ => F.obj ⟨n⟩) n) hg
        simp only [δ, Category.assoc, Pi.lift_comp_π, Preadditive.comp_sub, zero_comp] at h
        simpa using (sub_eq_zero.mp h)) }
  have hπ : ∀ {W : A} (g : W ⟶ ∏ᶜ fun n : ℕ => F.obj ⟨n⟩) (hg : g ≫ δ = 0) (n : ℕᵒᵖ),
      (coneOf g hg).π.app n = g ≫ Pi.π _ n.unop := fun g hg n => by
    simp [coneOf]
  have hι : Pi.lift (fun n : ℕ => limit.π F ⟨n⟩) ≫ δ = 0 :=
    Pi.hom_ext _ _ fun n => by simp [δ, Preadditive.comp_sub, limit.w]
  exact KernelFork.IsLimit.ofι _ hι (fun g hg => limit.lift F (coneOf g hg))
    (fun g hg => Pi.hom_ext _ _ fun n => by
      rw [Category.assoc, Pi.lift_comp_π, limit.lift_π, hπ g hg])
    (fun g hg m hm => limit.hom_ext fun n => by
      rw [limit.lift_π, hπ g hg, ← hm, Category.assoc, Pi.lift_comp_π])

end CategoryTheory.Limits

end

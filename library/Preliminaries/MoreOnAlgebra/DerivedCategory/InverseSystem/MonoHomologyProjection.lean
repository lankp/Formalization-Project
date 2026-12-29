/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/InverseSystem/MonoHomologyProjection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib
public import Preliminaries.Categories.EssentiallyConstant.Defs
public import Preliminaries.Categories.EssentiallyConstant.ProObject
public import Preliminaries.CohomologyOnSites.DerivedLimit.OlssonLaszloSituation
public import Preliminaries.DerivedCategories.DerivedCategory.Basic
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim

/-!
# Injectivity of the projection from a derived limit onto an eventual term

Let `K` be an inverse system indexed by `ℕᵒᵖ` in a pretriangulated category, and let `L` be a
derived limit of `K`, presented by the defining distinguished triangle
```
L ⟶ ∏ₙ Kₙ ⟶ ∏ₙ Kₙ ⟶ L[1]
```
whose second map is the usual difference `(xₙ) ↦ (xₙ - xₙ₊₁)`.  Suppose a cohomological functor
with values in abelian groups turns the transition maps of `K` into isomorphisms from some index
`N` on, in the two degrees `m - 1` and `m`.  Then that functor sends the projection `L ⟶ K_N` to
a monomorphism in degree `m`.

This is the engine behind the convergence statements for towers of truncations: Stacks 0D61 and
0D6L deduce it from the Milnor short exact sequence, and Stacks 0D62 and 0D6M use it to compare
an object of a derived category with the derived limit of its truncations from below.  The form
proved here takes neither the Milnor sequence nor the sheaf-theoretic input: it needs only the
long exact cohomology sequence of the defining triangle and the vanishing of `R¹lim` for an
eventually constant tower of abelian groups.

## Main results

* `isZero_cokernel_difference_of_eventually_iso`: the cokernel of the difference endomorphism of
  the product of an eventually constant tower of abelian groups vanishes, i.e. `R¹lim` vanishes.
* `DCAG.Cohomology.mono_projection_of_difference`: a functor preserving the product carries the
  projection onto an eventual term to a monomorphism, once it is a monomorphism on the derived
  limit and on the transition maps.

## Implementation notes

The vanishing of `R¹lim` is obtained from `Rlim.isMittagLeffler_iff_isZero_rightDerivedLim_one`
via the eventually constant pro-object machinery, rather than by exhibiting surjectivity of the
difference map by hand; the cokernel description
`Rlim.firstDerivedLimit_iso_cokernel_of_isRightDerivedFunctor` transports the conclusion back to
the explicit cokernel that the defining triangle uses.

The product occurring in the defining triangle is an honest categorical product, and the
functor is only assumed to preserve *that* product, as a limit over `Discrete ℕ`; this is what a
tower of K-injective representatives supplies in the intended applications.

## References

* [Stacks Project, Tag 0D61](https://stacks.math.columbia.edu/tag/0D61)
* [Stacks Project, Tag 0D6L](https://stacks.math.columbia.edu/tag/0D6L)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w

/-- Transition maps of a tower which are invertible from `N` on are invertible between any two
indices beyond `N`. -/
public lemma isIso_map_to_of_successive_isIso {D : Type*} [Category* D] (F : ℕᵒᵖ ⥤ D) (N : ℕ)
    (h : ∀ n, N ≤ n → IsIso (F.map (homOfLE (Nat.le_succ n)).op))
    (n : ℕ) (hn : N ≤ n) : IsIso (F.map (homOfLE hn).op) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show (homOfLE (le_refl N)).op = 𝟙 (Opposite.op N) from Subsingleton.elim _ _, F.map_id]
    infer_instance
  | succ n hn ih =>
    have := h n hn
    rw [show (homOfLE (Nat.le_succ_of_le hn)).op =
      (homOfLE (Nat.le_succ n)).op ≫ (homOfLE hn).op from Subsingleton.elim _ _, F.map_comp]
    infer_instance

/-- An eventually constant tower of abelian groups has vanishing first derived inverse limit. -/
public lemma isZero_firstDerivedLimit_of_eventually_iso
    (F : ℕᵒᵖ ⥤ AddCommGrpCat.{w}) (N : ℕ)
    (h : ∀ n, N ≤ n → IsIso (F.map (homOfLE (Nat.le_succ n)).op)) :
    IsZero (Rlim.firstDerivedLimit F) := by
  have : HasDerivedCategory Ab.{w} := HasDerivedCategory.standard _
  have : HasDerivedCategory Rlim.InvSystemAb.{w} := HasDerivedCategory.standard _
  have : (lim : Rlim.InvSystemAb.{w} ⥤ Ab.{w}).Additive :=
    Functor.additive_of_preserves_binary_products _
  have hto : F.IsEventuallyConstantTo (Opposite.op N) := by
    intro i f
    have hi := isIso_map_to_of_successive_isIso F N h i.unop (leOfHom f.unop)
    convert hi using 1
    exact congrArg F.map (Subsingleton.elim _ _)
  have hpro : CategoryTheory.EssentiallyConstantPro.IsEssentiallyConstantPro F :=
    (CategoryTheory.EssentiallyConstantPro.isEssentiallyConstantPro_iff_op F).mpr
      (CategoryTheory.isEssentiallyConstantInverseSystem_of_isEventuallyConstantTo hto)
  have hML : (F ⋙ forget Ab.{w}).IsMittagLeffler :=
    isMittagLeffler_of_isEssentiallyConstantPro F hpro
  obtain ⟨RF, α, hRF, _⟩ := Rlim.lim_hasRightDerivedFunctor_and_computations.{w}
  have hlim :=
    (Rlim.isMittagLeffler_iff_isZero_rightDerivedLim_one_and_countable_coproduct
      F RF α hRF).mp hML
  obtain ⟨e⟩ := Rlim.firstDerivedLimit_iso_cokernel_of_isRightDerivedFunctor RF α hRF F
  exact hlim.1.of_iso e.symm

/-- The explicit form of the previous lemma: the cokernel of the difference endomorphism
`(xₙ) ↦ (xₙ - xₙ₊₁)` of the product of an eventually constant tower vanishes. -/
public lemma isZero_cokernel_difference_of_eventually_iso
    (F : ℕᵒᵖ ⥤ AddCommGrpCat.{w}) (N : ℕ)
    (h : ∀ n, N ≤ n → IsIso (F.map (homOfLE (Nat.le_succ n)).op)) :
    IsZero (cokernel (Pi.lift fun n : ℕ ↦
      Pi.π (fun n : ℕ ↦ F.obj ⟨n⟩) n -
        Pi.π (fun n : ℕ ↦ F.obj ⟨n⟩) (n + 1) ≫ F.map (homOfLE (Nat.le_succ n)).op)) := by
  have hz := isZero_firstDerivedLimit_of_eventually_iso F N h
  have hd : Rlim.delta F = Pi.lift fun n : ℕ ↦
      Pi.π (fun n : ℕ ↦ F.obj ⟨n⟩) n -
        Pi.π (fun n : ℕ ↦ F.obj ⟨n⟩) (n + 1) ≫ F.map (homOfLE (Nat.le_succ n)).op := by
    apply Pi.hom_ext
    intro n
    rw [Rlim.delta_comp_π, Pi.lift_comp_π]
  rw [← hd]
  exact hz

/-- From the long exact cohomology sequence of a distinguished triangle: if an exact functor is
epimorphic on `H^{m-1}` of the second map, it is monomorphic on `H^m` of the first. -/
public theorem mono_homology_eval_of_epi {A B : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory A] [Category* B]
    [Abelian B] (E : A ⥤ B) [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
    (T : Triangle (DerivedCategory A)) (hT : T ∈ distTriang _) (m : ℤ)
    [Epi (E.map ((DerivedCategory.homologyFunctor A (m - 1)).map T.mor₂))] :
    Mono (E.map ((DerivedCategory.homologyFunctor A m).map T.mor₁)) := by
  have hd : E.map (DerivedCategory.HomologySequence.δ T (m - 1) m (by omega)) = 0 := by
    apply (cancel_epi (E.map ((DerivedCategory.homologyFunctor A (m - 1)).map T.mor₂))).1
    rw [← E.map_comp, DerivedCategory.HomologySequence.comp_δ T hT (m - 1) m (by omega),
      E.map_zero, comp_zero]
  have he := (DerivedCategory.HomologySequence.exact₁ T hT (m - 1) m (by omega)).map E
  exact (ShortComplex.exact_iff_mono _ hd).1 he

end

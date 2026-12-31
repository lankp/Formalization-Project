/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/Morphisms/Permanence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Tactic.Basify
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.Depth.FlatLocalHom
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Basic
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Preliminaries.CommutativeAlgebra.Flat.ReducedFibres
public import Preliminaries.CommutativeAlgebra.QuasiFinite.Dimension
public import Preliminaries.MoreOnAlgebra.Etale.Height
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.EtaleLocalHom

/-!
# Permanence properties of étale local homomorphisms

An étale homomorphism of Noetherian local rings leaves the invariants of the local ring unchanged:
it preserves Krull dimension and depth, and it preserves and reflects both reducedness and
Cohen-Macaulayness.

## Main results

* `RingHom.depth_eq_of_isEtaleLocalHom`: an étale local homomorphism between Noetherian local rings
  preserves depth.

## References

* [Stacks Project, Tag 025L](https://stacks.math.columbia.edu/tag/025L)
* [Stacks Project, Tag 025O](https://stacks.math.columbia.edu/tag/025O)
* [Stacks Project, Tag 025Q](https://stacks.math.columbia.edu/tag/025Q)
* [Stacks Project, Tag 039S](https://stacks.math.columbia.edu/tag/039S)
* [Stacks Project, Tag 039T](https://stacks.math.columbia.edu/tag/039T)
-/

@[expose] public section

universe u v

namespace RingHom

/-- The residue field of a local ring has depth zero over that ring. -/
private lemma depth_quotient_maximalIdeal_eq_zero
    (A : Type*) [CommRing A] [IsLocalRing A] :
    Module.depth A (IsLocalRing.maximalIdeal A)
      (A ⧸ IsLocalRing.maximalIdeal A) = 0 := by
  rw [Module.depth]
  simp only [Ideal.smul_top_eq_map, Ideal.Quotient.algebraMap_eq, Ideal.map_quotient_self,
    Submodule.restrictScalars_bot, bot_ne_top, ↓reduceIte, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, Set.mem_ofPred_eq, ENat.iSup_eq_zero, Nat.cast_eq_zero,
    List.length_eq_zero_iff, and_imp]
  intro xs hmem hreg
  cases xs with
  | nil => rfl
  | cons f t =>
      exfalso
      exact (one_ne_zero : (1 : A ⧸ IsLocalRing.maximalIdeal A) ≠ 0)
        (((RingTheory.Sequence.isRegular_cons_iff
          (A ⧸ IsLocalRing.maximalIdeal A) f t).mp hreg).1 (by
            simp [Algebra.smul_def, Ideal.Quotient.eq_zero_iff_mem,
              IsLocalRing.mem_maximalIdeal, hmem f (by simp)]))

/-- An étale local homomorphism between Noetherian local rings preserves depth. -/
@[stacks 039T]
theorem depth_eq_of_isEtaleLocalHom
    {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [IsLocalRing A] [IsLocalRing B]
    (f : A →+* B) [IsLocalHom f]
    (hf : IsEtaleLocalHom f) :
    Module.depth A (IsLocalRing.maximalIdeal A) A =
      Module.depth B (IsLocalRing.maximalIdeal B) B := by
  let : Algebra A B := f.toAlgebra
  have : Module.Flat A B := hf.1
  have : Algebra.FormallyUnramified A B := hf.2.1
  have : Algebra.EssFiniteType A B := hf.2.2
  have h := Module.depth_self_eq_depth_self_add_depth_quotient_map_maximalIdeal A B
  rw [((Algebra.FormallyUnramified.iff_map_maximalIdeal_eq
    (R := A) (S := B)).mp inferInstance).2,
    depth_quotient_maximalIdeal_eq_zero, add_zero] at h
  exact h.symm

attribute [stacks 025L "Proposition 039T of the section: for an étale homomorphism `A → B` of
Noetherian local rings, `depth(A) = depth(B)`."]
  RingHom.depth_eq_of_isEtaleLocalHom

end RingHom

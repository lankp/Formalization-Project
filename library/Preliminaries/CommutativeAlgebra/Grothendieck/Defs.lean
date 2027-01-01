/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/KTheory/Grothendieck/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Prod
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# The groups `K₀` and `K'₀` of a ring

The group `K'_0(R)` of finitely generated modules is a quotient of the free abelian group on the
modules `(Fin n → R) ⧸ N`. For an Artinian local ring the length defines a map `K'_0(R) → ℤ`. The
group `K_0(R)` of finitely generated projective modules is a quotient of the free abelian group on
these. For a local ring the rank is an isomorphism `K_0(R) ≃ ℤ`.
-/

@[expose] public section

universe u v

/-- A bundled finitely generated projective `R`-module. -/
@[sga "5 X 3.1" "partial"]
structure FGProj (R : Type u) [CommRing R] where
  /-- The underlying set of the module. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module R carrier]
  [finite : Module.Finite R carrier]
  [projective : Module.Projective R carrier]

attribute [instance] FGProj.addCommGroup FGProj.module FGProj.finite FGProj.projective

/-- Direct sum of two bundled finitely generated projective modules. -/
def FGProj.directSum {R : Type u} [CommRing R] (M N : FGProj R) : FGProj R where
  carrier := M.carrier × N.carrier

/-- The defining relations of `K_0(R)`: direct-sum additivity and isomorphism-invariance, viewed as
a subgroup of the free abelian group on `FGProj R`. -/
def K0.rels (R : Type u) [CommRing R] : AddSubgroup (FreeAbelianGroup (FGProj R)) :=
  AddSubgroup.closure
    ({x | ∃ M N : FGProj R,
        x = FreeAbelianGroup.of (M.directSum N)
          - FreeAbelianGroup.of M - FreeAbelianGroup.of N} ∪
     {x | ∃ M N : FGProj R, Nonempty (M.carrier ≃ₗ[R] N.carrier) ∧
        x = FreeAbelianGroup.of M - FreeAbelianGroup.of N})

/-- The Grothendieck group `K_0(R)` of finitely generated projective `R`-modules. -/
@[sga "6 0 3.1" "(X), special case",
  sga "6 I 6.3" "special case",
  sga "6 IV 2.2" "special case",
  sga "6 IV 2.6" "K'_naif(A', special case",
  sga "6 V 2.2" "special case",
  sga "6 V 3.9.1" "(X), special case",
  sga "6 VIII 2.5" "(X), special case",
  sga "6 X 1.2" "(X), special case"]
abbrev K0 (R : Type u) [CommRing R] : Type (u + 1) :=
  FreeAbelianGroup (FGProj R) ⧸ K0.rels R

/-- The class in `K0 R` of a finitely generated projective `R`-module. -/
@[sga "6 X 1.2" "(E), special case"]
abbrev K0.mk {R : Type u} [CommRing R] (M : FGProj R) : K0 R :=
  QuotientAddGroup.mk (FreeAbelianGroup.of M)

/-! ### Part 4: The rank map is an isomorphism -/

/-- The direct-sum generator lies in `K0.rels R`. -/
lemma K0.directSum_gen_mem_rels {R : Type u} [CommRing R] (M N : FGProj R) :
    FreeAbelianGroup.of (M.directSum N)
        - FreeAbelianGroup.of M - FreeAbelianGroup.of N ∈ K0.rels R :=
  AddSubgroup.subset_closure (Or.inl ⟨M, N, rfl⟩)

/-- The class of a direct sum is the sum of the classes. -/
lemma K0.mk_directSum_eq {R : Type u} [CommRing R] (M N : FGProj R) :
    K0.mk (M.directSum N) = K0.mk M + K0.mk N := by
  have h := (QuotientAddGroup.eq_zero_iff _).mpr (K0.directSum_gen_mem_rels M N)
  simp only [QuotientAddGroup.mk_sub, sub_sub, sub_eq_zero] at h
  exact h

/-- Two `FGProj`s with linearly equivalent carriers have equal classes in `K0 R`. -/
lemma K0.mk_eq_of_iso {R : Type u} [CommRing R] (M N : FGProj R)
    (e : M.carrier ≃ₗ[R] N.carrier) : K0.mk M = K0.mk N := by
  exact QuotientAddGroup.eq_iff_sub_mem.2
    (AddSubgroup.subset_closure (Or.inr ⟨M, N, ⟨e⟩, rfl⟩))

/-- A finite projective module with at most one element has class `0` in `K0 R`. -/
lemma K0.mk_eq_zero_of_subsingleton {R : Type u} [CommRing R] (M : FGProj R)
    [Subsingleton M.carrier] : K0.mk M = 0 := by
  have : Subsingleton (M.directSum M).carrier :=
    inferInstanceAs (Subsingleton (M.carrier × M.carrier))
  have key : K0.mk M + K0.mk M = K0.mk M := by
    rw [← K0.mk_directSum_eq M M]
    exact K0.mk_eq_of_iso _ _ (LinearEquiv.ofSubsingleton _ _)
  exact add_left_cancel (key.trans (add_zero _).symm)

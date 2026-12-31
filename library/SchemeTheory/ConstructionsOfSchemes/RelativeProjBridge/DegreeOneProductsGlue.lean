/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjBridge/DegreeOneProductsGlue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjGlobalSectionsAppTop.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeProjBridge.DegreeOneProducts

/-!
# Ring homomorphisms out of the degree-zero localization at an element of degree one

Let the graded ring of sections over `U` of a sheaf of graded algebras be generated in degree one,
and let `t` have degree one. A ring homomorphism out of the degree-zero part of its localization at
`t` is determined by its values on the ratios `m / t` with `m` of degree one.

## Main definitions

* `awayAgree`: the sections `p` of degree `k` for which two ring homomorphisms agree on `p / tᵏ`, as
  an additive subgroup.

## Main results

* `away_ringHom_ext_degree_one`: two ring homomorphisms out of the degree-zero localization at a
  section `t` of degree one, of a section ring generated in degree one, are equal if they agree on
  the ratios `m / t` with `m` of degree one.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DirectSum

namespace DCAG.AlgebraicGeometry.RelativeProjBridge

universe u

namespace SheafGradedAlgebra

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (U : S.Opens)

/-! ### Extensionality of ring maps out of the chart at a degree-one section -/

/-- The sections `p` of degree `k` for which two ring homomorphisms agree on `p / tᵏ`, as an
additive subgroup. -/
noncomputable def awayAgree {P : Type*} [CommRing P] {t : A.sectionRing U}
    (ht : t ∈ A.grading U 1)
    (φ ψ : HomogeneousLocalization.Away (A.grading U) t →+* P) (k : ℕ) :
    AddSubgroup (A.sectionRing U) where
  carrier := {p | ∃ hp : p ∈ A.grading U (k • 1),
    φ (HomogeneousLocalization.Away.mk (A.grading U) ht k p hp) =
      ψ (HomogeneousLocalization.Away.mk (A.grading U) ht k p hp)}
  zero_mem' := ⟨zero_mem _, by
    rw [DCAG.ProjGlobalSectionsAppTop.away_mk_zero (A.grading U) ht k, map_zero, map_zero]⟩
  add_mem' := by
    rintro p p' ⟨hp, hep⟩ ⟨hp', hep'⟩
    refine ⟨add_mem hp hp', ?_⟩
    rw [DCAG.ProjGlobalSectionsAppTop.away_mk_add (A.grading U) ht k hp hp', map_add, map_add,
      hep, hep']
  neg_mem' := by
    rintro p ⟨hp, hep⟩
    refine ⟨neg_mem hp, ?_⟩
    rw [DCAG.ProjGlobalSectionsAppTop.away_mk_neg (A.grading U) ht k hp, map_neg, map_neg, hep]

/-- Two ring homomorphisms out of the degree-zero localization at a section `t` of degree one, of a
section ring generated in degree one, are equal if they agree on the ratios `m / t` with `m` of
degree one. -/
theorem away_ringHom_ext_degree_one {P : Type*} [CommRing P]
    (hgen : Algebra.adjoin (A.grading U 0) (A.grading U 1 : Set (A.sectionRing U)) = ⊤)
    {t : A.sectionRing U} (ht : t ∈ A.grading U 1)
    {φ ψ : HomogeneousLocalization.Away (A.grading U) t →+* P}
    (h1 : ∀ (m : A.sectionRing U) (hm : m ∈ A.grading U 1),
      φ (HomogeneousLocalization.Away.mk (A.grading U) ht 1 m hm) =
        ψ (HomogeneousLocalization.Away.mk (A.grading U) ht 1 m hm)) :
    φ = ψ := by
  have key : ∀ k : ℕ, prodClosure A U k ≤ awayAgree A U ht φ ψ k := by
    intro k
    induction k with
    | zero =>
        rw [prodClosure_zero]
        intro a ha
        have hat : a * t ∈ A.grading U 1 :=
          mul_mem_grading' A U (show 0 + 1 = 1 from rfl) ha ht
        refine ⟨ha, ?_⟩
        rw [DCAG.ProjGlobalSectionsAppTop.away_mk_zero_eq_mk_one (A.grading U) ht ha hat]
        exact h1 (a * t) hat
    | succ k ih =>
        rw [prodClosure_succ, AddSubgroup.closure_le]
        rintro z ⟨y, hy, x, hx, rfl⟩
        obtain ⟨hyk, hey⟩ := ih hy
        have hpp : y * x ∈ A.grading U ((k + 1) • 1) :=
          mul_mem_grading' A U (by simp) hyk hx
        refine ⟨hpp, ?_⟩
        rw [DCAG.ProjGlobalSectionsAppTop.away_mk_mul (A.grading U) ht k 1 hyk hx hpp,
          map_mul, map_mul, hey, h1 x hx]
  refine DCAG.ProjGlobalSectionsAppTop.away_ringHom_ext (A.grading U) ht fun k p hp ↦ ?_
  obtain ⟨y, hpy⟩ := (mem_grading_iff A U p).1 hp
  have h2 : p ∈ prodClosure A U (k • 1) := by
    rw [← hpy]; exact mem_prodClosure_of_adjoin_eq_top A U hgen (k • 1) y
  have hk : k • (1 : ℕ) = k := by simp
  rw [hk] at h2
  obtain ⟨_, heq⟩ := key k h2
  exact heq

end SheafGradedAlgebra

end DCAG.AlgebraicGeometry.RelativeProjBridge

end

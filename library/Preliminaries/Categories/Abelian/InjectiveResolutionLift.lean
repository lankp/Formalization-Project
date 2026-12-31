/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/SpectralSpaceLimit/CohomologyOnACofilteredLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# Maps from an injective resolution to a complex of injective objects

Let $I$ be an injective resolution of $G$ and $T$ a complex of injective objects in degrees $\geq
0$.  A map $g : G \to T^0$ with $d g = 0$ extends to a map of complexes $I \to T$.

## Main definitions

* `CategoryTheory.InjectiveResolution.descToComplex`: the map $I \to T$.

## Main results

* `CategoryTheory.InjectiveResolution.ι_comp_descToComplex`: it extends $g$.
-/

@[expose] public noncomputable section

universe u v

namespace CategoryTheory.InjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] {G : C} (I : InjectiveResolution G)
  (T : CochainComplex C ℕ) (hT : ∀ n, Injective (T.X n)) (g : G ⟶ T.X 0)

/-- The object $G$ as the term in degree $0$ of the complex $G[0]$.  It is an abbreviation, so that
instances for the augmentation $G[0] \to I$ apply. -/
abbrev single₀X (G : C) : C := ((CochainComplex.single₀ C).obj G).X 0

/-- The component $I^0 \to T^0$ of `descToComplex`: an extension of $g$. -/
def descToComplexZero : I.cocomplex.X 0 ⟶ T.X 0 :=
  letI := hT 0
  Injective.factorThru (show single₀X G ⟶ T.X 0 from g) (I.ι.f 0)

/-- The map $I^0 \to T^0$ extends $g$. -/
@[reassoc]
theorem ι_comp_descToComplexZero :
    I.ι.f 0 ≫ descToComplexZero I T hT g = (show single₀X G ⟶ T.X 0 from g) :=
  have := hT 0
  Injective.comp_factorThru (show single₀X G ⟶ T.X 0 from g) (I.ι.f 0)

/-- The component $I^1 \to T^1$ of `descToComplex`. -/
def descToComplexOne (hg : g ≫ T.d 0 1 = 0) : I.cocomplex.X 1 ⟶ T.X 1 :=
  letI := hT 1
  I.exact₀.descToInjective (descToComplexZero I T hT g ≫ T.d 0 1)
    (show I.ι.f 0 ≫ descToComplexZero I T hT g ≫ T.d 0 1 = 0 by
      rw [CategoryTheory.InjectiveResolution.ι_comp_descToComplexZero_assoc]
      exact hg)

/-- The components in degrees $0$ and $1$ commute with the differentials. -/
theorem descToComplexOne_comm (hg : g ≫ T.d 0 1 = 0) :
    descToComplexZero I T hT g ≫ T.d 0 1 =
      I.cocomplex.d 0 1 ≫ descToComplexOne I T hT g hg :=
  have := hT 1
  (I.exact₀.comp_descToInjective _ _).symm

/-- The map of complexes $I \to T$ which extends a map $g : G \to T^0$ with $d g = 0$, for an
injective resolution $I$ of $G$ and a complex $T$ of injective objects. -/
def descToComplex (hg : g ≫ T.d 0 1 = 0) : I.cocomplex ⟶ T :=
  CochainComplex.mkHom _ _ (descToComplexZero I T hT g) (descToComplexOne I T hT g hg)
    (descToComplexOne_comm I T hT g hg)
    (fun n p ↦
      letI := hT (n + 2)
      have hp : I.cocomplex.d n (n + 1) ≫ p.2.1 ≫ T.d (n + 1) (n + 2) = 0 := by
        rw [← Category.assoc, ← p.2.2, Category.assoc, HomologicalComplex.d_comp_d,
          Limits.comp_zero]
      ⟨(I.exact_succ n).descToInjective (p.2.1 ≫ T.d (n + 1) (n + 2)) hp,
        ((I.exact_succ n).comp_descToInjective _ hp).symm⟩)

/-- The map of complexes `descToComplex` extends $g$. -/
@[reassoc]
theorem ι_comp_descToComplex (hg : g ≫ T.d 0 1 = 0) :
    I.ι.f 0 ≫ (descToComplex I T hT g hg).f 0 = (show single₀X G ⟶ T.X 0 from g) :=
  ι_comp_descToComplexZero I T hT g

end CategoryTheory.InjectiveResolution

end

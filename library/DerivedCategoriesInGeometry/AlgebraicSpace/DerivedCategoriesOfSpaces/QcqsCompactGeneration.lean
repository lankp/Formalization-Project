/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CompactGeneration/QcqsCompactGeneration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.GenerationStep

/-!
# Compact generation of `D_QCoh` of a quasi-compact quasi-separated algebraic space

For a quasi-compact and quasi-separated algebraic space `X`, one compact object generates
`D_QCoh(𝒪_X)`.  Hence `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)` has a right adjoint for every morphism
`f : X ⟶ Y` of such spaces.

## Main results

* `AlgebraicGeometry.Space.exists_isCompactObject_isWeakTriangulatedGenerator_of_qcqs`
* `AlgebraicGeometry.Space.exists_isTriangulated_rightAdjoint_quasicoherentDerivedPushforward`,
  `AlgebraicGeometry.Space.isLeftAdjoint_quasicoherentDerivedPushforward`

## References

* [Stacks Project, Tag 09IY](https://stacks.math.columbia.edu/tag/09IY)
* [Stacks Project, Tag 0E55](https://stacks.math.columbia.edu/tag/0E55)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Pretriangulated

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [-instance] CategoryTheory.Limits.Types.instHasPushoutsType in
/-- Let `X` be a quasi-compact and quasi-separated algebraic space.  There is a compact object `G`
of `D_QCoh(𝒪_X)` such that an object `E` with `Hom(G[n], E) = 0` for all `n` is zero.  See [Stacks,
Tag 09IY]. -/
theorem exists_isCompactObject_isWeakTriangulatedGenerator_of_qcqs (X : AlgebraicSpaces B S hS)
    (hqc : IsQuasiCompactSpace B S hS X.1) (hqs : IsAbsolutelyQuasiSeparated B S hS X.1) :
    ∃ G : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2,
      IsCompactObject.{u} G ∧ (ObjectProperty.singleton G).IsWeakTriangulatedGenerator :=
  qcqs_induction_on_self B S hS X hqc hqs
    (fun Z _ ↦ ∀ hZ' : IsAlgebraicSpace B S hS Z,
      ∃ G : QuasicoherentDerivedCategory.{u, u} B S hS Z hZ',
        IsCompactObject.{u} G ∧ (ObjectProperty.singleton G).IsWeakTriangulatedGenerator)
    (fun V hV hZ' ↦ ⟨_, isCompactObject_and_isWeakTriangulatedGenerator_unitQuasicoherent
      (hX := hZ') hV⟩)
    (fun _ _ _ _ _ hsq _ hWqs hUqc hVa hPU _ _ _ ↦ by
      obtain ⟨G, hGc, hG⟩ := hPU hsq.isOpenSubspace.1
      exact exists_compact_generator_of_eds hsq hVa hUqc hWqs G hGc hG)
    X.2

variable {B S hS}

/-- Let `f : X ⟶ Y` be a morphism of quasi-compact and quasi-separated algebraic spaces over `S`.
Then `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)` has a right adjoint `a` that commutes with the shift such
that the adjunction is triangulated. -/
theorem exists_isTriangulated_rightAdjoint_quasicoherentDerivedPushforward
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS Y.1) :
    ∃ (a : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2 ⥤
        QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
      (adj : quasicoherentDerivedPushforward B S hS f
        (isQuasiCompact_of_isQuasiCompactSpace B S hS Y.2 hYqs hXqc f.hom)
        (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X.2 hXqs f.hom) ⊣ a)
      (_ : a.CommShift ℤ), adj.IsTriangulated := by
  obtain ⟨G, hGc, hG⟩ := exists_isCompactObject_isWeakTriangulatedGenerator_of_qcqs B S hS X
    hXqc hXqs
  have := isGrothendieckAbelian_modules_ringUniverse B S hS X.1 X.2
  have := isGrothendieckAbelian_modules_ringUniverse B S hS Y.1 Y.2
  have := enoughInjectives_modules_ringUniverse B S hS X.1 X.2
  have := enoughInjectives_modules_ringUniverse B S hS Y.1 Y.2
  have := hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS X.1 X.2
  have := fun J : Type u ↦ preservesCoproducts_quasicoherentDerivedPushforward B S hS f
    (isQuasiCompact_of_isQuasiCompactSpace B S hS Y.2 hYqs hXqc f.hom)
    (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X.2 hXqs f.hom) J
  have := hGc
  exact exists_isTriangulated_rightAdjoint_of_compact_generator _ G hG

/-- Let `f : X ⟶ Y` be a morphism of quasi-compact and quasi-separated algebraic spaces over `S`.
Then `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)` has a right adjoint. -/
@[stacks 0E55]
theorem isLeftAdjoint_quasicoherentDerivedPushforward {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS Y.1) :
    (quasicoherentDerivedPushforward B S hS f
      (isQuasiCompact_of_isQuasiCompactSpace B S hS Y.2 hYqs hXqc f.hom)
      (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X.2 hXqs
        f.hom)).IsLeftAdjoint :=
  let ⟨_, adj, _, _⟩ :=
    exists_isTriangulated_rightAdjoint_quasicoherentDerivedPushforward f hXqc hXqs hYqs
  adj.isLeftAdjoint

end AlgebraicGeometry.Space

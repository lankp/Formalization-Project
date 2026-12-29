/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjTwistSectionRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.DirectSum.Ring
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist
public import SchemeTheory.ConstructionsOfSchemes.ProjStalkGlobalSections.GlobalSections
public import SchemeTheory.ConstructionsOfSchemes.ProjStalkGlobalSections.Stalk

/-!
# The graded ring of twisted global sections on `Proj`

Let `S = ⨁_{n ≥ 0} 𝒮 n` be a nonnegatively graded ring and `X = Proj 𝒮`. Each homogeneous
element of degree `n` gives a global section of the twist `𝒪_X(n)`, and these assemble into a
homomorphism of graded rings

`S ⟶ ⨁_{n ≥ 0} Γ(X, 𝒪_X(n))`.

The target is graded by the actual groups of global sections, with multiplication the pointwise
product of local fractions; that product is well defined because the product of two sections of
`𝒪(n)` and `𝒪(m)`, read as fractions at each point, is a section of `𝒪(n + m)`.

## Main definitions

* `AlgebraicGeometry.ProjectiveSpectrum.Proj.twistGlobalSections`: the group
  `Γ(X, 𝒪_X(n))` of global sections of the `n`-th twist.
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.degreeSection`: the global section of `𝒪_X(n)`
  determined by a homogeneous element of degree `n`.
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.degreeSectionHom`: that section map in a fixed
  degree, as an additive group homomorphism.

## Implementation notes

The target is the direct sum of the honest global-section groups, not a completion or a
product. The graded-ring structure and the ring map are packaged in a structure together with
the equations characterizing them — the product is pointwise on local fractions, and the ring
map is in each degree the canonical map of Tag 0AG2 — rather than being exposed as bare data,
because those equations are what pin the choice down; a `GCommRing` instance on the family of
section groups is not unique as data, but it is unique once its multiplication is prescribed
pointwise.

Multiplication is defined through
`AlgebraicGeometry.ProjectiveSpectrum.Proj.associatedModuleSheafSectionsEquiv`, which presents a
section of the associated sheaf as a function into the module fibers satisfying the local
fraction condition; `twistSections_mul_mem` checks that the pointwise product of two such
functions again satisfies it, with the common refinement of the two witnessing opens.

The graded-monoid laws are stated separately as the `cast` equations
`twistSectionsOne_mul_cast`, `twistSectionsMul_one_cast`, `twistSectionsMul_assoc_cast` and
`twistSectionsMul_comm_cast`, each proved by `twistSections_ext` from the corresponding law in
the fibers. They are split out of the `GCommRing` term, rather than being discharged inside it,
so that each is elaborated on its own: a single declaration carrying all of them is far beyond
the default heartbeat allowance, and the sheaf-valued types involved make the term large.

`degreeSectionHom` is stated with the additive-group structure that the sections of a sheaf of
modules carry; it is not a `𝒮 0`-linear map, because its source is `𝒮 n` rather than a module
over `𝒮 0` for `n` positive.

The `VAdd ℕ ℤ` instance, which `SetLike.GradedSMul 𝒮 𝒨` needs for an `ℕ`-graded ring acting on a
`ℤ`-graded module, is the scoped `DCAG.GradedLocalization.instVAddNatInt` — the one the
global-sections map was constructed with.

## References

* [Stacks Project, Tag 01MP](https://stacks.math.columbia.edu/tag/01MP)
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.ProjectiveSpectrum.Proj

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DirectSum
open DCAG.AlgebraicGeometry.ProjStalkGlobalSections
open scoped DCAG.GradedLocalization

attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

universe u w

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

/-- The degree-`n` component of the graded ring of twisted global sections: the global sections
of `𝒪_{Proj 𝒮}(n)`. -/
public abbrev twistGlobalSections (n : ℕ) : Type u :=
  (twistingSheaf 𝒮 (n : ℤ)).val.obj (op ⊤)

/-- The global section of `𝒪_{Proj 𝒮}(n)` determined by a homogeneous element of degree `n`. -/
public noncomputable def degreeSection (n : ℕ) (a : 𝒮 n) : twistGlobalSections 𝒮 n :=
  degreeZeroToGlobalSections 𝒮 (twistGrading (S := S) 𝒮 (n : ℤ))
    ⟨a.1, by simp [twistGrading, integerGrading, homogeneousSubmodule]⟩

/-! ### The graded-monoid laws

Each law is proved on its own, by `twistSections_ext` from the corresponding law in the module
fibers; assembling them into the `GCommRing` term is then cheap. -/

/-- The degree-`n` section map `𝒮 n → Γ(Proj 𝒮, 𝒪(n))`, as an additive group homomorphism. -/
public noncomputable def degreeSectionHom (n : ℕ) : 𝒮 n →+ twistGlobalSections 𝒮 n where
  toFun := degreeSection 𝒮 n
  map_zero' := by
    unfold degreeSection
    exact map_zero _
  map_add' := by
    intro a b
    unfold degreeSection
    change degreeZeroToGlobalSections 𝒮 (twistGrading (S := S) 𝒮 (n : ℤ)) ⟨↑a + ↑b, _⟩ = _
    rw [← map_add]
    congr 1

/-- `degreeSectionHom 𝒮 n` sends `a : 𝒮 n` to the degree-`n` section `degreeSection 𝒮 n a`. -/
@[simp] public theorem degreeSectionHom_apply (n : ℕ) (a : 𝒮 n) :
    degreeSectionHom 𝒮 n a = degreeSection 𝒮 n a := rfl

end AlgebraicGeometry.ProjectiveSpectrum.Proj

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedForgetRightAdjoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedForgetColimits
public import Preliminaries.Tags.StacksAttribute

/-!
# The differential graded hull of a graded module

Let `R` be a sheaf of rings on a site and let `A` be a sheaf of differential graded
`R`-algebras. Forgetting the differential of a right differential graded `A`-module gives a
right graded module over `A.toGradedAlgebra`; this is
`SheafOfModules.forgetToGradedModule A`, which
`Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedForgetColimits` exhibits as
a **left**
adjoint, with the cofree differential graded module as its right adjoint.

This file shows that the same functor is also a **right** adjoint: its left adjoint sends a
graded module `N` to the *differential graded hull* of `N`, which is `Nⁿ ⊕ Nⁿ⁻¹` in degree `n`
with differential `(x, y) ↦ (0, x)`. The hull is also shown to be acyclic, and the unit of the
adjunction to be injective.

## Main definitions

* `SheafOfModules.GradedModule.shift N k` is the shift `N[k]` of a right graded module: its
  degree-`n` piece is `N`'s degree-`n + k` piece, with the same action.
* `SheafOfModules.Hull.obj N` is the differential graded hull of a right graded module.
* `SheafOfModules.degCastHom` is the transport of a sheaf of modules along an equality of
  degrees, as a morphism; `SheafOfModules.Hull.appC` and `SheafOfModules.Hull.fC` read the
  components of a graded, resp. differential graded, morphism as morphisms of the relevant
  sheaves of modules.

## Main results

* `SheafOfModules.DifferentialGradedModule.leibniz'` restates the Leibniz rule of a
  differential graded module in terms of `SheafOfModules.homSections` and
  `SheafOfModules.castHom`.

## Implementation notes

The hull is **not** built from scratch. In degree `n` it is `Nⁿ ⊕ Nⁿ⁻¹` with differential
`(x, y) ↦ (0, x)` and action `(x, y) · a = (x a + (-1)ⁿ y (d a), y a)`, and interchanging the
two coordinates identifies this with the *cofree* differential graded module on the shift
`N[-1]`: the cofree module on `P` is `Pⁿ ⊕ Pⁿ⁺¹` with differential `(x, y) ↦ (y, 0)` and
action `(x, y) · a = (x a, y a + (-1)ⁿ x (d a))`, and the signs match on the nose because the
sign depends only on the total degree. So `Hull.obj N := Cofree.cofree (N.shift (-1))`, and
all of the structure laws — associativity of the action, its Leibniz rule, the unit law,
bilinearity and compatibility with restriction — are inherited from `GradedForgetColimits`
rather than reproved. What is new here is the shift, the hom-bijection in the other variable,
and the acyclicity.

Consequently the hull's degree-`n` piece is presented as `Nⁿ⁻¹ ⊕ Nⁿ`, i.e. with the copy of
`Nⁿ` in the *second* coordinate; `Hull.unitHom` is `biprod.inr` precomposed with the transport
`degCastHom N.piece` across `n = n + 1 + -1`, and `Hull.descHom` is `biprod.desc` of the two
components `d ∘ α` and `α`.

Degrees are written `n + -1` rather than `n - 1` so that every index equality is closed by
`omega` and every transport is a `SheafOfModules.castHom` or `SheafOfModules.degCastHom`,
which commute with everything in sight by `subst`. `GradedModule.shift` is marked
`@[implicit_reducible]`: without it `(N.shift k).piece n` does not reduce to `N.piece (n + k)`
at the transparency `rw` uses to check type correctness, and the rewrites in `descHom_comm`
fail even though the statements elaborate. For the same reason `Hull.appC` and `Hull.fC` are
plain `def`s and not `abbrev`s, and are used in place of `α.app` and
`ψ.toHomologicalComplex.f`: the targets `((forgetToGradedModule A).obj M).piece n` and
`(Hull.obj N).complex.X n` only agree with `M.complex.X n` and `Cofree.piece (N.shift (-1)) n`
after unfolding semireducible definitions.

Acyclicity is proved degreewise and without sheafification. `SheafOfModules.{m} R` has no
cokernels in general, so there is no `CategoryWithHomology` structure to appeal to and the
`ShortComplex.HomologyData` has to be produced by hand; it is obtained by comparing the short
complex `Hull.hullSc` of two consecutive differentials with the split short exact sequence
`Hull.splitSc` of a binary biproduct, through the intermediate `Hull.midSc`, using
`CategoryTheory.ShortComplex.exact_iff_of_epi_of_isIso_of_mono` twice. The zero object needed
for `CategoryTheory.ShortComplex.Splitting.exact` comes from the unconditional finite limits
of `SheafOfModules.{m} R`. Exactness is proved at every degree of the form `k + 1`, which is
every degree, so that both differentials appearing are in the canonical form `d k (k + 1)`
that `CochainComplex.of_d` computes.

No universe is specialized: the site, the sheaf of rings, the algebra components and the
module components keep the four independent universes of `GradedForgetColimits`; a ringed
site `RingedSite.{u, u, u}` is the special case `t = a = m = u`.

## References

* [Stacks Project, Tag 0FSK](https://stacks.math.columbia.edu/tag/0FSK)
* [Stacks Project, Tag 0FSL](https://stacks.math.columbia.edu/tag/0FSL)
* [Stacks Project, Tag 0FQ1](https://stacks.math.columbia.edu/tag/0FQ1)
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe t a m v u
namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

/-- Transport of a sheaf of modules along an equality of degrees. -/
def degCastHom (X : ℤ → SheafOfModules.{m} R) {i j : ℤ} (h : i = j) : X i ⟶ X j := by
  subst h
  exact 𝟙 _

/-- Transport along a reflexive equality of degrees is the identity. -/
@[simp] theorem degCastHom_rfl (X : ℤ → SheafOfModules.{m} R) (i : ℤ) :
    degCastHom X (rfl : i = i) = 𝟙 _ := rfl

/-- Transport along an equality of degrees is an isomorphism. -/
instance isIso_degCastHom (X : ℤ → SheafOfModules.{m} R) {i j : ℤ} (h : i = j) :
    IsIso (degCastHom X h) := by
  subst h
  rw [degCastHom_rfl]
  infer_instance

/-- The composite of two transports of degree is the transport along the composite equality. -/
@[reassoc]
theorem degCastHom_comp_degCastHom (X : ℤ → SheafOfModules.{m} R) {i j k : ℤ} (h : i = j)
    (h' : j = k) : degCastHom X h ≫ degCastHom X h' = degCastHom X (h.trans h') := by
  subst h h'
  rw [degCastHom_rfl, Category.id_comp]

namespace GradedModule

variable {A' : GradedAlgebra.{t, a} R}

/-- The shift of a right graded module: the degree-`n` piece of `N.shift k` is the degree
`n + k` piece of `N`, with the same action. -/
@[implicit_reducible]
def shift (N : GradedModule.{t, a, m} A') (k : ℤ) : GradedModule.{t, a, m} A' where
  piece n := N.piece (n + k)
  smul n i U :=
    AddMonoidHom.mk'
      (fun x ↦ (castHom N.piece (by omega : n + k + i = n + i + k) U).comp
        (N.smul (n + k) i U x))
      (fun x y ↦ AddMonoidHom.ext fun z ↦ by
        simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, map_add])
  smul_smul_left n i U r x y := by
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.comp_apply, N.smul_smul_left, castHom_smul]
  smul_smul_right n i U r x y := by
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.comp_apply, N.smul_smul_right, castHom_smul]
  smul_naturality n i {U V} f x y := by
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.comp_apply, castHom_naturality,
      N.smul_naturality]
    rfl
  smul_mul n i j U x y z := by
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.comp_apply, Cofree.smul_castHom_left,
      Cofree.castHom_castHom]
    refine ((heq_castHom _ _ _ _).trans ?_).trans (heq_castHom _ _ _ _).symm
    exact N.smul_mul (n + k) i j U x y z
  smul_one n U x := by
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.comp_apply]
    exact (heq_castHom _ _ _ _).trans (N.smul_one (n + k) U x)

/-- The degree-`n` piece of `N.shift k` is the degree-`n + k` piece of `N`. -/
@[simp] theorem shift_piece (N : GradedModule.{t, a, m} A') (k n : ℤ) :
    (N.shift k).piece n = N.piece (n + k) := rfl

end GradedModule

end SheafOfModules

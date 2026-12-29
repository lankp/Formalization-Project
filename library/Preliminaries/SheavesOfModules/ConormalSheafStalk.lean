/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/ConormalSheafStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalk.Sheafify
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Preliminaries.ModulesOnSites.Differentials

/-!
# The stalk of the conormal sheaf

Let `φ : A ⟶ B` be a locally surjective morphism of sheaves of commutative rings on a topological
space `X`, let `I` be its kernel and let `x` be a point of `X`. The stalk at `x` of the conormal
sheaf `I/I²` is the conormal module `Iₓ/Iₓ²` of the kernel `Iₓ` of the induced map `Aₓ → Bₓ` on
stalks.

Sheafification does not change stalks, so the stalk of `I/I²` is the stalk of the presheaf
`U ↦ I(U)/I(U)²`, that is, the filtered colimit of the conormal modules of the sections of the
kernel over the open neighbourhoods of `x`; the content of the statement is that forming `I/I²`
commutes with that colimit, which in turn comes from the exactness of filtered colimits.

## Main results

* `DCAG.Sites.Conormal.stalkMap_surjective`: a locally surjective morphism of presheaves of
  commutative rings is surjective on stalks.

## Implementation notes

The conormal presheaf is a presheaf of modules over the image presheaf `U ↦ A(U)/I(U)`, whose
stalk is `Aₓ/Iₓ` but not by definition. To avoid identifying the two rings, every module
structure below is restricted along `A ⟶ A/I`, so that the comparison is linear over the stalk
of `A` itself; the target `Iₓ/Iₓ²` is an `Aₓ`-module for the same reason. Restriction of scalars
does not change the underlying presheaf of abelian groups, so the stalk being compared is
unchanged.

The passage from the conormal presheaf to the conormal sheaf is a single morphism of presheaves
of `A`-modules: the universe lift followed by the unit of sheafification. On underlying presheaves
of abelian groups the first is an isomorphism and the second is the unit of sheafification of
presheaves of abelian groups, which the stalk functor inverts.

Local surjectivity of `φ` is used only through
`DCAG.Sites.Conormal.stalkMap_surjective`, for the identification of `Bₓ` with `Aₓ/Iₓ`; the
comparison of stalks itself holds for an arbitrary morphism of presheaves of commutative rings,
and is proved at that generality.

Membership statements such as `a ∈ kernelIdeal φ (op U)` and the germ equations relating them are
stated with the bundled ring homomorphisms `(A.germ U x hx).hom` rather than with the concrete
category coercion, because the conormal module of a section is a subquotient and rewriting under
the coercion forces unfolding of the module structures.

## References

* [Stacks Project, Tag 08TL](https://stacks.math.columbia.edu/tag/08TL)
* [Stacks Project, Tag 08TM](https://stacks.math.columbia.edu/tag/08TM)
* [Stacks Project, Tag 08TS](https://stacks.math.columbia.edu/tag/08TS)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

noncomputable section

namespace DCAG.Sites.Conormal

/-! ### The kernel of the map on stalks -/

section Presheaf

variable {X : TopCat.{u}} {A B : X.Presheaf CommRingCat.{u}} (φ : A ⟶ B) (x : X)

/-! ### The stalk of a locally surjective morphism -/

section LocallySurjective

variable [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) φ]

/-- **A locally surjective morphism of presheaves of commutative rings is surjective on
stalks.** -/
theorem stalkMap_surjective :
    Function.Surjective ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map φ).hom := by
  intro t
  obtain ⟨U, hxU, b, rfl⟩ := B.exists_germ_eq t
  have hcov := Presheaf.IsLocallySurjective.imageSieve_mem
    (J := Opens.grothendieckTopology X) (f := φ) b
  obtain ⟨V, g, hg, hxV⟩ := Exists.imp (fun _ h => h) (hcov x hxU)
  obtain ⟨a, ha⟩ := hg
  refine ⟨(A.germ V x hxV).hom a, ?_⟩
  refine (TopCat.Presheaf.stalkFunctor_map_germ_apply V x hxV φ a).trans ?_
  rw [ha]
  exact TopCat.Presheaf.germ_res_apply B g x hxV b

end LocallySurjective

end Presheaf

end DCAG.Sites.Conormal

end

end

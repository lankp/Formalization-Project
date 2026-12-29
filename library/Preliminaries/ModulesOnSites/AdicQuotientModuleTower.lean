/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/AdicQuotientModuleTower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.IdealSubsheaf
public import Preliminaries.CohomologyOnSites.DerivedTensor.Interface
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The tower of quotients of the structure sheaf by the powers of a sheaf of ideals

Let `I` be a sheaf of ideals on a ringed site `(C, O)`. Inside the abelian category `Mod(O)` of
sheaves of `O`-modules, the cokernel of the inclusion `Iⁿ ⊆ O` is the quotient `O/Iⁿ`, and the
third isomorphism theorem applied to `Iⁿ⁺¹ ⊆ Iⁿ ⊆ O` presents these quotients as a tower of
short exact sequences `0 → Iⁿ/Iⁿ⁺¹ → O/Iⁿ⁺¹ → O/Iⁿ → 0`.

## Main definitions

* `DCAG.SheafOfModules.Submodule.homOfLE`: the inclusion of one submodule of a sheaf of
  modules into a larger one.

## Implementation notes

The quotient `O/Iⁿ` is formed in `Mod(O)`, as the cokernel of the inclusion of the submodule
`Iⁿ` of the free rank-one sheaf of modules, and not as the sheafification of the objectwise
quotient *ring*; that keeps the whole tower inside one abelian category and avoids comparing
sheafification in `CommRingCat` with sheafification in `AddCommGrpCat`.

The exactness of a stage is an instance of the third isomorphism theorem, which is proved here
for an abelian category: the right-hand map exhibits `M/B` as a cokernel of `B/A ⟶ M/A`, which
gives exactness and the surjectivity, while injectivity of `B/A ⟶ M/A` is obtained by pulling a
morphism into `B/A` back along the epimorphism `B ⟶ B/A` and lifting it through the
monomorphism `A ⟶ M`.

The middle and right terms of the `n`-th stage are presented through isomorphisms with
`O/Iⁿ⁺¹` and `O/Iⁿ` rather than being those objects on the nose: the middle term is the cokernel
of the composite `Iⁿ⁺¹ ⟶ Iⁿ ⟶ O`, which is the inclusion of `Iⁿ⁺¹` only after a rewrite.

Sheaves of ideals on a ringed site are the submodules of its free rank-one sheaf of modules, so
naming their type requires the structure sheaf to be readable as a sheaf of not necessarily
commutative rings, that is `AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat`. That
holds for every ringed site and is supplied here as a section-local instance; it is needed only
to write the type of a sheaf of ideals down, not to use any result below.

## References

* [Stacks Project, Tag 0942](https://stacks.math.columbia.edu/tag/0942)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w u₁ v₁

namespace DCAG.SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}} {M : _root_.SheafOfModules.{v} R}

/-- The inclusion of a submodule of a sheaf of modules into a larger one. -/
def Submodule.homOfLE {N₁ N₂ : M.Submodule} (h : N₁ ≤ N₂) :
    N₁.toSheafOfModules ⟶ N₂.toSheafOfModules :=
  ⟨PresheafOfModules.Submodule.homOfLE (_root_.SheafOfModules.Submodule.le_iff.1 h)⟩

/-- The underlying morphism of presheaves of modules of `Submodule.homOfLE h` is the inclusion
of the corresponding presheaves of submodules. -/
@[simp]
lemma Submodule.homOfLE_val {N₁ N₂ : M.Submodule} (h : N₁ ≤ N₂) :
    (Submodule.homOfLE h).val =
      PresheafOfModules.Submodule.homOfLE (_root_.SheafOfModules.Submodule.le_iff.1 h) :=
  rfl

/-- The inclusion of a smaller submodule is the inclusion of the larger one precomposed with the
inclusion between them. -/
@[reassoc (attr := simp)]
lemma Submodule.homOfLE_comp_ι {N₁ N₂ : M.Submodule} (h : N₁ ≤ N₂) :
    Submodule.homOfLE h ≫ N₂.ι = N₁.ι :=
  rfl

/-- The inclusion of a submodule of a sheaf of modules into a larger one is a monomorphism. -/
instance Submodule.mono_homOfLE {N₁ N₂ : M.Submodule} (h : N₁ ≤ N₂) :
    Mono (Submodule.homOfLE h) :=
  (_root_.SheafOfModules.forget R).mono_of_mono_map
    (inferInstanceAs (Mono (PresheafOfModules.Submodule.homOfLE
      (_root_.SheafOfModules.Submodule.le_iff.1 h))))

end DCAG.SheafOfModules

end

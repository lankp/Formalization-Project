/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/QuasiCompact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Hypercover.Zero
public import Mathlib.CategoryTheory.Sites.LocallySurjective
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Quasi-compact objects of a site and of a topos

## Main definitions

* `CategoryTheory.GrothendieckTopology.IsQuasiCompactObject`: quasi-compact objects of a site.
* `CategoryTheory.Sheaf.IsQuasiCompact`: quasi-compact sheaves of sets.
* `CategoryTheory.GrothendieckTopology.IsQuasiCompactTopos`: the final sheaf of sets is
  quasi-compact.

## References

* [Stacks Project, Tag 090H](https://stacks.math.columbia.edu/tag/090H)
* [Stacks Project, Tag 0D07](https://stacks.math.columbia.edu/tag/0D07)
-/

@[expose] public section

open CategoryTheory Limits Opposite

namespace CategoryTheory.GrothendieckTopology

universe v u

variable {C : Type u} [Category.{v} C]

/-- An object `U` of a site is quasi-compact if every covering `𝒰` of `U` has a refinement by a
covering whose members map to only finitely many members of `𝒰`. -/
@[stacks 090H, sga "4 VI 1.1", sga "6 II 2.1.1"]
def IsQuasiCompactObject (J : GrothendieckTopology C) (U : C) : Prop :=
  ∀ 𝒰 : PreZeroHypercover.{max u v} U, 𝒰.sieve₀ ∈ J U →
    ∃ (𝒱 : PreZeroHypercover.{max u v} U) (φ : 𝒱.Hom 𝒰),
      𝒱.sieve₀ ∈ J U ∧ (Set.range φ.s₀).Finite

end CategoryTheory.GrothendieckTopology

namespace CategoryTheory.Sheaf

universe v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- A sheaf of sets `F` is quasi-compact if for every locally surjective morphism `∐ G i ⟶ F` of
sheaves there is a finite set `T` of indices such that the morphism from the coproduct over `T` is
locally surjective. -/
@[stacks 0D07 "a quasi-compact object", sga "4 IV 8.7" "more general", sga "4 IX 1.2"]
def IsQuasiCompact (F : Sheaf J (Type max v u)) : Prop :=
  ∀ (I : Type max v u) (G : I → Sheaf J (Type max v u)) (f : ∀ i, G i ⟶ F),
    Sheaf.IsLocallySurjective (Sigma.desc f) →
      ∃ T : Set I, T.Finite ∧ Sheaf.IsLocallySurjective (Sigma.desc fun j : T ↦ f j.1)

end CategoryTheory.Sheaf

namespace CategoryTheory.GrothendieckTopology

universe v u

variable {C : Type u} [Category.{v} C]

/-- The topos of sheaves of sets on a site is quasi-compact if its final object is. -/
@[stacks 0D07 "a quasi-compact topos", sga "4 IV 8.7"]
def IsQuasiCompactTopos (J : GrothendieckTopology C) : Prop :=
  Sheaf.IsQuasiCompact (⊤_ (Sheaf J (Type max v u)))

end CategoryTheory.GrothendieckTopology

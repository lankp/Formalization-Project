/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedImmersion/Factorization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.SheavesOfModules.ClosedImmersion.Defs
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Schemes.Mono

/-!
# Closed immersions are monomorphisms

A morphism of locally ringed spaces factors through a closed immersion in at most one way.

## Main results

* `DCAG.ClosedImmersion.isLocallySurjective_c`: the map of structure sheaves of a closed immersion
  is locally surjective, as a map of presheaves of rings.
* `DCAG.ClosedImmersion.mono_of_isClosedImmersion`
* `DCAG.ClosedImmersion.subsingleton_factorizations`
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.ClosedImmersion

/-- The structure-sheaf component `i.c` of a closed immersion `i` of ringed spaces is a locally
surjective map of presheaves of commutative rings. -/
theorem isLocallySurjective_c {X Z : RingedSpace.{u, u}} (i : Z ⟶ X)
    [IsClosedImmersion i] :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology X.carrier) i.hom.c := by
  have h := isLocallySurjective_structureSheafHom i
  refine ⟨fun {V} s ↦ ?_⟩
  exact h.imageSieve_mem s

/-- A closed immersion of locally ringed spaces is a monomorphism. -/
instance mono_of_isClosedImmersion {X Z : LocallyRingedSpace.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i.toShHom] : Mono i :=
  mono_of_isClosedEmbedding_of_isLocallySurjective i
    (IsClosedImmersion.isClosedEmbedding (i := i.toShHom))
    (isLocallySurjective_c i.toShHom)

/-- A factorization of a morphism of locally ringed spaces through a closed immersion, when it
exists, is unique. -/
theorem subsingleton_factorizations {X Y Z : LocallyRingedSpace.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i.toShHom] (f : Y ⟶ X) :
    Subsingleton {g : Y ⟶ Z // g ≫ i = f} :=
  subsingleton_factorization i f

end DCAG.ClosedImmersion

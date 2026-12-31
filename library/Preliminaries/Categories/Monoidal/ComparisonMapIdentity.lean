/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Monoidal/ComparisonMapIdentity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Monoidal.ComparisonMapComp

/-!
# The comparison map of an adjunction isomorphic to the identity, and along an open square

For an oplax monoidal `F : C ⥤ C` isomorphic to the identity through a monoidal isomorphism,
with `F ⊣ G` and `G ⊣ a`, the comparison map `F K ⊗ a L ⟶ a (K ⊗ L)` is, through the induced
identifications of `G` and `a` with the identity, the identity of `K ⊗ L`.

Combined with the comparison map of a composite ([Stacks, Tag 0B6R]) and its base change
([Stacks, Tag 0B6P]) this gives the compatibility of comparison maps along a morphism of
compactifications used in the proof of [Stacks, Tag 0B6T].
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal

namespace CategoryTheory.Functor.FullyFaithful

variable {C : Type*} [Category C] {P : C ⥤ C} (hP : P.FullyFaithful) (c : P ⋙ P ≅ P)

/-- A fully faithful endofunctor `P` with `P ⋙ P ≅ P` is isomorphic to the identity: the
component at `X` is the preimage under `P` of `c : P (P X) ≅ P X`. -/
def isoIdOfCompIso : P ≅ 𝟭 C :=
  NatIso.ofComponents (fun X ↦ hP.preimageIso (c.app X)) fun {X Y} f ↦ hP.map_injective (by
    simp only [Functor.id_obj, Functor.id_map, FullyFaithful.preimageIso_hom, Functor.map_comp,
      FullyFaithful.map_preimage]
    exact c.hom.naturality f)

end CategoryTheory.Functor.FullyFaithful

namespace CategoryTheory.Adjunction

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The projection map of the identity adjunction is the identity. -/
lemma projectionMap_id (K M : C) :
    (Adjunction.id : 𝟭 C ⊣ 𝟭 C).projectionMap K M = 𝟙 _ := by
  apply DCAG.Adjunction.hom_ext_of_map_comp_counit (Adjunction.id : 𝟭 C ⊣ 𝟭 C)
  rw [map_projectionMap_comp_counit]
  simp

/-- The projection map of the identity adjunction is an isomorphism. -/
instance (K M : C) : IsIso ((Adjunction.id : 𝟭 C ⊣ 𝟭 C).projectionMap K M) := by
  rw [projectionMap_id]; infer_instance

end CategoryTheory.Adjunction

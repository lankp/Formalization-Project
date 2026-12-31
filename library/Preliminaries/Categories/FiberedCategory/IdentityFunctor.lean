/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/FiberedCategory/Inertia.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.FibredOneMorphism
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The identity functor as a category over the base

Every morphism of `𝒞` is strongly cartesian for the identity functor of `𝒞`. Hence every functor
`p : 𝒮 ⥤ 𝒞` preserves strongly cartesian morphisms, as a functor over `𝒞` from `p` to the identity.

## Main results

* `CategoryTheory.Functor.isStronglyCartesian_id`: every morphism is strongly cartesian
* `CategoryTheory.Functor.isFibredOneMorphism_id`: a functor `p` is a 1-morphism from `p` to
  the identity -/

@[expose] public section

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒮 : Type u₂} [Category.{v₂} 𝒮]

namespace Functor

/-- Every morphism of `𝒞` is strongly cartesian for the identity functor. -/
@[sga "1 VI 5.2" "more general"]
lemma isStronglyCartesian_id {R T : 𝒞} (f : R ⟶ T) {a b : 𝒞} (φ : a ⟶ b)
    [(𝟭 𝒞).IsHomLift f φ] : (𝟭 𝒞).IsStronglyCartesian f φ := by
  obtain rfl : a = R := IsHomLift.domain_eq (𝟭 𝒞) f φ
  obtain rfl : b = T := IsHomLift.codomain_eq (𝟭 𝒞) f φ
  obtain rfl : f = φ := by simpa using (IsHomLift.fac' (𝟭 𝒞) f φ).symm
  refine ⟨fun {a'} g φ' hφ' ↦ ?_⟩
  have hg : (𝟭 𝒞).IsHomLift g g := by simpa using IsHomLift.map (p := 𝟭 𝒞) g
  obtain rfl : φ' = g ≫ f := by simpa using IsHomLift.fac' (𝟭 𝒞) (g ≫ f) φ'
  refine ⟨g, ⟨hg, rfl⟩, ?_⟩
  rintro χ ⟨hχ, -⟩
  simpa using IsHomLift.fac' (𝟭 𝒞) g χ

/-- A functor `p : 𝒮 ⥤ 𝒞`, in particular the structure functor of a fibred category, is a 1-morphism
from `p` to the identity functor of `𝒞`. -/
lemma isFibredOneMorphism_id (p : 𝒮 ⥤ 𝒞) : p.IsFibredOneMorphism (𝟭 𝒞) p where
  comp_eq := rfl
  map_isStronglyCartesian := by
    intro _ _ f _ _ φ hφ
    have := hφ.toIsHomLift
    have := isHomLift_map_of_comp_eq (p := p) (q := 𝟭 𝒞) (G := p) rfl f φ
    exact isStronglyCartesian_id f (p.map φ)

end Functor

end CategoryTheory

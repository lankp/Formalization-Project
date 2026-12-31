/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SymmetricPowerStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.Sheafify

/-!
# Stalks of presheaves of modules on a topological space

Let `R` be a presheaf of commutative rings on a topological space.

## Main definitions

* `PresheafOfModules.germₛₗ`: the germ of a section as a semilinear map.
* `PresheafOfModules.stalkLinearEquiv`: a morphism of presheaves of modules that is an isomorphism
  on stalks gives a linear equivalence of stalks.

## Main results

* `PresheafOfModules.isIso_stalkFunctor_map_toSheafify`: sheafification does not change the stalks.

## References

* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
* [Stacks Project, Tag 01CH](https://stacks.math.columbia.edu/tag/01CH)
* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace PresheafOfModules

variable {X : TopCat.{u}} {R : X.Presheaf CommRingCat.{u}}
  (F : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat.{u} RingCat.{u})) (x : X)

/-- The germ at `x` of a presheaf of modules, as a semilinear map over the germ ring map. -/
noncomputable def germₛₗ (U : Opens X) (hx : x ∈ U) :
    F.obj (op U) →ₛₗ[(R.germ U x hx).hom] ↑(TopCat.Presheaf.stalk F.presheaf x) where
  toFun s := TopCat.Presheaf.germ F.presheaf U x hx s
  map_add' s t := map_add _ s t
  map_smul' r s := F.germ_smul x U hx r s

/-- `germₛₗ F x U hx` sends a section to its germ at `x`. -/
@[simp]
theorem germₛₗ_apply (U : Opens X) (hx : x ∈ U) (s : F.obj (op U)) :
    germₛₗ F x U hx s = TopCat.Presheaf.germ F.presheaf U x hx s := rfl

/-! ### Morphisms that are isomorphisms on stalks -/

section StalkMap

variable {P Q : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat.{u} RingCat.{u})}

/-- The map induced on stalks by a morphism of presheaves of modules sends the germ of a section
to the germ of its image. -/
theorem stalkFunctor_map_germ (φ : P ⟶ Q) (U : Opens X) (hx : x ∈ U) (m : P.obj (op U)) :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ((toPresheaf _).map φ)
        (TopCat.Presheaf.germ P.presheaf U x hx m) =
      TopCat.Presheaf.germ Q.presheaf U x hx (φ.app (op U) m) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx ((toPresheaf _).map φ) m

/-- The map induced on stalks by a morphism of presheaves of modules, as a linear map over the
stalk of the presheaf of rings. -/
noncomputable def stalkMapL (φ : P ⟶ Q) :
    ↑(TopCat.Presheaf.stalk P.presheaf x) →ₗ[↑(R.stalk x)]
      ↑(TopCat.Presheaf.stalk Q.presheaf x) where
  toFun m := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ((toPresheaf _).map φ) m
  map_add' m m' := map_add _ m m'
  map_smul' r m := by
    obtain ⟨U₁, h₁, r₀, hr⟩ := R.exists_germ_eq r
    obtain ⟨U₂, hle, h₂, m₀, hm⟩ := TopCat.Presheaf.exists_le_germ_eq P.presheaf m h₁
    have hr₂ : R.germ U₂ x h₂ (R.map (homOfLE hle).op r₀) = r := by
      rw [TopCat.Presheaf.germ_res_apply]; exact hr
    subst hr₂
    subst hm
    rw [← P.germ_smul x U₂ h₂ _ m₀]
    refine (stalkFunctor_map_germ x φ U₂ h₂ _).trans ?_
    refine Eq.trans (congrArg (fun z : Q.obj (op U₂) =>
      TopCat.Presheaf.germ Q.presheaf U₂ x h₂ z)
      ((φ.app (op U₂)).hom.map_smul
        (R.map (homOfLE hle).op r₀ :
          (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (op U₂)) m₀)) ?_
    refine Eq.trans (Q.germ_smul x U₂ h₂ _ (φ.app (op U₂) m₀)) ?_
    exact congrArg (fun z : ↑(TopCat.Presheaf.stalk Q.presheaf x) =>
      R.germ U₂ x h₂ (R.map (homOfLE hle).op r₀) • z)
      (stalkFunctor_map_germ x φ U₂ h₂ m₀).symm

/-- `stalkMapL x φ` sends the germ of a section `m` to the germ of `φ m`. -/
@[simp]
theorem stalkMapL_germ (φ : P ⟶ Q) (U : Opens X) (hx : x ∈ U) (m : P.obj (op U)) :
    stalkMapL x φ (TopCat.Presheaf.germ P.presheaf U x hx m) =
      TopCat.Presheaf.germ Q.presheaf U x hx (φ.app (op U) m) :=
  stalkFunctor_map_germ x φ U hx m

/-- A morphism of presheaves of modules which induces an isomorphism on the underlying abelian
group stalks induces a linear equivalence of stalk modules. -/
noncomputable def stalkLinearEquiv (φ : P ⟶ Q)
    (h : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((toPresheaf _).map φ))) :
    ↑(TopCat.Presheaf.stalk P.presheaf x) ≃ₗ[↑(R.stalk x)]
      ↑(TopCat.Presheaf.stalk Q.presheaf x) :=
  letI := h
  LinearEquiv.ofBijective (stalkMapL x φ)
    (ConcreteCategory.bijective_of_isIso (C := AddCommGrpCat.{u})
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ((toPresheaf _).map φ)))

end StalkMap

/-- The morphism from an abelian presheaf to its sheafification is an isomorphism on stalks. -/
theorem isIso_stalkFunctor_map_toSheafify (P : X.Presheaf AddCommGrpCat.{u}) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P)) :=
  TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} P

end PresheafOfModules

end

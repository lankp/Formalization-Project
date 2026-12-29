/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SymmetricPowerStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Topology.Sheaves.Sheafify
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification
public import Preliminaries.Tags.StacksAttribute

/-!
# Stalks of the symmetric algebra and of the symmetric powers of a presheaf of modules

Let `R` be a presheaf of commutative rings on a topological space `X` and `F` a presheaf of
`R`-modules. This file proves that forming the symmetric algebra, and forming the `n`-th
symmetric power, commute with taking the stalk at a point `x : X`:

* `PresheafOfModules.symAlgStalkRingEquiv` : the stalk of the presheaf of rings
  `U ↦ Sym_{R(U)}(F(U))` is `Sym_{R_x}(F_x)`;
* `PresheafOfModules.symPowStalkEquiv` : the stalk of the presheaf of modules
  `U ↦ Symⁿ_{R(U)}(F(U))` — that is, of `PresheafOfModules.symPow n F` — is `Symⁿ_{R_x}(F_x)`,
  as a module over the stalk ring `R_x`.

The second statement is the point-local half of Stacks Tags 01CG and 01CH. Tag 01CG identifies
the degree-`n` symmetric power of a *sheaf* of modules on a ringed space with the sheafification
of `U ↦ Symⁿ_{O(U)}(F(U))` — which for an arbitrary package of algebras is
`SheafOfModules.symmetricPowerSheafifyIso` in
`Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AlgebraBundleStalk`, by `rfl` — and since
sheafification does not change stalks, the stalk of `Symⁿ F` is the stalk of that presheaf.
This file computes exactly that stalk.

## Main definitions

* `PresheafOfModules.germₛₗ` : the germ map of a presheaf of modules, as a semilinear map over
  the germ map of the presheaf of rings. The semilinearity is Mathlib's
  `PresheafOfModules.germ_smul`.

## Implementation notes

**Why the whole symmetric algebra and not only the degree-`n` piece.** Surjectivity of the
degree-`n` comparison is elementary — a finite family of germs has a common open neighbourhood —
but injectivity is not: a local section of `Symⁿ` whose germ-wise base change vanishes must
already vanish on a smaller open, and that is precisely the statement that `Sym` commutes with
the filtered colimit computing the stalk. The ungraded symmetric algebra is where the universal
property is available, so it is proved there (`symAlgStalkRingEquiv`) and transported down to
degree `n` through the inclusion `Symⁿ_{R(U)}(F(U)) ⊆ Sym_{R(U)}(F(U))`, which is injective on
stalks because it is injective sectionwise.

**The degree is always a variable.** Every statement about `symPow`, `symMapₛₗ` or
`SymmetricAlgebra.prod_ι_mem` below keeps `n` a variable and is instantiated only at the point
of use. `SymmetricAlgebra R M` is a reducible abbreviation for a `RingCon` quotient of
`TensorAlgebra R M`, and with a numeral degree `whnf` unfolds `symmetricPower (1 + 1)` through
`Submodule.mul` and `Submodule.span` into that quotient; this is fatal in a *statement*, not
only in a proof.

**Two spellings of the same type, and the three places it matters.** The sections of `symAlg F`
over `U` are `↑((symAlg F).obj (op U))`, and `SymmetricAlgebra ((R ⋙ forget₂ _ _).obj (op U))
(F.obj (op U))` is the same type definitionally but not syntactically; `rw` works at a
transparency at which the first spelling's multiplication is not the second's, so `map_mul` does
not fire through it. `symAlgGerm` exists to ascribe the second spelling, and `ιStalkFun` and
`symPowStalkFun` do the same for the targets of the two `colimit.desc` morphisms, whose codomains
are `AddCommGrpCat.of` of the type one actually wants. All three are definitional renames.

**Universes.** `X : TopCat.{u}`, `R : X.Presheaf CommRingCat.{u}` and
`F : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)` is the single combination at which
Mathlib's `Module (R.stalk x) ↑(TopCat.Presheaf.stalk F.presheaf x)` instance
(`Mathlib/Algebra/Category/ModuleCat/Stalk.lean`) exists, so the module universe is forced equal
to the ring universe and to the universe of the space. Nothing is narrowed relative to that
instance; this is the same constraint recorded in
`Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness`.

**No `@[stacks]` tag.** Tags 01CG and 01CH are statements about a sheaf of modules on a ringed
space: 01CG that `Symⁿ F` is the sheafification of the sectionwise symmetric powers, 01CH that
its stalk is `Symⁿ` of the stalk. The first is `SheafOfModules.symmetricPowerSheafifyIso`; the
second needs this file's `symPowStalkEquiv` *composed with* the fact that the sheafification unit
is a stalk isomorphism, which is not proved here. Tagging a declaration below would report
either tag as covered when only this half is.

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

/-! ### Transport along a morphism of presheaves of modules which is a stalk isomorphism -/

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

/-- **Sheafification does not change stalks**, in the form the module sheafification unit needs:
the underlying morphism of presheaves of abelian groups of
`PresheafOfModules.sheafificationAdjunction α` at `P` is
`CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf` — this is Mathlib's
`PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app`, which holds by `rfl` — and
that morphism is a stalk isomorphism. This is the hypothesis `stalkLinearEquiv` and
`symPowStalkEquivOfStalkIso` take. -/
theorem isIso_stalkFunctor_map_toSheafify (P : X.Presheaf AddCommGrpCat.{u}) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P)) :=
  TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} P

end PresheafOfModules

end

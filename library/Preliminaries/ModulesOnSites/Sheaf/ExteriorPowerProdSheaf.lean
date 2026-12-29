/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ExteriorPowerProdSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorStalkUngraded
public import Preliminaries.CommutativeAlgebra.ExteriorAlgebra.Prod
public import Mathlib.LinearAlgebra.DFinsupp
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerFunctorial
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafWorldBridge
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorBifunctorStalk
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SymmetricStalkSheaf
public import Preliminaries.SheavesOfModules.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SymmetricPowerComparison

@[expose] public section

/-!
# The exterior power of a direct sum of sheaves of modules

Let `X` be a topological space, `O♯` a sheaf of commutative rings on it, and `F`, `G` sheaves of
`O♯`-modules with chosen exterior algebras. For each `n` the wedge product assembles a morphism
of sheaves of modules

`⨁_{p + q = n} (⋀ᵖ F ⊗_{O♯} ⋀^q G) ⟶ ⋀ⁿ (F ⊞ G)`,

namely the one whose `(p, q)`-component multiplies the images of the two factors under the
functorial maps `⋀ᵖ F ⟶ ⋀ᵖ (F ⊞ G)` and `⋀^q G ⟶ ⋀^q (F ⊞ G)`, and this morphism is an
isomorphism. This is the Künneth decomposition of an exterior power, upgraded from the stalkwise
statement of `SheafOfModules.exteriorPowerBiprodStalkEquivDirectSum` to an isomorphism of
sheaves.

## Implementation notes

The index set of the direct sum is `ULift {pq : ℕ × ℕ // pq.1 + pq.2 = n}`: the coproduct of a
family of sheaves of modules on `X : TopCat.{u}` and the identification of its stalk with the
direct sum of the stalks (`SheafOfModules.stalkCoprodEquiv`) are available for index types in
`Type u`, and the antidiagonal lives in `Type 0`.

The multiplication of a `SheafOfModules.GradedAlgebra` is given only on local sections, as a
`SheafOfModules.BilinearMap`; the morphism out of the sheafified tensor product that it descends
to is `SheafOfModules.GradedAlgebra.mulSheaf`, and `mulSheaf_unit` is the section formula that
makes it computable. Everything below is then pinned down on the image of a pure tensor of two
wedges of local sections, and germs of such sections span every stalk, which is what the
identification of the stalk map rests on.
-/

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits TopologicalSpace Opposite
open scoped DirectSum TensorProduct

universe v u w a

namespace SheafOfModules.GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}} {A B : GradedAlgebra.{w, w} (toRingCat J Osharp)}
  {M N : SheafOfModules.{w} (toRingCat J Osharp)}

/-- A unital homomorphism of sheaves of graded algebras which extends a morphism `f : M ⟶ N` of
sheaves of modules carries the ordered product of the images of `s₀, …, s_{p-1}` under the
degree-one generator of its source to the ordered product of the images of `f s₀, …, f s_{p-1}`
under the degree-one generator of its target. -/
theorem UnitalHom.app_homogeneousProd_comp {ii : M ⟶ A.piece 1} {kk : N ⟶ B.piece 1}
    (g : UnitalHom A B) (f : M ⟶ N) (hg : ii ≫ g.app 1 = f ≫ kk) (V : Cᵒᵖ) (p : ℕ)
    (s : Fin p → M.val.obj V) :
    (g.app (p : ℤ)).val.app V (A.toPresheafGradedAlgebra.homogeneousProd V p
        fun i => ii.val.app V (s i)) =
      B.toPresheafGradedAlgebra.homogeneousProd V p
        fun i => kk.val.app V (f.val.app V (s i)) := by
  refine (g.app_homogeneousProd V p _).trans ?_
  refine congrArg (B.toPresheafGradedAlgebra.homogeneousProd V p) (funext fun i => ?_)
  exact congrArg (fun h : M ⟶ B.piece 1 => h.val.app V (s i)) hg

end SheafOfModules.GradedAlgebra

namespace DCAG

/-! ### Generic lemmas on exterior powers of a product of modules -/

section Generic

variable {R : Type*} [CommRing R]

/-- The equivalence of exterior powers induced by a linear equivalence takes a wedge of vectors
to the wedge of their images. -/
theorem exteriorPowerCongr_ιMulti {M N : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (n : ℕ) (e : M ≃ₗ[R] N) (w : Fin n → M) :
    exteriorPowerCongr n e (exteriorPower.ιMulti R n w) =
      exteriorPower.ιMulti R n fun i => e (w i) := by
  refine Subtype.ext ?_
  rw [exteriorPowerCongr_coe, exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.map_apply_ιMulti]
  rfl

end Generic

end DCAG

namespace SheafOfModules

/-! ### Stalk maps, and germs of wedges of local sections -/

section Germs

variable {X : TopCat.{u}} {Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}}
  {F : SheafOfModules.{u} (toRingCat (Opens.grothendieckTopology ↥X) Osharp)}
  (AF : TensorExteriorSymmetricAlgebras (Opens.grothendieckTopology ↥X) F)

/-- The stalk map of `AlgebraicGeometry.SheafOfModules.stalkFunctor` and the stalk map
`PresheafOfModules.stalkMapL` of the underlying presheaf of modules are the same function. Both
send the germ of a section to the germ of its image, and every element of a stalk is a germ. -/
theorem stalkMap_hom_eq_stalkMapL (x : ↥X)
    {M N : SheafOfModules.{u} (toRingCat (Opens.grothendieckTopology ↥X) Osharp)} (f : M ⟶ N)
    (m : ↑(TopCat.Presheaf.stalk M.val.presheaf x)) :
    (AlgebraicGeometry.SheafOfModules.stalkMap
        (toRingCat (Opens.grothendieckTopology ↥X) Osharp) x f).hom m =
      PresheafOfModules.stalkMapL x f.val m := by
  obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf m
  exact (AlgebraicGeometry.SheafOfModules.stalkMap_germ _ x f U hU s).trans
    (PresheafOfModules.stalkMapL_germ x f.val U hU s).symm

end Germs

end SheafOfModules

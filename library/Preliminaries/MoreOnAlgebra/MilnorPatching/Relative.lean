/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/MilnorPatching/Relative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.TensorProduct.Maps
public import Preliminaries.MoreOnAlgebra.FibreProduct
public import Mathlib
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.LocalRing.Pullback
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.CategoricalPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Preliminaries.Tags.StacksAttribute

/-!
# Modules over a base change of a ring fibre product

Start from a cartesian square `B' = B ×_A A'` in which `A' → A` is surjective, and add a ring map
`B' → D'`.  Base change along it produces the three rings `D = D' ⊗_{B'} B`, `C' = D' ⊗_{B'} A'`
and `C = D' ⊗_{B'} A`, and the square of `D'`, `D`, `C'`, `C` is again a square of the same shape.
A `D'`-module therefore extends to a compatible pair of a `D`-module and a `C'`-module, and this
relative comparison functor again has a right adjoint with invertible counit: a compatible pair
glues to the `D'`-module `N ×_{M'/IM'} M'`.

This is the setting in which the finiteness and flatness statements of Section 15.7 of the source
are proved; the absolute square of Section 15.6 is the case `D' = B'`.

## Implementation notes

Mathlib puts the scalar ring first in an extension-of-scalars tensor product, so the displayed
tensor factors are reversed from the source throughout.  The rings carry independent universes;
the module categories share one upper universe together with an independent module universe
parameter, and the algebra structures needed to form the tensor products are installed locally to
keep global instance resolution unambiguous.  Tag 08KK is a situation rather than a lemma, so its
content is the structure together with the constructions attached to it; the surjectivity of
`D' → D ×_C C'`, the commuting functor square and the `D`-linear comparison with the literal
quotient are proved here, each characterized by its formula on pure tensors.  The gluing condition
for the right adjoint is stated over `C` and then rewritten over `M'/IM'` by that comparison.

## References

* [Stacks Project, Tag 08KK](https://stacks.math.columbia.edu/tag/08KK)
* [Stacks Project, Tag 08KL](https://stacks.math.columbia.edu/tag/08KL)
* [Stacks Project, Tag 08KM](https://stacks.math.columbia.edu/tag/08KM)
* [Stacks Project, Tag 08KN](https://stacks.math.columbia.edu/tag/08KN)
-/

section

open CategoryTheory CategoryTheory.Limits
open ModuleGlueing

universe uB' uB uA' uA uD' v

namespace MilnorPatching
open ModuleGlueing
@[expose] public section

end

end MilnorPatching

end

section

open CategoryTheory CategoryTheory.Limits
open scoped ChangeOfRings TensorProduct

universe uA uA' uB uD' v uR uS uT uU w

namespace MilnorPatching
open ModuleGlueing
@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000

section Pushout
variable {R : Type uR} {S : Type uS} {T : Type uT} {U : Type uU}
  [CommRing R] [CommRing S] [CommRing T] [CommRing U]
  (f : R →+* S) (g : R →+* T) (h : S →+* U) (i : T →+* U)
  (comm : h.comp f = i.comp g)
def IsPushoutSquare (_comm : h.comp f = i.comp g) : Prop :=
  letI : Algebra R S := f.toAlgebra
  letI : Algebra R T := g.toAlgebra
  letI : Algebra S U := h.toAlgebra
  letI : Algebra T U := i.toAlgebra
  letI : Algebra R U := (h.comp f).toAlgebra
  ∃ (_hs : IsScalarTower R S U) (_ht : IsScalarTower R T U), Algebra.IsPushout R T S U

set_option backward.isDefEq.respectTransparency false in
noncomputable def pushoutBaseChangeIso (hp : IsPushoutSquare f g h i comm)
    (M : ModuleCat.{max w uR uS uT uU} S) :
    (ModuleCat.restrictScalars i).obj ((ModuleCat.extendScalars h).obj M) ≅
    (ModuleCat.extendScalars g).obj ((ModuleCat.restrictScalars f).obj M) := by
  letI : Algebra R S := f.toAlgebra
  letI : Algebra R T := g.toAlgebra
  letI : Algebra S U := h.toAlgebra
  letI : Algebra T U := i.toAlgebra
  letI : Algebra R U := (h.comp f).toAlgebra
  letI : IsScalarTower R S U := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower R T U := IsScalarTower.of_algebraMap_eq' comm
  letI : Algebra.IsPushout R T S U := by
    obtain ⟨_, _, hp⟩ := hp
    exact hp
  letI : Module R M := Module.compHom M f
  letI : IsScalarTower R S M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact (Algebra.IsPushout.cancelBaseChange R T S U M).toModuleIso

set_option backward.isDefEq.respectTransparency false in
lemma pushoutBaseChangeIso_inv_tmul (hp : IsPushoutSquare f g h i comm)
    (M : ModuleCat.{max w uR uS uT uU} S) (t : T) (m : M) :
    (pushoutBaseChangeIso f g h i comm hp M).inv (t ⊗ₜ[R,g] m) =
      i t ⊗ₜ[S,h] m := by
  let : Algebra R S := f.toAlgebra
  let : Algebra R T := g.toAlgebra
  let : Algebra S U := h.toAlgebra
  let : Algebra T U := i.toAlgebra
  let : Algebra R U := (h.comp f).toAlgebra
  let : IsScalarTower R S U := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower R T U := IsScalarTower.of_algebraMap_eq' comm
  let : Algebra.IsPushout R T S U := by
    obtain ⟨_, _, hp⟩ := hp
    exact hp
  let : Module R M := Module.compHom M f
  let : IsScalarTower R S M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact Algebra.IsPushout.cancelBaseChange_symm_tmul R T S U M t m

noncomputable def pushoutBaseChange (hp : IsPushoutSquare f g h i comm) :
    ModuleCat.extendScalars.{_, _, max w uR uS uT uU} h ⋙ ModuleCat.restrictScalars i ≅
      ModuleCat.restrictScalars f ⋙ ModuleCat.extendScalars g :=
  (NatIso.ofComponents (fun M => (pushoutBaseChangeIso f g h i comm hp M).symm)
    (by
      intro M N φ
      ext x
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul t m =>
        change (pushoutBaseChangeIso f g h i comm hp N).inv (t ⊗ₜ[R,g] φ m) =
        (ModuleCat.extendScalars h).map φ
          ((pushoutBaseChangeIso f g h i comm hp M).inv (t ⊗ₜ[R,g] m))
        rw [pushoutBaseChangeIso_inv_tmul, pushoutBaseChangeIso_inv_tmul]
        rfl)).symm

end Pushout

section AlgebraSquare
variable {R : Type uR} {S : Type uS} {T : Type uT} {U : Type uU}
  [CommRing R] [CommRing S] [CommRing T] [CommRing U]
  [Algebra R S] [Algebra R T] [Algebra R U] [Algebra S U] [Algebra T U]
  [IsScalarTower R S U] [IsScalarTower R T U] [Algebra.IsPushout R T S U]
lemma algebraMap_isPushoutSquare :
    IsPushoutSquare (algebraMap R S) (algebraMap R T) (algebraMap S U) (algebraMap T U)
      ((IsScalarTower.algebraMap_eq R S U).symm.trans (IsScalarTower.algebraMap_eq R T U)) := by
  unfold IsPushoutSquare
  rw [← IsScalarTower.algebraMap_eq R S U]
  rw [toAlgebra_algebraMap, toAlgebra_algebraMap, toAlgebra_algebraMap,
    toAlgebra_algebraMap, toAlgebra_algebraMap]
  exact ⟨inferInstance, inferInstance, inferInstance⟩
end AlgebraSquare

section Tensor
variable {R : Type uR} {S : Type uS} {T : Type uT} {U : Type uU}
  [CommRing R] [CommRing S] [CommRing T] [CommRing U]
  [Algebra R S] [Algebra R T] [Algebra R U]

lemma tensorPushout : IsPushoutSquare (algebraMap R S) (algebraMap R T)
    (Algebra.TensorProduct.includeLeftRingHom : S →+* S ⊗[R] T)
    Algebra.TensorProduct.includeRight.toRingHom
      (RingHom.ext (fun r => Algebra.TensorProduct.tmul_one_eq_one_tmul r)) := by
  let : Algebra T (S ⊗[R] T) := Algebra.TensorProduct.rightAlgebra
  exact algebraMap_isPushoutSquare (R := R) (S := S) (T := T) (U := S ⊗[R] T)

end Tensor

end

end MilnorPatching

end

section

section

open CategoryTheory CategoryTheory.Limits
open scoped ChangeOfRings

universe u

namespace MilnorPatching
open ModuleGlueing
@[expose] public section

end
end MilnorPatching
end
end

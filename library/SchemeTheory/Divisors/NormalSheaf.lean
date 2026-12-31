/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/NormalSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.ConormalAlgebra.AffineIdentification
public import SchemeTheory.Divisors.EffectiveCartier
public import SchemeTheory.Divisors.ConormalAlgebra.ReesPullback
public import SchemeTheory.Divisors.ConormalAlgebra.GradedPullback
public import Preliminaries.Topology.Sober.Defs
public import Preliminaries.SheavesOfModules.InvertibleDual.Evaluation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import SchemeTheory.Divisors.NormalCone.Functoriality.AffineChartMap
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomVariance
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHom
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.ClosedImmersion.Defs
public import SchemeTheory.ConstructionsOfSchemes.Conormal.Charts

/-!
# The normal sheaf of an effective Cartier divisor

Let `S` be a scheme and `D ⊆ S` an effective Cartier divisor, with `𝒪_S(D) = SheafHom(ℐ_D, 𝒪_S)`.
The conormal sheaf of `D` in `S` is `ℐ_D|_D = 𝒪_S(-D)|_D` and the normal sheaf is `𝒪_S(D)|_D`
([Stacks, Tag 0B3P]).

## Main definitions

* `DCAG.SheafOfModules.internalHomIsoLeft`: the isomorphism of internal hom presheaves induced by an
  isomorphism of the first argument
* `DCAG.SheafOfModules.sheafHomIsoLeft`: the isomorphism of sheaf-homs induced by an isomorphism of
  the first argument
* `DCAG.SheafOfModules.dualSheafIso`: the dual of a sheaf of modules transports along an isomorphism
* `DCAG.Divisors.normalSheaf`: the normal sheaf of an immersion `i : Z ⟶ X`: the dual of the
  conormal sheaf `𝒞_{Z/X}`

## Main results

* `DCAG.Divisors.isIso_coborderRange_ι`: for a closed immersion `i` the open immersion of
  `i.coborderRange` is an isomorphism

## References

* [Stacks Project, Tag 0B3P](https://stacks.math.columbia.edu/tag/0B3P)
* [Stacks Project, Tag 01R2](https://stacks.math.columbia.edu/tag/01R2)
* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
* [Stacks Project, Tag 01WX](https://stacks.math.columbia.edu/tag/01WX)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CT](https://stacks.math.columbia.edu/tag/01CT)
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
* [Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite RingedSpaceModuleAdjunction
open DCAG.PresheafOfModules.InternalHom
open DCAG.SheafOfModules.TensorStalkRingedSpace (ringStalk)

universe v u

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{max u v})
  (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))

/-- The isomorphism of internal hom presheaves induced by an isomorphism of the first argument. -/
noncomputable def internalHomIsoLeft
    {F F' : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
      h𝒪)}
    (G : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
      (e : F ≅ F') :
    internalHom 𝒪 F.val G.val ≅ internalHom 𝒪 F'.val G.val :=
  ((internalHomFunctor 𝒪 G.val).mapIso
    ((SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)).mapIso
      e.symm)).unop

/-- The isomorphism of sheaf-homs induced by an isomorphism of the first argument. -/
noncomputable def sheafHomIsoLeft
    {F F' : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
      h𝒪)}
    (G : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪))
      (e : F ≅ F') :
    sheafHom 𝒪 h𝒪 F G ≅ sheafHom 𝒪 h𝒪 F' G where
  hom := { val := (internalHomIsoLeft 𝒪 h𝒪 G e).hom }
  inv := { val := (internalHomIsoLeft 𝒪 h𝒪 G e).inv }
  hom_inv_id := SheafOfModules.Hom.ext (internalHomIsoLeft 𝒪 h𝒪 G e).hom_inv_id
  inv_hom_id := SheafOfModules.Hom.ext (internalHomIsoLeft 𝒪 h𝒪 G e).inv_hom_id

/-- The dual of a sheaf of modules transports along an isomorphism. -/
noncomputable def dualSheafIso
    {F F' : SheafOfModules.{max u v} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
      h𝒪)} (e : F ≅ F') :
    dualSheaf 𝒪 h𝒪 F ≅ dualSheaf 𝒪 h𝒪 F' :=
  sheafHomIsoLeft 𝒪 h𝒪 _ e

end DCAG.SheafOfModules

namespace DCAG.Divisors

/-- The canonical open through which an immersion factors as a closed immersion is the whole
target, when the immersion is already closed. -/
alias coborderRange_eq_top := DCAG.Conormal.coborderRange_eq_top

/-- For a closed immersion `i` the open immersion of `i.coborderRange` is an isomorphism. -/
instance isIso_coborderRange_ι {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] :
    IsIso i.coborderRange.ι := by
  rw [coborderRange_eq_top i, ← Scheme.topIso_hom]
  infer_instance

/-- The normal sheaf of an immersion `i : Z ⟶ X`: the dual of the conormal sheaf `𝒞_{Z/X}`. -/
noncomputable abbrev normalSheaf {Z X : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i] :
    SheafOfModules.{u} (structureSheafRing Z.toRingedSpace) :=
  DCAG.SheafOfModules.dualSheaf Z.sheaf.obj (structureSheafRing Z.toRingedSpace).property
    ((modulePullback i.liftCoborder.toLRSHom.toShHom).obj
      (DCAG.ClosedImmersion.idealSheaf i.liftCoborder.toLRSHom.toShHom))

end DCAG.Divisors

end

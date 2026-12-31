/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackFlatExtendScalars.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.FlatChangeOfRings
public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingImageAdjunction

/-!
# Flatness of the pullback and of the inverse image

Let `f : (Sh(C), O_C) ⟶ (Sh(D), O_D)` be a morphism of ringed topoi and `G` a sheaf of
`O_D`-modules.

## Main results

* `DCAG.Sheaves.RingedToposModules.isFlat_pullbackModules_of_isFlat_inverseImageModules`: if `f⁻¹G`
  is flat over `f⁻¹O_D`, then `f^*G` is flat.

## References

* [Stacks Project, Tag 05VD](https://stacks.math.columbia.edu/tag/05VD)
* [Stacks Project, Tag 05V4](https://stacks.math.columbia.edu/tag/05V4)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03CZ](https://stacks.math.columbia.edu/tag/03CZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.SheafOfModules (IsFlat)
open DCAG.Sheaves.ToposPushforward (inverseImageRingSheaf)

universe v u w v' u' w'

namespace DCAG.Sheaves.RingedToposModules

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  (f : RingedToposHom X Y)

/-- The inverse image `f⁻¹O_D` of the structure sheaf of the target, as a sheaf of commutative rings
on the source site. -/
abbrev inverseImageStructureCommRingSheaf : Sheaf X.J CommRingCat.{w} :=
  DCAG.Sheaves.ToposPullback.pullbackCommRingSheaf X.J f.toToposHom.inverseImage Y.O

/-- The inverse-image form `f⁻¹O_D ⟶ O_C` of the structure map of a morphism of ringed topoi,
read as a morphism of sheaves of commutative rings. -/
@[sga "6 0 4.4"]
def fSharpCommRingSheaf : inverseImageStructureCommRingSheaf f ⟶ X.O :=
  ⟨fSharpCommRing f⟩

variable [HasWeakSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Extension of scalars along the structure map in the definition of the pullback is the extension
of scalars of sheaves of commutative rings. -/
lemma extendScalarsFSharp_eq_changeOfRings :
    extendScalarsFSharp f =
      DCAG.FlatChangeOfRings.extendScalars (fSharpCommRingSheaf f) :=
  rfl

/-- Extension of scalars along the structure map `f⁻¹O_D ⟶ O_C` preserves flatness. -/
theorem isFlat_extendScalarsFSharp
    (G : _root_.SheafOfModules.{w}
      (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)))
    (hG : SheafOfModules.IsFlat (O := inverseImageStructureCommRingSheaf f) G) :
    SheafOfModules.IsFlat (O := X.O) ((extendScalarsFSharp f).obj G) :=
  DCAG.FlatChangeOfRings.isFlat_extendScalars (fSharpCommRingSheaf f) G hG

/-- If the inverse image `f⁻¹G` is flat over `f⁻¹O_D`, then the pullback `f^*G` is flat. -/
theorem isFlat_pullbackModules_of_isFlat_inverseImageModules
    (G : _root_.SheafOfModules.{w'} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
    (hG : SheafOfModules.IsFlat (O := inverseImageStructureCommRingSheaf f)
      ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj G)) :
    SheafOfModules.IsFlat (O := X.O) ((f.pullbackModules).obj G) :=
  isFlat_extendScalarsFSharp f _ hG

end DCAG.Sheaves.RingedToposModules

end

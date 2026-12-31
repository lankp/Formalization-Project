/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposLowerShriekUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackLowerShriek

/-!
# Fully faithful direct images of sheaves of modules

Let `f` be a morphism of ringed topoi such that the counit `f⁻¹f_* ⟶ id` on sheaves of sets is an
isomorphism.

## Main definitions

* `DCAG.Sheaves.RingedToposModules.fullyFaithfulDirectImageModules`: the direct image of sheaves of
  modules, with values in modules over the direct image of the structure sheaf, is fully faithful.
* `AlgebraicGeometry.RingedToposHom.fullyFaithfulPushforwardModules`: the direct image is fully
  faithful if also `f⁻¹O_D ⟶ O_C` is an isomorphism.

## References

* [Stacks Project, Tag 03D3](https://stacks.math.columbia.edu/tag/03D3)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 0788](https://stacks.math.columbia.edu/tag/0788)
* [Stacks Project, Tag 0789](https://stacks.math.columbia.edu/tag/0789)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPushforward

namespace DCAG.Sheaves.RingedToposModules

universe w w' v u v' u'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [K.HasSheafCompose (forget AddCommGrpCat.{w'})]
  (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w')))
  (O : Sheaf K RingCat.{w'})

/-- On sheaves of sets, the counit of the adjunction of inverse and direct image of sheaves of
modules is the counit for sheaves of sets. -/
theorem moduleSheafFunctor_map_inverseImageAdjDirectImageModules_counit_app
    (F : SheafOfModules.{w} (inverseImageRingSheaf f O)) :
    (Sheaf.moduleSheafFunctor (inverseImageRingSheaf f O)).map
        ((inverseImageAdjDirectImageModules f O).counit.app F) =
      f.adj.counit.app (Sheaf.moduleSheaf (inverseImageRingSheaf f O) F) := by
  change (Sheaf.moduleSheafFunctor (inverseImageRingSheaf f O)).map
      ((toposModulesHomEquiv f O ((directImageModules f O).obj F) F).symm (𝟙 _)) = _
  rw [moduleSheafFunctor_map_toposModulesHomEquiv_symm]
  change (f.adj.homEquiv (Sheaf.moduleSheaf O ((directImageModules f O).obj F))
    (Sheaf.moduleSheaf (inverseImageRingSheaf f O) F)).symm (𝟙 _) = _
  exact f.adj.homEquiv_symm_id _

/-- The counit of the adjunction of inverse and direct image of sheaves of modules is an isomorphism
if the counit for sheaves of sets is one. -/
theorem isIso_inverseImageAdjDirectImageModules_counit [IsIso f.adj.counit] :
    IsIso (inverseImageAdjDirectImageModules f O).counit := by
  have : ∀ F, IsIso ((inverseImageAdjDirectImageModules f O).counit.app F) := fun F => by
    have : IsIso ((Sheaf.moduleSheafFunctor (inverseImageRingSheaf f O)).map
        ((inverseImageAdjDirectImageModules f O).counit.app F)) := by
      rw [moduleSheafFunctor_map_inverseImageAdjDirectImageModules_counit_app]
      exact NatIso.isIso_app_of_isIso _ _
    exact isIso_of_reflects_iso _ (Sheaf.moduleSheafFunctor (inverseImageRingSheaf f O))
  exact NatIso.isIso_of_isIso_app _

/-- The direct image of sheaves of modules is fully faithful if the counit `f⁻¹f_* ⟶ id` for sheaves
of sets is an isomorphism. -/
def fullyFaithfulDirectImageModules [IsIso f.adj.counit] :
    (directImageModules f O).FullyFaithful :=
  have := isIso_inverseImageAdjDirectImageModules_counit f O
  (inverseImageAdjDirectImageModules f O).fullyFaithfulROfIsIsoCounit

end DCAG.Sheaves.RingedToposModules

namespace AlgebraicGeometry.RingedToposHom

universe v u w v' u' w'

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  (f : RingedToposHom X Y)

/-- The direct image of sheaves of modules along a morphism of ringed topoi whose inverse-image
structure map is invertible and which presents a subtopos is fully faithful. -/
def fullyFaithfulPushforwardModules
    [IsIso f.fSharpInverseImage] [IsIso f.toToposHom.adj.counit] :
    f.pushforwardModules.FullyFaithful :=
  haveI := f.isIso_fSharpInverseImageRing
  Functor.FullyFaithful.ofIso
    (Functor.FullyFaithful.comp
      (Functor.FullyFaithful.ofFullyFaithful
        (SheafOfModules.restrictScalars f.fSharpInverseImageRing))
      (DCAG.Sheaves.RingedToposModules.fullyFaithfulDirectImageModules f.toToposHom
        ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)))
    f.toModulesPushforwardIso

end AlgebraicGeometry.RingedToposHom

end

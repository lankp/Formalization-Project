/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposPullbackTensorComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.BilinearValueFormulas
public import Preliminaries.ModulesOnSites.Sheaf.ExtendScalarsTensorUnit
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensor
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModulesCompIso
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackModulesComp
public import Preliminaries.Categories.Adjunction.ConjugateNaturality
public import Preliminaries.Categories.Adjunction.UniqueComp

/-!
# The comparison of Tag 03EL along a genuine composite of morphisms of ringed topoi

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of ringed topoi in the sense of [Stacks, Tag 01D3],
part (2) (`AlgebraicGeometry.RingedToposHom`).  Two comparisons `(g ∘ f)^* ≅ g^* ⋙ f^*` of
pullbacks of sheaves of modules are in the tree:

* `AlgebraicGeometry.RingedToposHom.pullbackModulesCompIso`, the uniqueness isomorphism of left
  adjoints of the two-field direct images `f_* ⋙ g_*`, which is the one the derived composition
  isomorphism of [Stacks, Tag 0D6D] for a morphism of ringed topoi is built from; and
* `DCAG.Sheaves.RingedToposModules.pullbackModulesCompIso` at the composite data
  `AlgebraicGeometry.RingedToposHom.toModulesHomPushforwardIso`, the uniqueness isomorphism of left
  adjoints of the four-field direct images, which is the one the composition law
  `DCAG.SheafOfModules.pullbackTensorIso_hom_app_comp` of [Stacks, Tag 03EL] is stated with.

This file proves that they are the same isomorphism (`pullbackModulesCompIso_eq`), and deduces
the composition law of [Stacks, Tag 03EL] for the first one
(`pullbackTensorIso_hom_app_comp_toModulesHom`).

## Implementation notes

*How the two comparisons are compared.*  Both are comparisons of left adjoints, so they agree as
soon as their conjugates for one fixed pair of adjunctions do.  The conjugate of the four-field one
is the four-field comparison of direct images
(`DCAG.CategoryTheory.conjugateEquiv_leftAdjointUniq_ofNatIsoRight_hom`); that of the two-field
one is computed by `AlgebraicGeometry.RingedToposHom.conjugateEquiv_pullbackModulesCompIso_hom`,
after changing the right adjoints along `AlgebraicGeometry.RingedToposHom.toModulesPushforwardIso`
(`DCAG.CategoryTheory.conjugateEquiv_ofNatIsoRight`).  What remains is an identity between
transformations of direct images, each of which is the identity on underlying sheaves of sets.

*Why the identities on underlying sheaves are written as `eqToHom`.*  The two readings of a direct
image, four-field and two-field, have definitionally equal underlying sheaves, but deciding that
equality inside an elaboration problem is expensive.  Each underlying-map lemma below therefore
names the equality of underlying sheaves once (`moduleSheaf_toModulesPushforward_eq` and its two
companions, all `rfl`) and returns the corresponding `eqToHom`, so that the final computation is a
composite of `eqToHom`s and no unification between the two readings is ever attempted.

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
* [Stacks Project, Tag 03D8](https://stacks.math.columbia.edu/tag/03D8)
* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AlgebraicGeometry.RingedToposHom

universe w w' w'' v u v' u' v'' u''

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  {Z : RingedTopos.{v'', u'', w''}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [Z.J.HasSheafCompose (forget RingCat.{w''})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [Z.J.HasSheafCompose (forget₂ CommRingCat.{w''} RingCat.{w''})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [Z.J.HasSheafCompose (forget AddCommGrpCat.{w''})]

/-- The underlying sheaves of sets of the two readings of the direct image agree. -/
lemma moduleSheaf_toModulesPushforward_eq (f : RingedToposHom X Y)
    (F : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj
        ((DCAG.Sheaves.RingedToposModules.pushforwardModules f.toModulesHom).obj F) =
      (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj
        ((pushforwardModules f).obj F) :=
  rfl

/-- On underlying sheaves, the component of `toModulesPushforwardIso.hom` at `F` is the
`eqToHom` of `moduleSheaf_toModulesPushforward_eq`. -/
lemma moduleSheafFunctor_map_toModulesPushforwardIso_hom_app (f : RingedToposHom X Y)
    (F : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map
        (f.toModulesPushforwardIso.hom.app F) =
      eqToHom (moduleSheaf_toModulesPushforward_eq f F) :=
  DCAG.Sheaves.RingedToposModules.moduleSheafFunctor_map_ofSheafHom _ _ _

end AlgebraicGeometry.RingedToposHom

end

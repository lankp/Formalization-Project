/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ExtensionByZeroSheafification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.ExtensionByZeroExactness
public import Preliminaries.ModulesOnSites.Presheaf.SliceAdjunctions
import Preliminaries.Tags.StacksAttribute

/-!
# Extension by zero is the sheafification of the presheaf extension

Let `R` be a sheaf of rings on a site `(C, J)` and let `U` be an object of `C`. Extension by zero
of *sheaves* of modules from the localized site `C/U` is the sheafification of the extension of
*presheaves* of modules, i.e. the square

```
Mod(O_U)  --j_{U!}-->  Mod(O)
   |                      |
 forget                sheafify
   |                      |
   v                      v
PMod(O_U) --j_{U!}--> PMod(O)
```

commutes up to a canonical isomorphism, for the presheaf extension supplied by any
`PresheafModuleAdjunctionsOver`.

## Main definitions

* `DCAG.Sites.OverModules.sheafExtensionPullbackIso`: extension by zero of sheaves of modules
  from `C/U` as "forget to presheaves, extend as presheaves, sheafify", for Mathlib's extension of
  presheaves of modules.
* `DCAG.Sites.OverModules.presheafExtensionComparison`: the comparison between Mathlib's
  presheaf-level extension and the extension functor supplied by a
  `PresheafModuleAdjunctionsOver`.
* `DCAG.Sites.OverModules.extensionSheafificationIso`: the canonical isomorphism between
  extension by zero of sheaves of modules and the sheafification of the presheaf extension.

## References

* [Stacks Project, Tag 03EJ](https://stacks.math.columbia.edu/tag/03EJ)
-/

@[expose] public section

open CategoryTheory Opposite

namespace DCAG.Sites.OverModules

universe u

variable {C : Type u} [Category.{u} C] (J : GrothendieckTopology C)
  (R : Sheaf J RingCat.{u}) (U : C)

/-- Extension by zero of sheaves of modules from `C/U` is "forget to presheaves, extend as
presheaves, sheafify", for Mathlib's extension of presheaves of modules: Mathlib's
`SheafOfModules.pullbackIso` at the morphism of sheaves of rings `𝟙 (R.over U)`. -/
noncomputable def sheafExtensionPullbackIso :
    SheafOfModules.pullback.{u}
        (F := Over.forget U) (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)) ≅
      SheafOfModules.forget.{u} (R.over U) ⋙
        PresheafOfModules.pullback.{u} (F := Over.forget U) (R := R.obj)
          (S := (R.over U).obj) (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom ⋙
        PresheafOfModules.sheafification (𝟙 R.obj) :=
  have := DCAG.Sites.ExtensionByZero.presheafRestrictionIsRightAdjoint J R U
  SheafOfModules.pullbackIso.{u} (φ := (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)))

variable (A : PresheafModuleAdjunctionsOver.{u, u, u, u} R.obj U)

/-- The comparison between Mathlib's extension of presheaves of modules from `C/U` and the functor
`j_{U!}` supplied by `A`, given by the uniqueness of left adjoints to restriction along
`Over.forget U`. -/
noncomputable def presheafExtensionComparison :
    PresheafOfModules.pullback.{u} (F := Over.forget U) (R := R.obj) (S := (R.over U).obj)
        (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom ≅ A.extension :=
  Adjunction.leftAdjointUniq
    (PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := Over.forget U) (R := R.obj)
      (S := (R.over U).obj) (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom)
    A.extensionRestriction

/-- Extension by zero of a sheaf of modules is naturally the sheafification of its extension
as a presheaf of modules from the slice category over `U`. -/
@[stacks 03EJ "the square `j_{U!} ∘ forget = ( )^# ∘ j_{U!}`"]
noncomputable def extensionSheafificationIso :
    SheafOfModules.pullback.{u}
        (F := Over.forget U) (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)) ≅
      SheafOfModules.forget.{u} (R.over U) ⋙ A.extension ⋙
        PresheafOfModules.sheafification (𝟙 R.obj) :=
  sheafExtensionPullbackIso J R U ≪≫
    Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft (SheafOfModules.forget.{u} (R.over U))
        (presheafExtensionComparison J R U A))
      (PresheafOfModules.sheafification (𝟙 R.obj))

end DCAG.Sites.OverModules

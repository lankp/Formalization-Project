/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmplePullbackPart1/Restriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Criteria
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafIsos
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.CommutativeAlgebra.Ideal.GoingUpGoingDown.Defs
public import SchemeTheory.PropertiesOfSchemes.AmplePullback.TensorPowerTensor
public import SchemeTheory.PropertiesOfSchemes.NonvanishingPullback.Nonvanishing

/-!
# Global sections of the restriction of a module to an open subscheme

For an open `U` of a scheme `X` and an `𝒪_X`-module `G`, the global sections of the pullback of `G`
along the inclusion of `U` are the sections of `G` over `U`.

## Main definitions

* `DCAG.AmplePullbackPart1.restrictIsoPullback`: the restriction of `G` to `U` is its pullback.
* `DCAG.AmplePullbackPart1.restrictGlobalSectionsIso`: `Γ(U.ι^* G, ⊤) ≅ Γ(G, U.ι ''ᵁ ⊤)`.
* `DCAG.AmplePullbackPart1.sectionOfRestrictGlobalSection`: a global section of the pullback as a
  section of `G` over `U`.

## Implementation notes

`U.ι ''ᵁ ⊤` and `U` are equal opens but not the same term, so sections over them are modules over
two different rings. The passage from one to the other is a restriction map and not an isomorphism
of modules. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.AmplePullbackPart1

variable {X : Scheme.{u}} (U : X.Opens) (G : X.Modules)

/-- The restriction of `G` to `U` is its pullback along the inclusion of `U`. -/
def restrictIsoPullback :
    (Scheme.Modules.restrictFunctor U.ι).obj G ≅ (modulePullback U.ι.toLRSHom.toShHom).obj G :=
  (Scheme.Modules.restrictFunctorIsoPullback U.ι).app G

/-- The global sections of the pullback of `G` to `U` are the sections of `G` over the image
`U.ι ''ᵁ ⊤` of `U`. -/
def restrictGlobalSectionsIso :
    Γ((modulePullback U.ι.toLRSHom.toShHom).obj G, (⊤ : U.toScheme.Opens)) ≅
      Γ(G, U.ι ''ᵁ (⊤ : U.toScheme.Opens)) where
  hom := Scheme.Modules.Hom.app (restrictIsoPullback U G).inv ⊤
  inv := Scheme.Modules.Hom.app (restrictIsoPullback U G).hom ⊤
  hom_inv_id :=
    congrArg (fun φ => Scheme.Modules.Hom.app φ ⊤) (restrictIsoPullback U G).inv_hom_id
  inv_hom_id :=
    congrArg (fun φ => Scheme.Modules.Hom.app φ ⊤) (restrictIsoPullback U G).hom_inv_id

/-- A global section of the pullback of `G` to `U` as a section of `G` over `U`. -/
def sectionOfRestrictGlobalSection
    (s : Γ((modulePullback U.ι.toLRSHom.toShHom).obj G, (⊤ : U.toScheme.Opens))) : Γ(G, U) :=
  ConcreteCategory.hom (G.presheaf.map (eqToHom U.ι_image_top.symm).op)
    (ConcreteCategory.hom (restrictGlobalSectionsIso U G).hom s)

end DCAG.AmplePullbackPart1

end
